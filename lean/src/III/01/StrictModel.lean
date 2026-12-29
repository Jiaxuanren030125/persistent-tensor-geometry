import TagSpace

/-!
# Strictification on the array models

The zero label is always present. The additional label is available from
the first shifted grade on. Transition maps preserve labels, and crossings
flip labels while correcting the group coordinate.
-/
noncomputable section
open CategoryTheory CategoryTheory.Functor
open TensorTDA.R3.Bridge TensorTDA.R3.ArrayModel

namespace TensorTDA.R3.Tagged

variable {J : Type} [Preorder J] [OrderBot J] (s : Delay J)

abbrev Flag (i : J) := {b : Bool // b = true → s.t ⊥ ≤ i}

def baseFlag (i : J) : Flag s i := ⟨false, by simp⟩

def carry {i j : J} (d : i ⟶ j) (b : Flag s i) : Flag s j :=
  ⟨b.val, fun h => (b.property h).trans (leOfHom d)⟩

def flip (i : J) (b : Flag s i) : Flag s (s.t i) :=
  ⟨!b.val, fun _ => s.step.monotone bot_le⟩

variable (A D : J ⥤ GrpCat.{0})

abbrev SlotAt (i : J) := A.obj i × Flag s i

def transport {i j : J} (d : i ⟶ j) (x : SlotAt s A i) : SlotAt s A j :=
  (A.map d x.1, carry s d x.2)

def diagram : Spaces J where
  obj i := TopCat.of (Space (A.obj i) (Flag s i))
  map d := TopCat.ofHom (induced (A.map d).hom (transport s A d)
    (fun g x => Prod.ext ((A.map d).hom.map_mul g x.1) rfl))
  map_id i := by
    apply TopCat.ext
    rintro ⟨x⟩
    change mk (push (transport s A (𝟙 i)) x) = mk x
    rw [show transport s A (𝟙 i) = id by
          funext v
          exact Prod.ext (by simp [transport]) rfl]
    rfl
  map_comp {i j k} d e := by
    apply TopCat.ext
    rintro ⟨x⟩
    change mk (push (transport s A (d ≫ e)) x) =
      mk (push (transport s A e) (push (transport s A d) x))
    rw [push_comp]
    congr 2
    funext v
    exact Prod.ext (by simp [transport]) rfl

def includeBase : A ⋙ model ⟶ diagram s A where
  app i := TopCat.ofHom (includeLabel (A.obj i) (baseFlag s i))
  naturality _ _ d := by
    apply TopCat.ext
    rintro ⟨x⟩
    rfl

lemma baseZig : Zig (A ⋙ model) (diagram s A) :=
  .rel _ _ ⟨includeBase s A, fun i => include_weak (A.obj i) (baseFlag s i)⟩

def weight (b : D.obj (s.t₂ ⊥)) (i : J) (l : Flag s i) : D.obj (s.t i) :=
  if hl : l.val = true then D.map (s.T.map (homOfLE (l.property hl))) b else 1

lemma weight_nat (b : D.obj (s.t₂ ⊥)) {i j : J} (d : i ⟶ j) (l : Flag s i) :
    D.map (s.T.map d) (weight s D b i l) = weight s D b j (carry s d l) := by
  by_cases h : l.val = true
  · unfold weight
    erw [dif_pos h, dif_pos (show (carry s d l).val = true from h),
      ← GrpCat.comp_apply, ← D.map_comp]
    rfl
  · unfold weight
    erw [dif_neg h, dif_neg (show (carry s d l).val ≠ true from h), map_one]

variable {s A D}

def along (F : A ⟶ s.T ⋙ D) (b : D.obj (s.t₂ ⊥)) (i : J)
    (x : SlotAt s A i) : SlotAt s D (s.t i) :=
  (s.act F i x.1 * weight s D b i x.2, flip s i x.2)

lemma along_nat (F : A ⟶ s.T ⋙ D) (b : D.obj (s.t₂ ⊥)) {i j : J} (d : i ⟶ j) :
    along F b j ∘ transport s A d = transport s D (s.T.map d) ∘ along F b i := by
  funext v
  apply Prod.ext
  · change s.act F j (A.map d v.1) * weight s D b j (carry s d v.2) =
      D.map (s.T.map d) (s.act F i v.1 * weight s D b i v.2)
    have e : s.act F j (A.map d v.1) = D.map (s.T.map d) (s.act F i v.1) :=
      F.naturality_apply d v.1
    erw [map_mul, weight_nat, e]
  · rfl

def compare (F : A ⟶ s.T ⋙ D) (b : D.obj (s.t₂ ⊥)) :
    diagram s A ⟶ s.T ⋙ diagram s D where
  app i := TopCat.ofHom (induced (s.act F i) (along F b i)
    (fun g x => Prod.ext (by simp [along, left, mul_assoc]; rfl) rfl))
  naturality i j d := by
    apply TopCat.ext
    rintro ⟨x⟩
    change mk (push (along F b j) (push (transport s A d) x)) =
      mk (push (transport s D (s.T.map d)) (push (along F b i) x))
    rw [push_comp, push_comp, along_nat]

variable {F : A ⟶ s.T ⋙ D} {G : D ⟶ s.T ⋙ A}
  {a : A.obj (s.t₂ ⊥)} {b : D.obj (s.t₂ ⊥)}

lemma weight_pair (h : s.act G (s.t₂ ⊥) b = s.anchor A a (s.t ⊥)) (i : J) (l : Flag s i) :
    s.act G (s.t i) (weight s D b i l) * weight s A a (s.t i) (flip s i l) = s.anchor A a i := by
  rcases l with ⟨l, hl⟩
  cases l with
  | false =>
    have hw : weight s D b i ⟨false, hl⟩ = 1 := dif_neg (show false ≠ true by decide)
    rw [hw, map_one, one_mul]
    exact dif_pos (by rfl)
  | true =>
    let d := homOfLE (hl rfl)
    have he : weight s A a (s.t i) (flip s i ⟨true, hl⟩) = 1 :=
      dif_neg (show false ≠ true by decide)
    have hw : weight s D b i ⟨true, hl⟩ = D.map (s.T.map d) b := dif_pos rfl
    rw [he, mul_one, hw]
    have hn : s.act G (s.t i) (D.map (s.T.map d) b) =
        A.map (s.twice.map d) (s.act G (s.t₂ ⊥) b) :=
      G.naturality_apply (s.T.map d) b
    rw [hn, h, s.anchor_nat]

lemma compose_label (h : s.conjugates F G a)
    (k : s.act G (s.t₂ ⊥) b = s.anchor A a (s.t ⊥)) (i : J) :
    along G a (s.t i) ∘ along F b i =
      left (s.anchor A a i) ∘ transport s A (s.arrow i) := by
  funext x
  apply Prod.ext
  · change s.act G (s.t i) (s.act F i x.1 * weight s D b i x.2) *
        weight s A a (s.t i) (flip s i x.2) =
      s.anchor A a i * s.up A i x.1
    rw [map_mul, mul_assoc, weight_pair k, h.eval, inv_mul_cancel_right]
  · exact Subtype.ext (Bool.not_not x.2.val)

theorem compare_return (h : s.conjugates F G a)
    (k : s.act G (s.t₂ ⊥) b = s.anchor A a (s.t ⊥)) :
    compare F b ≫ whiskerLeft s.T (compare G a) = s.ret (diagram s A) := by
  apply NatTrans.ext
  funext i
  apply TopCat.ext
  rintro ⟨x⟩
  change mk (push (along G a (s.t i)) (push (along F b i) x)) =
    mk (push (transport s A (s.arrow i)) x)
  rw [push_comp, compose_label h k]
  exact Quotient.sound ⟨s.anchor A a i, rfl⟩

theorem hi_of_compatible (h : s.Compatible A D) : s.HI (A ⋙ model) (D ⋙ model) := by
  obtain ⟨F, G, a, b, hF, hG, ha, hb⟩ := h
  exact ⟨diagram s A, diagram s D, baseZig s A, baseZig s D, compare F b, compare G a,
    compare_return (b := b) hF hb, compare_return (b := a) hG ha⟩

theorem hi_iff : s.HI (A ⋙ model) (D ⋙ model) ↔ s.Compatible A D := by
  refine ⟨fun h => ?_, hi_of_compatible⟩
  haveI pcA (i : J) : PathConnectedSpace ((A ⋙ model).obj i) :=
    inferInstanceAs (PathConnectedSpace (B (A.obj i)))
  haveI pcD (i : J) : PathConnectedSpace ((D ⋙ model).obj i) :=
    inferInstanceAs (PathConnectedSpace (B (D.obj i)))
  exact (h.compatible (chosen A) (chosen D)).congr (ArrayModel.iso A) (ArrayModel.iso D)

theorem double_hi (h : s.Whole (A ⋙ model) (D ⋙ model)) :
    s.double.HI (A ⋙ model) (D ⋙ model) := by
  haveI pcA (i : J) : PathConnectedSpace ((A ⋙ model).obj i) :=
    inferInstanceAs (PathConnectedSpace (B (A.obj i)))
  haveI pcD (i : J) : PathConnectedSpace ((D ⋙ model).obj i) :=
    inferInstanceAs (PathConnectedSpace (B (D.obj i)))
  exact hi_of_compatible ((h.double_compatible (chosen A) (chosen D)).congr
    (ArrayModel.iso A) (ArrayModel.iso D))

#print axioms Collar.weak_section
#print axioms include_weak
#print axioms baseZig
#print axioms weight_pair
#print axioms compose_label
#print axioms compare_return
#print axioms hi_of_compatible
#print axioms hi_iff
#print axioms double_hi

end TensorTDA.R3.Tagged
end

