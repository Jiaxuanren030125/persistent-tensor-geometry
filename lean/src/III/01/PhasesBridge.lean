import Bridge
import PhaseMarks
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Connecting the topological bridge to the actual R2 finite group obstruction

The only model-dependent inputs to the final lower bound are connectivity
in the small entrance window and the two identifications of fundamental
group diagrams on the ray. In particular, no comparison is postulated on
the group side. The ambient real diagrams may have any earlier values.
-/

open CategoryTheory CategoryTheory.Functor
open TensorTDA.R2.PhaseMarks TensorTDA.R2.PhaseMarks.PacketTheory
open TensorTDA.R3.Bridge

noncomputable section
namespace TensorTDA.R3.Phases

open Row

variable {k : ℕ} {C : Calendar k} {s : ℝ} {r : Row}

def delay (hs : 0 ≤ s) : Delay ℝ where
  step := ⟨fun t => t + s, fun _ _ h => add_le_add_left h s⟩
  le _ := le_add_of_nonneg_right hs

def fibres (C : Calendar k) (r : Row) : ℝ ⥤ GrpCat.{0} where
  obj t := GrpCat.of (Multiplicative (Fibre C r t))
  map h := GrpCat.ofHom (AddMonoidHom.toMultiplicative (transit C r (leOfHom h)))
  map_id _ := GrpCat.ext fun x => transit_id x
  map_comp f g := GrpCat.ext fun x => (transit_comp (leOfHom f) (leOfHom g) x).symm

abbrev ray (C : Calendar k) (r : Row) := Delay.incl (-8 : ℝ) ⋙ fibres C r
abbrev rayDelay (hs : 0 ≤ s) := (delay hs).onRay (-8)

lemma early {t : ℝ} (C : Calendar k) (r : Row) (ht : t < 0) :
    Subsingleton (Fibre C r t) := by
  apply fibre_inactive
  intro h
  have hl := h.1
  cases r <;> norm_num [offset] at hl <;> linarith

/-! Extending *only* group diagrams with trivial early source groups. -/

section

variable {I : Type} [Preorder I] {A B : I ⥤ GrpCat.{0}}

lemma arrows_eq {L M : GrpCat.{0}} (h : Subsingleton L) (f g : L ⟶ M) : f = g := by
  apply GrpCat.ext
  intro x
  rw [h.elim x 1, map_one, map_one]

open Classical in
def across (d : Delay I) (o : I) (ha : ∀ i, ¬ o ≤ i → Subsingleton (A.obj i))
    (F : Delay.incl o ⋙ A ⟶ (d.onRay o).T ⋙ Delay.incl o ⋙ B) : A ⟶ d.T ⋙ B where
  app i := if h : o ≤ i then F.app ⟨i, h⟩ else GrpCat.ofHom (1 : A.obj i →* B.obj (d.T.obj i))
  naturality i j f := by
    by_cases hi : o ≤ i
    · have hj := hi.trans (leOfHom f)
      rw [dif_pos hi, dif_pos hj]
      exact F.naturality (homOfLE (show (⟨i, hi⟩ : Set.Ici o) ≤ ⟨j, hj⟩ from leOfHom f))
    · exact arrows_eq (ha i hi) _ _

lemma across_return (d : Delay I) (o : I)
    (ha : ∀ i, ¬ o ≤ i → Subsingleton (A.obj i))
    (hb : ∀ i, ¬ o ≤ i → Subsingleton (B.obj i))
    (F : Delay.incl o ⋙ A ⟶ (d.onRay o).T ⋙ Delay.incl o ⋙ B)
    (G : Delay.incl o ⋙ B ⟶ (d.onRay o).T ⋙ Delay.incl o ⋙ A)
    (h : F ≫ whiskerLeft (d.onRay o).T G = (d.onRay o).ret (Delay.incl o ⋙ A)) :
    across d o ha F ≫ whiskerLeft d.T (across d o hb G) = d.ret A := by
  apply NatTrans.ext
  funext i
  by_cases hi : o ≤ i
  · have hj : o ≤ d.T.obj i := hi.trans (d.le i)
    change (across d o ha F).app i ≫ (across d o hb G).app (d.T.obj i) = A.map (d.arrow i)
    dsimp only [across]
    erw [dif_pos hi, dif_pos hj]
    exact congrArg (fun a => a.app ⟨i, hi⟩) h
  · exact arrows_eq (ha i hi) _ _

lemma across_exact (d : Delay I) (o : I)
    (ha : ∀ i, ¬ o ≤ i → Subsingleton (A.obj i))
    (hb : ∀ i, ¬ o ≤ i → Subsingleton (B.obj i))
    (h : (d.onRay o).Exact (Delay.incl o ⋙ A) (Delay.incl o ⋙ B)) : d.Exact A B := by
  obtain ⟨F, G, hf, hg⟩ := h
  exact ⟨across d o ha F, across d o hb G, across_return d o ha hb F G hf,
    across_return d o hb ha G F hg⟩

end

def untag (hs : 0 ≤ s)
    (F : fibres C r ⟶ (delay hs).T ⋙ fibres C r.other) : GroupArrow C r s where
  app t := {
    toFun := fun x => F.app t x
    map_zero' := (F.app t).hom.map_one
    map_add' := fun x y => (F.app t).hom.map_mul x y }
  natural _ _ h v := F.naturality_apply (homOfLE h) (Multiplicative.ofAdd v)

lemma at_time {A B : ℝ ⥤ GrpCat.{0}} (d : Delay ℝ) (F : A ⟶ d.T ⋙ B)
    (G : B ⟶ d.T ⋙ A) (h : F ≫ whiskerLeft d.T G = d.ret A)
    (t : ℝ) (v : A.obj t) : G.app (d.T.obj t) (F.app t v) = A.map (d.arrow t) v :=
  congrArg (fun (m : A ⟶ d.twice ⋙ A) => m.app t v) h

lemma packet_exact (hs : 0 ≤ s)
    (h : (delay hs).Exact (fibres C X) (fibres C Y)) : PacketTheory.Exact C s := by
  obtain ⟨F, G, hF, hG⟩ := h
  exact ⟨hs, untag (r := X) hs F, untag (r := Y) hs G,
    fun t v => at_time (delay hs) F G hF t v, fun t v => at_time (delay hs) G F hG t v⟩

theorem exact_extend (hs : 0 ≤ s)
    (h : (rayDelay hs).Exact (ray C X) (ray C Y)) : PacketTheory.Exact C s := by
  apply packet_exact hs
  exact across_exact (delay hs) (-8) (fun i hi => early C X (show i < 0 by linarith))
    (fun i hi => early C Y (show i < 0 by linarith)) h

lemma trivial_root (hs : 0 ≤ s) (h3 : s < 3) {A : Set.Ici (-8 : ℝ) ⥤ GrpCat.{0}}
    (e : A ≅ ray C r) : Subsingleton (A.obj ((rayDelay hs).twice.obj ⊥)) := by
  let i := (rayDelay hs).twice.obj ⊥
  have ht : Subsingleton ((ray C r).obj i) :=
    early C r (show (-8 : ℝ) + s + s < 0 by linarith)
  have hb := (ConcreteCategory.isIso_iff_bijective (e.hom.app i)).mp (by infer_instance)
  exact ⟨fun x y => hb.injective (ht.elim _ _)⟩

/-- Topological input still required from a realization. The isomorphism
is natural over the full ray, with the propagated basepoint at each time. -/
def Models (C : Calendar k) (r : Row) (U : Spaces ℝ) : Prop :=
  (∀ t : ℝ, -8 ≤ t → t < -5 → PathConnectedSpace (U.obj t)) ∧
  ∃ x : U.obj (-8), Nonempty ((Delay.basedAt U (-8) x).π₁ ≅ ray C r)

variable {U V : Spaces ℝ}

/-- Conditional only on the two *individual* space models. Arbitrary
localized arrows are quantified inside Whole. -/
theorem lower (hs : 0 ≤ s) (hU : Models C X U) (hV : Models C Y V)
    (h : (delay hs).Whole U V) : 3 - C.gap ≤ s := by
  by_contra! hsmall
  have h3 : s < 3 := by linarith [C.positive]
  obtain ⟨hu, x, ⟨e⟩⟩ := hU
  obtain ⟨hv, y, ⟨d⟩⟩ := hV
  haveI : PathConnectedSpace ((Delay.incl (-8) ⋙ U).obj ((rayDelay hs).T.obj ⊥)) :=
    hu (-8+s) (by linarith) (by linarith)
  haveI : PathConnectedSpace ((Delay.incl (-8) ⋙ V).obj ((rayDelay hs).T.obj ⊥)) :=
    hv (-8+s) (by linarith) (by linarith)
  have hc := (h.restrict (-8)).coherent (Delay.basedAt U (-8) x) (Delay.basedAt V (-8) y)
  have he := hc.exact_of_trivial (trivial_root hs h3 e) (trivial_root hs h3 d)
  have hip := exact_extend hs (he.congr e d)
  exact (not_le.mpr hsmall) ((group_triple C s).2.2.mp hip)

theorem uniform_lower (n : ℕ) (hn : 2 ≤ n) (hs : 0 ≤ s)
    (hU : Models (uniform n hn) X U) (hV : Models (uniform n hn) Y V)
    (h : (delay hs).Whole U V) : 3 - 2 / (n : ℝ) ≤ s :=
  lower hs hU hV h

theorem three_phases (hs : 0 ≤ s)
    (hU : Models (uniform 3 (by decide)) X U) (hV : Models (uniform 3 (by decide)) Y V)
    (h : (delay hs).Whole U V) : 7 / 3 ≤ s := by
  have e := uniform_lower 3 (by decide) hs hU hV h
  norm_num at e
  exact e

end TensorTDA.R3.Phases
end

