import PTGInterpolation
import Bridge

/-!
# Compatibility with the R1 persistence diagrams

The map between the two formalisms preserves fibres, arrows and comparison
components. The identity of distances accounts for the zero scale allowed
by R1 and the strictly positive scales used to define raw distance in R2.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation.R1
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
open scoped NNReal ENNReal
universe u

variable {d : ℕ} {k : Type u} [Field k]

abbrev D (d : ℕ) (k : Type u) [Field k] := TensorTDA.Diagram.{u,u,0} k (Grade d)

def diagram (X : Grid d k) : D d k where
  obj p := { carrier := X.obj p, add := inferInstance, mod := inferInstance, finite := X.finite p }
  map a := X.arr a
  map_id := X.ident
  map_comp := X.comp

def Regular (M : D d k) : Prop :=
  (∃ s : Finset ℝ, ∀ {p q : Grade d} (a : p ≤ q), Flat s p q → Bijective (M.map a)) ∧
  (∃ R : ℝ, 0 ≤ R ∧ ∀ p, p ∉ box d R → ∀ x : (M.obj p).carrier, x = 0)

def pack (M : D d k) (hm : Regular M) : Grid d k where
  obj p := ModuleCat.of k (M.obj p).carrier
  finite p := (M.obj p).finite
  arr a := M.map a
  ident := M.map_id
  comp := M.map_comp
  grid := hm.1
  bounded := hm.2

theorem regular (X : Grid d k) : Regular (diagram X) := ⟨X.grid, X.bounded⟩

theorem roundtrip (M : D d k) (hm : Regular M) : diagram (pack M hm) = M := rfl

theorem roundtrip' (X : Grid d k) : pack (diagram X) (regular X) = X := rfl

def Same (M N : D d k) : Prop :=
  ∃ e : ∀ p, (M.obj p).carrier ≃ₗ[k] (N.obj p).carrier,
    ∀ {p q} (a : p ≤ q) (x : (M.obj p).carrier), e q (M.map a x) = N.map a (e p x)

def mass (M : D d k) := ∫ p, (finrank k (M.obj p).carrier : ℝ)

theorem mass_eq (X : Grid d k) : mass (diagram X) = X.mass := rfl

/-- Literally the R1 relation for the diagonal flow on the real product. -/
def At (M N : D d k) (t : ℝ≥0) :=
  TensorTDA.Interleaved M N ((TensorTDA.diagonal (Fin d)).mono t)
    ((TensorTDA.diagonal (Fin d)).le_shift t)

theorem step_iff (X Y : Grid d k) (t : ℝ≥0) :
    step (t : ℝ) (cls X) (cls Y) ↔ At (diagram X) (diagram Y) t := by
  rw [step_cls]
  constructor
  · rintro ⟨I⟩
    exact ⟨⟨I.f.app, I.f.nat⟩, ⟨I.g.app, I.g.nat⟩, I.fg, I.gf⟩
  · rintro ⟨f, g, fg, gf⟩
    exact ⟨⟨t.property, ⟨f.app, f.comm⟩, ⟨g.app, g.comm⟩, fg, gf⟩⟩

/-- The complementary path, expressed solely with R1 diagrams and comparisons. -/
theorem interpolate {M N : D d k} (hm : Regular M) (hn : Regular N)
    {t : ℝ≥0} (H : At M N t) :
    ∃ P : Icc (0 : ℝ) (t : ℝ) → D d k,
      (∀ a, Regular (P a)) ∧
      Same (P ⟨0, start t.property⟩) M ∧ Same (P ⟨t, finish t.property⟩) N ∧
      (∀ a b, At (P a) (P b) ⟨|b.val-a.val|, abs_nonneg _⟩) ∧
      (∀ a, mass (P a) + mass (P ⟨t-a.val, opposite a.property⟩) ≤ mass M + mass N) := by
  obtain ⟨I⟩ := (step_cls (pack M hm) (pack N hn) t).mp
    ((step_iff _ _ t).mpr H)
  obtain ⟨P, ⟨l⟩, ⟨r⟩, hs, hb⟩ := interpolation I
  refine ⟨fun a => diagram (P a), fun a => regular _, ⟨l.app, l.nat⟩, ⟨r.app, r.nat⟩, ?_, hb⟩
  intro a b
  exact (step_iff _ _ _).mp ((step_cls _ _ _).mpr (hs a b))

/-- Binary direct sum within R1's diagram type. -/
def plus (M N : D d k) : D d k where
  obj p := { carrier := (M.obj p).carrier × (N.obj p).carrier,
             add := inferInstance, mod := inferInstance, finite := inferInstance }
  map a := (M.map a).prodMap (N.map a)
  map_id p x := Prod.ext (M.map_id p x.1) (N.map_id p x.2)
  map_comp a b x := Prod.ext (M.map_comp a b x.1) (N.map_comp a b x.2)

theorem diagram_sum (X Y : Grid d k) :
    diagram (X.sum Y) = plus (diagram X) (diagram Y) := rfl

theorem regular_plus {M N : D d k} (hm : Regular M) (hn : Regular N) :
    Regular (plus M N) :=
  regular ((pack M hm).sum (pack N hn))

def auxCost (M N : D d k) (t : ℝ≥0) : ℝ :=
  sInf {r | ∃ Z : D d k, Regular Z ∧ At (plus M Z) (plus N Z) t ∧ mass Z = r}

theorem auxCost_eq {M N : D d k} (hm : Regular M) (hn : Regular N) (t : ℝ≥0) :
    auxCost M N t = cost (pack M hm) (pack N hn) t := by
  unfold auxCost cost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨Z, hz, ha, hv⟩
    refine ⟨pack Z hz, ?_, hv⟩
    exact (step_cls _ _ _).mp ((step_iff _ _ t).mpr ha)
  · rintro ⟨Z, ha, hv⟩
    refine ⟨diagram Z, regular Z, ?_, hv⟩
    exact (step_iff ((pack M hm).sum Z) ((pack N hn).sum Z) t).mp
      ((step_cls _ _ _).mpr ha)

variable [NeZero d]

/-- The finite cost law directly for R1 diagrams and their admissible stabilizers. -/
theorem auxCost_refines {M N : D d k} (hm : Regular M) (hn : Regular N)
    (e h : ℝ≥0) (J : ℕ) (he : 0 < e) (hh : 0 < h) (hj : 0 < J)
    (hle : (h : ℝ) ≤ (J : ℝ) * (e : ℝ)) :
    auxCost M N e ≤ J * auxCost M N h + ((J : ℝ)-1) * ((mass M + mass N)/2) := by
  rw [auxCost_eq hm hn, auxCost_eq hm hn]
  exact refinement (pack M hm) (pack N hn) J he hh hj hle

/-- R1's extended nonnegative distance equals the R2 raw infimum
on these objects. The comparison at zero requires a separate enlargement. -/
theorem distance_eq (X Y : Grid d k) :
    TensorTDA.moduleDistance (TensorTDA.diagonal (Fin d)) (diagram X) (diagram Y) =
      ENNReal.ofReal ((geometry d k).raw (cls X) (cls Y)) := by
  let G := geometry d k
  let R := TensorTDA.moduleDistance (TensorTDA.diagonal (Fin d)) (diagram X) (diagram Y)
  have one : ∀ t : ℝ, 0 < t → G.step t (cls X) (cls Y) → R ≤ ENNReal.ofReal t := by
    intro t ht hs
    let u : ℝ≥0 := ⟨t, ht.le⟩
    have hu := (step_iff X Y u).mp hs
    have hcast : ENNReal.ofReal t = (u : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := u)
    rw [hcast]
    exact iInf_le_of_le u (iInf_le_of_le hu le_rfl)
  obtain ⟨r, hr, hw⟩ := G.step_exists (cls X) (cls Y)
  have fin : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (one r hr hw)
  apply le_antisymm
  · have hl : R.toReal ≤ G.raw (cls X) (cls Y) := by
      unfold Geometry.raw
      refine le_csInf ⟨r, hr, hw⟩ ?_
      rintro t ⟨ht,hs⟩
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (one t ht hs)
      rwa [ENNReal.toReal_ofReal ht.le] at hm
    exact (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal hl)
  · refine le_iInf fun t => le_iInf fun hs => ?_
    have ht := (step_iff X Y t).mpr hs
    have hr' : G.raw (cls X) (cls Y) ≤ (t : ℝ) := by
      apply le_of_forall_pos_le_add
      intro ε hε
      exact G.raw_le (add_pos_of_nonneg_of_pos t.property hε)
        (step_increase (le_add_of_nonneg_right hε.le) ht)
    exact (ENNReal.ofReal_le_ofReal hr').trans ENNReal.ofReal_coe_nnreal.le

theorem stabilized_le (X Y : Grid d k) :
    (geometry d k).dist (cls X) (cls Y) ≤
      ((X.mass + Y.mass)/2) *
        (TensorTDA.moduleDistance (TensorTDA.diagonal (Fin d)) (diagram X) (diagram Y)).toReal := by
  let G := geometry d k
  obtain ⟨r, hr, hw⟩ := G.step_exists (cls X) (cls Y)
  have nn : 0 ≤ G.raw (cls X) (cls Y) :=
    le_csInf ⟨r, hr, hw⟩ (fun _ h => h.1.le)
  rw [distance_eq, ENNReal.toReal_ofReal nn]
  exact G.dist_le_mean_raw (cls X) (cls Y)

end TensorTDA.R3.Interpolation.R1

#print axioms TensorTDA.R3.Interpolation.R1.diagram
#print axioms TensorTDA.R3.Interpolation.R1.Regular
#print axioms TensorTDA.R3.Interpolation.R1.pack
#print axioms TensorTDA.R3.Interpolation.R1.regular
#print axioms TensorTDA.R3.Interpolation.R1.roundtrip
#print axioms TensorTDA.R3.Interpolation.R1.roundtrip'
#print axioms TensorTDA.R3.Interpolation.R1.Same
#print axioms TensorTDA.R3.Interpolation.R1.mass
#print axioms TensorTDA.R3.Interpolation.R1.mass_eq
#print axioms TensorTDA.R3.Interpolation.R1.At
#print axioms TensorTDA.R3.Interpolation.R1.step_iff
#print axioms TensorTDA.R3.Interpolation.R1.interpolate
#print axioms TensorTDA.R3.Interpolation.R1.plus
#print axioms TensorTDA.R3.Interpolation.R1.diagram_sum
#print axioms TensorTDA.R3.Interpolation.R1.regular_plus
#print axioms TensorTDA.R3.Interpolation.R1.auxCost
#print axioms TensorTDA.R3.Interpolation.R1.auxCost_eq
#print axioms TensorTDA.R3.Interpolation.R1.auxCost_refines
#print axioms TensorTDA.R3.Interpolation.R1.distance_eq
#print axioms TensorTDA.R3.Interpolation.R1.stabilized_le
