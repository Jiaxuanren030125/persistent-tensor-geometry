import TDA.Persistence.ModulesSum
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrix description of interleavings

A natural transformation is determined by its value at a common upper
grade of all source summands. Comparing through a coordinatewise maximum
then identifies its value even at grades incomparable with that grade.
Conversely a matrix supported on shifted inclusions restricts to a natural
family of linear maps. This proves the criterion in both directions.
-/
namespace TDA
noncomputable section

universe u

variable {I J : Type} {𝕜 : Type u} [Field 𝕜] {U : I → Upset} {V : J → Upset}
    {t : ℝ}

/-- All summands in a finite family of nonempty upsets are active at some grade. -/
theorem common_grade [Finite I] (U : I → Upset) : ∃ q : Plane, ∀ i, q ∈ U i := by
  choose p hp using fun i => (U i).nonempty
  obtain ⟨q, hq⟩ := Finite.exists_le p
  exact ⟨q, fun i => (U i).upper (hq i) (hp i)⟩

/-- At a common grade every ambient vector is a fiber vector. -/
def fullFiber {q : Plane} (hq : ∀ i, q ∈ U i) : (I → 𝕜) →ₗ[𝕜] Fiber 𝕜 U q :=
  LinearMap.id.codRestrict (Fiber 𝕜 U q) fun _ i hi => (hi (hq i)).elim

/-- Viewing a vector in a fully active fiber preserves all its coordinates. -/
@[simp] theorem fullFiber_val {q : Plane} (hq : ∀ i, q ∈ U i) (x : I → 𝕜) :
    (fullFiber hq x).val = x := rfl

/-- A natural map sends the same input vector to the same output at any two grades. -/
theorem Natural.eq_of_same_vector (f : Natural 𝕜 U V t) {p q : Plane}
    (x : Fiber 𝕜 U p) (y : Fiber 𝕜 U q) (h : x.val = y.val) :
    (f.app p x).val = (f.app q y).val := by
  have hp : p ≤ p ⊔ q := le_sup_left
  have hq : q ≤ p ⊔ q := le_sup_right
  have e : fiberMap 𝕜 U hp x = fiberMap 𝕜 U hq y := Subtype.ext h
  rw [← f.comm hp x, e, f.comm hq y]

/-- Obtain a single coefficient matrix from an arbitrary shifted morphism. -/
theorem Natural.exists_matrix [Fintype I] (f : Natural 𝕜 U V t) :
    ∃ A : Matrix J I 𝕜, Respects U V t A ∧
      ∀ p (x : Fiber 𝕜 U p), (f.app p x).val = A.mulVec x.val := by
  classical
  obtain ⟨q, hq⟩ := common_grade U
  let L : (I → 𝕜) →ₗ[𝕜] (J → 𝕜) :=
    (Fiber 𝕜 V (shift q t)).subtype.comp ((f.app q).comp (fullFiber hq))
  let A := LinearMap.toMatrix' L
  have hA : ∀ p (x : Fiber 𝕜 U p), (f.app p x).val = A.mulVec x.val := by
    intro p x
    rw [show A = LinearMap.toMatrix' L from rfl, LinearMap.toMatrix'_mulVec]
    exact f.eq_of_same_vector x (fullFiber hq x.val) rfl
  refine ⟨A, ?_, hA⟩
  intro i j hij p hp
  by_contra h
  have hi : Pi.single i (1 : 𝕜) ∈ Fiber 𝕜 U p := by
    intro a ha
    have hne : a ≠ i := by rintro rfl; exact ha hp
    exact Pi.single_eq_of_ne hne _
  let e : Fiber 𝕜 U p := ⟨Pi.single i 1, hi⟩
  have he : (f.app p e).val j = 0 := (f.app p e).property j h
  rw [hA, show e.val = Pi.single i 1 from rfl, Matrix.mulVec_single_one] at he
  exact hij he

/-- All columns are visible at a common grade, so the representing matrix is unique. -/
theorem Natural.existsUnique_matrix [Fintype I] (f : Natural 𝕜 U V t) :
    ∃! A : Matrix J I 𝕜, Respects U V t A ∧
      ∀ p (x : Fiber 𝕜 U p), (f.app p x).val = A.mulVec x.val := by
  obtain ⟨A, hA, ha⟩ := f.exists_matrix
  refine ⟨A, ⟨hA, ha⟩, ?_⟩
  rintro B ⟨_, hb⟩
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨q, hq⟩ := common_grade U
  exact (hb q (fullFiber hq x)).symm.trans (ha q (fullFiber hq x))

/-- The linear action of a matrix with permitted coefficients preserves the
required supports at every grade, including at their boundary. -/
theorem Respects.mulVec_mem [Fintype I] {A : Matrix J I 𝕜} (hA : Respects U V t A)
    (p : Plane) (x : Fiber 𝕜 U p) : A.mulVec x.val ∈ Fiber 𝕜 V (shift p t) := by
  intro j hj
  change ∑ i, A j i * x.val i = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : A j i = 0
  · exact mul_eq_zero_of_left h _
  · exact mul_eq_zero_of_right _ (x.property i (fun hp => hj (hA i j h p hp)))

/-- Restrict one matrix to all the fibers. -/
def Respects.toNatural [Fintype I] {A : Matrix J I 𝕜} (hA : Respects U V t A) :
    Natural 𝕜 U V t where
  app p := (A.mulVecLin.comp (Fiber 𝕜 U p).subtype).codRestrict
    (Fiber 𝕜 V (shift p t)) (hA.mulVec_mem p)
  comm _ _ := rfl

/-- The induced map acts on ambient vectors by multiplication by `A`. -/
@[simp] theorem Respects.toNatural_apply [Fintype I] {A : Matrix J I 𝕜}
    (hA : Respects U V t A) (p : Plane) (x : Fiber 𝕜 U p) :
    (hA.toNatural.app p x).val = A.mulVec x.val := rfl

/-- Matrix equality follows by testing the composite at a common grade. -/
private theorem composite_identity [Fintype I] [Fintype J] [DecidableEq I]
    {f : Natural 𝕜 U V t} {g : Natural 𝕜 V U t}
    {A : Matrix J I 𝕜} {B : Matrix I J 𝕜}
    (hA : ∀ p (x : Fiber 𝕜 U p), (f.app p x).val = A.mulVec x.val)
    (hB : ∀ p (y : Fiber 𝕜 V p), (g.app p y).val = B.mulVec y.val)
    (h : ∀ p x, (g.app (shift p t) (f.app p x)).val = x.val) :
    B * A = 1 := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨p, hp⟩ := common_grade U
  have hx := h p (fullFiber hp x)
  rw [hB, hA, fullFiber_val, Matrix.mulVec_mulVec] at hx
  rw [Matrix.one_mulVec]
  exact hx

/-- The interleaving criterion for finite sums of upset indicators, proved
for arbitrary fields and nonnegative real scales. -/
theorem grade_iff_matrix (𝕜 : Type u) [Field 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (U V : I → Upset) {t : ℝ} (_ht : 0 ≤ t) :
    GradeInterleaved 𝕜 U V t ↔ Interleaved 𝕜 U V t := by
  constructor
  · rintro ⟨f, g, hgf, hfg⟩
    obtain ⟨A, hA, ha⟩ := f.exists_matrix
    obtain ⟨B, hB, hb⟩ := g.exists_matrix
    exact ⟨A, B, composite_identity hb ha hfg, composite_identity ha hb hgf, hA, hB⟩
  · rintro ⟨A, B, hAB, hBA, hA, hB⟩
    refine ⟨hA.toNatural, hB.toNatural, ?_, ?_⟩
    · intro p x
      rw [Respects.toNatural_apply, Respects.toNatural_apply, Matrix.mulVec_mulVec,
        hBA, Matrix.one_mulVec]
    · intro p y
      rw [Respects.toNatural_apply, Respects.toNatural_apply, Matrix.mulVec_mulVec,
        hAB, Matrix.one_mulVec]

/-- The real infimum used in the paper can equally be taken over the
grade-wise linear interleavings. -/
theorem dI_eq_grade (𝕜 : Type u) [Field 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (U V : I → Upset) : dI 𝕜 U V = distance (GradeInterleaved 𝕜 U V) := by
  unfold dI distance
  congr 1
  ext t
  exact and_congr_right fun ht => (grade_iff_matrix 𝕜 U V ht).symm

/-- A common refinement can use two presentations of the same module.
Here their isomorphism is expressed entirely in terms of grade-wise maps. -/
def GradeCommon (𝕜 : Type u) [Field 𝕜] (U V : I → Upset) (t : ℝ) : Prop :=
  ∃ Z W : I → Upset, (∀ i, Refines (Z i) (U i) t) ∧
    (∀ j, Refines (W j) (V j) t) ∧ GradeInterleaved 𝕜 Z W 0

/-- Matrix and fiberwise presentations of a common refinement agree at each scale. -/
theorem common_iff_grade (𝕜 : Type u) [Field 𝕜] [Fintype I] [DecidableEq I]
    (U V : I → Upset) (t : ℝ) : Common 𝕜 U V t ↔ GradeCommon 𝕜 U V t := by
  constructor
  · rintro ⟨Z, W, hZ, hW, hi⟩
    exact ⟨Z, W, hZ, hW, (grade_iff_matrix 𝕜 Z W le_rfl).mpr hi⟩
  · rintro ⟨Z, W, hZ, hW, hi⟩
    exact ⟨Z, W, hZ, hW, (grade_iff_matrix 𝕜 Z W le_rfl).mp hi⟩

/-- The common refinement distance equals the infimum computed with fiberwise maps. -/
theorem fR_eq_grade (𝕜 : Type u) [Field 𝕜] [Fintype I] [DecidableEq I]
    (U V : I → Upset) : fR 𝕜 U V = distance (GradeCommon 𝕜 U V) :=
  congrArg distance (funext fun t => propext (common_iff_grade 𝕜 U V t))

/-- A natural isomorphism, with no shift in either family. -/
def GradeIsomorphic (𝕜 : Type u) [Field 𝕜] (U : I → Upset) (V : J → Upset) : Prop :=
  ∃ e : ∀ p, Fiber 𝕜 U p ≃ₗ[𝕜] Fiber 𝕜 V p,
    ∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : Fiber 𝕜 U p),
      e q (fiberMap 𝕜 U h x) = fiberMap 𝕜 V h (e p x)

/-- At zero shift, the grade-interleaving equations are exactly natural
isomorphism. The index types need not agree in this statement. -/
theorem grade_zero_iff_iso (𝕜 : Type u) [Field 𝕜] (U : I → Upset) (V : J → Upset) :
    GradeInterleaved 𝕜 U V 0 ↔ GradeIsomorphic 𝕜 U V := by
  constructor
  · rintro ⟨f, g, hf, hg⟩
    let F := fun p => (fiberMap 𝕜 V (shift_zero p).le).comp (f.app p)
    let G := fun p => (fiberMap 𝕜 U (shift_zero p).le).comp (g.app p)
    have hgf (p : Plane) (x : Fiber 𝕜 U p) : G p (F p x) = x := by
      apply Subtype.ext
      exact (g.comm (shift_zero p).le (f.app p x)).trans (hf p x)
    have hfg (p : Plane) (x : Fiber 𝕜 V p) : F p (G p x) = x := by
      apply Subtype.ext
      exact (f.comm (shift_zero p).le (g.app p x)).trans (hg p x)
    refine ⟨fun p => LinearEquiv.ofLinear (F p) (G p)
      (LinearMap.ext (hfg p)) (LinearMap.ext (hgf p)), ?_⟩
    intro p q h x
    exact Subtype.ext (f.comm h x)
  · rintro ⟨e, he⟩
    have he' {p q : Plane} (h : p ≤ q) (y : Fiber 𝕜 V p) :
        (e q).symm (fiberMap 𝕜 V h y) = fiberMap 𝕜 U h ((e p).symm y) := by
      apply (e q).injective
      rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
    let f : Natural 𝕜 U V 0 :=
      { app := fun p => (fiberMap 𝕜 V (shift_zero p).ge).comp (e p).toLinearMap
        comm := fun h x => congrArg Subtype.val (he h x) }
    let g : Natural 𝕜 V U 0 :=
      { app := fun p => (fiberMap 𝕜 U (shift_zero p).ge).comp (e p).symm.toLinearMap
        comm := fun h y => congrArg Subtype.val (he' h y) }
    exact ⟨f, g,
      fun p x => (g.comm (shift_zero p).ge (e p x)).trans
        (congrArg Subtype.val ((e p).symm_apply_apply x)),
      fun p y => (f.comm (shift_zero p).ge ((e p).symm y)).trans
        (congrArg Subtype.val ((e p).apply_symm_apply y))⟩

/-- Refining each family separately and obtaining naturally isomorphic
sums is equivalent to the common-refinement predicate. -/
theorem common_iff_iso (𝕜 : Type u) [Field 𝕜] [Fintype I] [DecidableEq I]
    (U V : I → Upset) (t : ℝ) :
    Common 𝕜 U V t ↔ ∃ Z W : I → Upset, (∀ i, Refines (Z i) (U i) t) ∧
      (∀ j, Refines (W j) (V j) t) ∧ GradeIsomorphic 𝕜 Z W := by
  rw [common_iff_grade]
  simp only [GradeCommon, grade_zero_iff_iso]

end
end TDA
