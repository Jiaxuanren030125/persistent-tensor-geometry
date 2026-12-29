import WindowQuotient
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Hooks from principal summands on ordered pairs

Each label `i` starts at `u i` and is killed at `u i ⊔ v i`. No order between
the original endpoints is assumed. Labels, including coincident pairs, are
retained separately.
-/

namespace TensorTDA.Cubic

open Module

variable {G P : Type*} [Lattice P]

namespace Hooks

variable (K : Type*) [Field K] (u v : G → P)

/-- Restricting an arbitrary principal to ordered pairs raises its second endpoint. -/
theorem restrict_principal (z : Window P) (i : G) :
    (u i, v i) ≤ z.val ↔ (u i, u i ⊔ v i) ≤ z.val := by
  rw [Prod.le_def, Prod.le_def, sup_le_iff]
  exact ⟨fun h => ⟨h.1, h.1.trans z.property, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- The live labels at a source. -/
def live (p : P) : Set G := {i | u i ≤ p} \ {i | u i ⊔ v i ≤ p}

theorem mem_live (p : P) (i : G) : i ∈ live u v p ↔ u i ≤ p ∧ ¬ v i ≤ p := by
  simp only [live, Set.mem_sdiff, Set.mem_setOf_eq, sup_le_iff]
  exact ⟨fun h => ⟨h.1, fun hv => h.2 ⟨h.1, hv⟩⟩, fun h => ⟨h.1, fun hv => h.2 hv.2⟩⟩

variable [Finite G]

theorem active_count {T : Type*} [SemilatticeInf T] (s : G → T) (p : T) :
    finrank K (active K s p) = {i | s i ≤ p}.ncard :=
  Pi.dim_spanSubset

/-- Sum of hook modules, realized as a quotient of nested coordinate spaces. -/
def diagram : Presentation K (G → K) P where
  U := active K u
  D := active K (fun i => u i ⊔ v i)
  up := active_mono K _
  rel := active_mono K _
  sub p := by
    intro x hx
    exact mem_active.mpr fun i hi =>
      mem_active.mp hx i (fun h => hi (le_sup_left.trans h))

/-- The restricted principal sum before killing its diagonal. -/
def principal (z : Window P) : Submodule K (G → K) :=
  active K (fun i => (u i, v i)) z.val

theorem principal_eq (z : Window P) :
    (diagram K u v).windows.U z = principal K u v z := by
  change active K (fun i => u i ⊔ v i) z.val.2 ⊓ active K u z.val.1 =
    active K (fun i => (u i, v i)) z.val
  apply le_antisymm
  · intro x hx
    apply mem_active.mpr
    intro i hi
    by_cases hu : u i ≤ z.val.1
    · exact mem_active.mp hx.1 i (fun h => hi ((restrict_principal u v z i).mpr ⟨hu, h⟩))
    · exact mem_active.mp hx.2 i hu
  · intro x hx
    exact ⟨mem_active.mpr (fun i hi => mem_active.mp hx i
      (fun h => hi ((restrict_principal u v z i).mp h).2)),
      mem_active.mpr (fun i hi => mem_active.mp hx i (fun h => hi h.1))⟩

theorem diagonal_eq (z : Window P) :
    (diagram K u v).windows.D z = principal K u v (diag z.val.1) :=
  ((diagram K u v).windows_diagonal z).trans (principal_eq K u v _)

/-- The quotient presentation is the sum of restricted principals modulo
their diagonal images, and the identification with kernels is natural. -/
theorem principal_kernel (z : Window P) :
    (diagram K u v).windows.U z = principal K u v z ∧
    (diagram K u v).windows.D z = principal K u v (diag z.val.1) ∧
    Nonempty ((diagram K u v).windows.Fiber z ≃ₗ[K] (diagram K u v).Kernel z.property) :=
  ⟨principal_eq K u v z, diagonal_eq K u v z, ⟨(diagram K u v).kernelEquiv z⟩⟩

theorem fiber_count (p : P) :
    finrank K ((diagram K u v).Fiber p) = (live u v p).ncard := by
  have ht := (diagram K u v).fiber_count p
  change finrank K ((diagram K u v).Fiber p) +
    finrank K (active K (fun i => u i ⊔ v i) p) = finrank K (active K u p) at ht
  simp only [active_count] at ht
  have hs : {i | u i ⊔ v i ≤ p} ⊆ {i | u i ≤ p} := fun _ h => le_sup_left.trans h
  exact Nat.add_right_cancel (ht.trans (Set.ncard_sdiff_add_ncard_of_subset hs).symm)

/-- Only labels active at the source and killed by the target contribute. -/
theorem kernel_count (z : Window P) :
    finrank K ((diagram K u v).Kernel z.property) =
      {i | u i ≤ z.val.1 ∧ v i ≤ z.val.2 ∧ ¬ v i ≤ z.val.1}.ncard := by
  have ht := (diagram K u v).windows.fiber_count z
  rw [((diagram K u v).kernelEquiv z).finrank_eq, principal_eq, diagonal_eq] at ht
  have hc : ∀ w : Window P, finrank K (principal K u v w) =
      {i | (u i, v i) ≤ w.val}.ncard :=
    fun w => active_count K (fun i => (u i, v i)) w.val
  rw [hc, hc] at ht
  have hs : {i | (u i, v i) ≤ (diag z.val.1).val} ⊆ {i | (u i, v i) ≤ z.val} :=
    fun _ h => ⟨h.1, h.2.trans z.property⟩
  have he : {i | (u i, v i) ≤ z.val} \ {i | (u i, v i) ≤ (diag z.val.1).val} =
      {i | u i ≤ z.val.1 ∧ v i ≤ z.val.2 ∧ ¬ v i ≤ z.val.1} := by
    ext i
    exact ⟨fun h => ⟨h.1.1, h.1.2, fun hv => h.2 ⟨h.1.1, hv⟩⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, fun hv => h.2.2 hv.2⟩⟩
  rw [← he]
  exact Nat.add_right_cancel (ht.trans (Set.ncard_sdiff_add_ncard_of_subset hs).symm)

section Basis

theorem unit_mem (p : P) (i : G) (h : u i ≤ p) :
    Pi.basisFun K G i ∈ (diagram K u v).U p :=
  Submodule.subset_span ⟨i, h, rfl⟩

/-- The image of the `i`th standard coordinate vector. -/
noncomputable def generator (p : P) (i : G) (hi : u i ≤ p) : (diagram K u v).Fiber p :=
  (diagram K u v).project p ⟨Pi.basisFun K G i, unit_mem K u v p i hi⟩

theorem generator_zero (p : P) (i : G) (hi : u i ≤ p) :
    generator K u v p i hi = 0 ↔ v i ≤ p := by
  classical
  rw [generator, Presentation.project_zero_iff]
  constructor
  · intro h
    by_contra hv
    have he := mem_active.mp h i (fun hle => hv (le_sup_right.trans hle))
    change Pi.basisFun K G i i = 0 at he
    simp at he
  · exact fun hv => Submodule.subset_span ⟨i, sup_le hi hv, rfl⟩

theorem generator_arrow {p q : P} (h : p ≤ q) (i : G) (hi : u i ≤ p) :
    (diagram K u v).arrow h (generator K u v p i hi) = generator K u v q i (hi.trans h) :=
  rfl

noncomputable def vector (p : P) (i : live u v p) : (diagram K u v).Fiber p :=
  generator K u v p i.val i.property.1

theorem spans (p : P) :
    ⊤ ≤ Submodule.span K (Set.range (vector K u v p)) := by
  let L := Submodule.span K (Set.range (vector K u v p))
  intro y _
  obtain ⟨⟨x, hx⟩, rfl⟩ := (diagram K u v).project_surjective p y
  change x ∈ Submodule.span K (Pi.basisFun K G '' {i | u i ≤ p}) at hx
  refine Submodule.span_induction (p := fun x hx =>
    (diagram K u v).project p ⟨x, hx⟩ ∈ L) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    change generator K u v p i hi ∈ L
    by_cases hv : v i ≤ p
    · rw [(generator_zero K u v p i hi).mpr hv]
      exact L.zero_mem
    · exact Submodule.subset_span ⟨⟨i, (mem_live u v p i).mpr ⟨hi, hv⟩⟩, rfl⟩
  · change (diagram K u v).project p 0 ∈ L
    rw [map_zero]
    exact L.zero_mem
  · intro x y hx hy hx' hy'
    change (diagram K u v).project p (⟨x, hx⟩ + ⟨y, hy⟩) ∈ L
    rw [map_add]
    exact L.add_mem hx' hy'
  · intro c x hx hx'
    change (diagram K u v).project p (c • ⟨x, hx⟩) ∈ L
    rw [map_smul]
    exact L.smul_mem c hx'

/-- A basis indexed by the actual surviving hook labels. -/
noncomputable def basis (p : P) : Basis (live u v p) K ((diagram K u v).Fiber p) := by
  letI := Fintype.ofFinite (live u v p)
  exact basisOfTopLeSpanOfCardEqFinrank (vector K u v p) (spans K u v p)
    (by rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, fiber_count])

theorem basis_apply (p : P) (i : live u v p) :
    basis K u v p i = generator K u v p i.val i.property.1 := by
  simp only [basis, coe_basisOfTopLeSpanOfCardEqFinrank, vector]

theorem basis_survives {p q : P} (h : p ≤ q) (i : live u v p) (hq : i.val ∈ live u v q) :
    (diagram K u v).arrow h (basis K u v p i) = basis K u v q ⟨i.val, hq⟩ := by
  rw [basis_apply, basis_apply, generator_arrow]

theorem basis_dies {p q : P} (h : p ≤ q) (i : live u v p) (hq : v i.val ≤ q) :
    (diagram K u v).arrow h (basis K u v p i) = 0 := by
  rw [basis_apply, generator_arrow, generator_zero]
  exact hq

end Basis

#print axioms restrict_principal
#print axioms principal_eq
#print axioms diagonal_eq
#print axioms principal_kernel
#print axioms mem_live
#print axioms fiber_count
#print axioms kernel_count
#print axioms generator_zero
#print axioms generator_arrow
#print axioms spans
#print axioms basis
#print axioms basis_survives
#print axioms basis_dies

end Hooks

end TensorTDA.Cubic
