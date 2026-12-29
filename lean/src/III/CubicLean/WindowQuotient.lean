import KernelLift

/-!
# Quotienting out diagonal values

The objectwise linear equivalences from diagonal quotients to structure-map
kernels commute with *all* ordered-pair comparisons. This construction
applies to any presentation by two nested filtrations.
-/

namespace TensorTDA.Cubic

open Module

abbrev Window (P : Type*) [PartialOrder P] := {z : P × P // z.1 ≤ z.2}

def diag {P : Type*} [PartialOrder P] (a : P) : Window P := ⟨(a, a), le_rfl⟩

namespace Presentation

variable {K E P : Type*} [Field K] [AddCommGroup E] [Module K E] [PartialOrder P]
    (F : Presentation K E P)

/-- Ordered-pair filtration with diagonal values divided out. -/
def windows : Presentation K E (Window P) where
  U z := F.Lift z.val.1 z.val.2
  D z := F.D z.val.1
  up := fun _ _ h => F.lift_mono h.1 h.2
  rel := fun _ _ h => F.rel h.1
  sub z := F.rel_le_lift z.property

theorem windows_diagonal (z : Window P) :
    F.windows.D z = F.windows.U (diag z.val.1) :=
  (inf_eq_left.mpr (F.sub z.val.1)).symm

def toKernel (z : Window P) : F.windows.Fiber z →ₗ[K] F.Kernel z.property :=
  (F.windows.relations z).liftQ (F.descend z.property)
    (fun x hx => LinearMap.mem_ker.mpr ((F.descend_zero_iff z.property x).mpr hx))

theorem toKernel_project (z : Window P) (x : F.windows.U z) :
    F.toKernel z (F.windows.project z x) = F.descend z.property x :=
  rfl

theorem toKernel_bijective (z : Window P) : Function.Bijective (F.toKernel z) := by
  constructor
  · intro x y hxy
    obtain ⟨v, hv⟩ := F.windows.project_surjective z (x - y)
    have hz : F.toKernel z (F.windows.project z v) = 0 := by
      rw [hv, map_sub, hxy, sub_self]
    rw [F.toKernel_project, F.descend_zero_iff] at hz
    exact sub_eq_zero.mp (hv.symm.trans ((F.windows.project_zero_iff z v).mpr hz))
  · intro y
    obtain ⟨v, hv⟩ := F.descend_surjective z.property y
    exact ⟨F.windows.project z v, hv⟩

/-- The diagonal quotient is canonically isomorphic to the actual kernel. -/
noncomputable def kernelEquiv (z : Window P) : F.windows.Fiber z ≃ₗ[K] F.Kernel z.property :=
  LinearEquiv.ofBijective (F.toKernel z) (F.toKernel_bijective z)

theorem kernelEquiv_natural {z w : Window P} (h : z ≤ w) :
    (F.kernelMap z.property w.property h.1 h.2).comp (F.kernelEquiv z).toLinearMap =
      (F.kernelEquiv w).toLinearMap.comp (F.windows.arrow h) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := F.windows.project_surjective z x
  rfl

/-- A useful dimension calculation without lifting to an ordered pair. -/
theorem fiber_count [FiniteDimensional K E] (p : P) :
    finrank K (F.Fiber p) + finrank K (F.D p) = finrank K (F.U p) := by
  have hk : LinearMap.ker (F.project p) = LinearMap.range (Submodule.inclusion (F.sub p)) := by
    ext x
    rw [LinearMap.mem_ker, F.project_zero_iff]
    exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  have ht := (F.project p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (F.project_surjective p), finrank_top, hk,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)] at ht
  exact ht

end Presentation

#print axioms Presentation.windows_diagonal
#print axioms Presentation.toKernel_bijective
#print axioms Presentation.kernelEquiv
#print axioms Presentation.kernelEquiv_natural
#print axioms Presentation.fiber_count

end TensorTDA.Cubic
