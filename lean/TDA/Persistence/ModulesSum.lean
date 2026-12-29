import TDA.Persistence.ModulesBasic
import Mathlib.Algebra.DirectSum.Module

/-! # The coordinate model is a direct sum of indicators

A finite product of singleton fibers identifies with the supported vectors.
The resulting linear equivalence from the direct sum commutes with every
structure map, so it is an isomorphism of persistence modules.
-/
namespace TDA
noncomputable section
open scoped DirectSum

universe u

variable {I : Type} (𝕜 : Type u) [Field 𝕜] (U : I → Upset)

/-- Gather one scalar from each singleton fiber. -/
def coordinateEquiv (p : Plane) :
    (∀ i, ↥(Fiber 𝕜 (fun _ : Unit => U i) p)) ≃ₗ[𝕜] Fiber 𝕜 U p where
  toFun f := ⟨fun i => (f i).val (), fun i hi => (f i).property () hi⟩
  invFun x i := ⟨fun _ => x.val i, fun _ hi => x.property i hi⟩
  left_inv _ := funext fun _ => Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I]

/-- Each index contributes one indicator, with the multiplicity specified by I. -/
def sumFiberEquiv (p : Plane) :
    (⨁ i, ↥(Fiber 𝕜 (fun _ : Unit => U i) p)) ≃ₗ[𝕜] Fiber 𝕜 U p :=
  (DirectSum.linearEquivFunOnFintype 𝕜 I
    (fun i => ↥(Fiber 𝕜 (fun _ : Unit => U i) p))).trans (coordinateEquiv 𝕜 U p)

/-- Commutation with the direct sum of all singleton structure maps. -/
theorem sumFiberEquiv_natural {p q : Plane} (h : p ≤ q) :
    (sumFiberEquiv 𝕜 U q).toLinearMap.comp
      (DirectSum.lmap (fun i => fiberMap 𝕜 (fun _ : Unit => U i) h)) =
    (fiberMap 𝕜 U h).comp (sumFiberEquiv 𝕜 U p).toLinearMap :=
  LinearMap.ext fun _ => Subtype.ext rfl

end
end TDA
