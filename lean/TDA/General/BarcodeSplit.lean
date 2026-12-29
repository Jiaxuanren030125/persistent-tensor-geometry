import TDA.General.Base

/-!
# Retracts from an arbitrary direct sum presentation

Transport injections and projections through a natural isomorphism.
The labels may form an infinite type. Finiteness enters only through
the support of a single vector in an algebraic direct sum.
-/
namespace TDA.General
noncomputable section
open Erosion Erosion.Diagram
open scoped DirectSum

universe u
variable {𝕜 : Type u} [Field 𝕜] {J : Type}
  {M : Diagram.{u,u} 𝕜} {X : J → Diagram.{u,u} 𝕜}

/-- A direct sum presentation gives pairwise orthogonal retracts resolving
the identity by a pointwise finite sum. -/
theorem sum_splits (h : Iso M (sum X)) :
    ∃ s : ∀ j, Split (X j) M,
      (∀ j k, j ≠ k → ∀ p y, (s j).proj.app p ((s k).inc.app p y) = 0) ∧
      ∀ p (x : M.obj p), ∃ t : Finset J,
        ∑ j ∈ t, (s j).inc.app p ((s j).proj.app p x) = x := by
  classical
  obtain ⟨e, he⟩ := h
  let Y (p : Plane) (j : J) := (X j).obj p
  change ∀ p, M.obj p ≃ₗ[𝕜] (⨁ j, (X j).obj p) at e
  change ∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : M.obj p),
    e q (M.map h x) = DirectSum.lmap (fun j => (X j).map h) (e p x) at he
  let inc (j : J) : Map (X j) M :=
    { app := fun p => (e p).symm.toLinearMap.comp (DirectSum.lof 𝕜 J (Y p) j)
      comm := by
        intro p q a x
        apply (e q).injective
        change e q ((e q).symm _) = e q (M.map a ((e p).symm _))
        rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
        exact (DirectSum.lmap_lof (fun k => (X k).map a) j x).symm }
  let proj (j : J) : Map M (X j) :=
    { app := fun p => (DirectSum.component 𝕜 J (Y p) j).comp (e p).toLinearMap
      comm := by
        intro p q a x
        change e q (M.map a x) j = (X j).map a (e p x j)
        rw [he]
        rfl }
  have coord (j k : J) (p : Plane) (y : (X k).obj p) :
      (proj j).app p ((inc k).app p y) =
        DirectSum.component 𝕜 J (Y p) j (DirectSum.lof 𝕜 J (Y p) k y) := by
    change DirectSum.component 𝕜 J (Y p) j (e p ((e p).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
  let s (j : J) : Split (X j) M :=
    ⟨inc j, proj j, fun p x =>
      (coord j j p x).trans (DirectSum.component.lof_self 𝕜 (M := Y p) j x)⟩
  refine ⟨s, ?_, ?_⟩
  · intro j k hjk p y
    exact (coord j k p y).trans (DirectSum.of_eq_of_ne (β := Y p) k j y hjk)
  · intro p x
    refine ⟨(e p x).support, ?_⟩
    have hx := congrArg (e p).symm (DirectSum.sum_support_of (e p x))
    rw [map_sum, LinearEquiv.symm_apply_apply] at hx
    exact hx

end
end TDA.General
