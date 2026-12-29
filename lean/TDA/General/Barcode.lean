import TDA.General.BarcodeSplit
import TDA.General.Split

/-!
# Barcode recovery for separated finite sums of upset indicators

A proposed decomposition may have arbitrary diagrams as factors, even
with a priori infinitely many labels. Orthogonality and completeness
force the summands to recover every coordinate exactly once.
-/
namespace TDA.General
open Erosion Erosion.Diagram

universe u

/-- The given family is itself an indecomposable decomposition.
This direction does not need separation. -/
theorem barcode_family (𝕜 : Type u) [Field 𝕜] {I : Type} [Fintype I] (U : I → Upset) :
    Barcode (family 𝕜 U) (fun i => family 𝕜 (indicator (U i))) :=
  ⟨fun i => indicator_indecomp 𝕜 (U i), (sum_family_iso 𝕜 U).symm⟩

/-- The summands in any barcode of the separated sum coincide, up to
natural isomorphism and a bijection of indices, with the given indicators. -/
theorem barcode_recovery (𝕜 : Type u) [Field 𝕜] {I J : Type} [Fintype I]
    {U : I → Upset} (hU : Summand.Separated U) (X : J → Diagram.{u,u} 𝕜)
    (hX : Barcode (family 𝕜 U) X) :
    ∃ e : J ≃ I, ∀ j, Iso (X j) (family 𝕜 (indicator (U (e j)))) := by
  obtain ⟨s, ortho, total⟩ := sum_splits hX.2
  have hd : Summand.Decomposition (fun j => (s j).asNatural) := by
    refine ⟨fun j => (s j).primitive (hX.1 j), ?_, ?_⟩
    · intro j k hjk p x
      have h := (s j).asNatural.comm (shift_zero p).le ((s k).asNatural.app p x)
      refine h.symm.trans ?_
      change ((s j).inc.app p ((s j).proj.app p
        ((s k).inc.app p ((s k).proj.app p x)))).val = 0
      rw [ortho j k hjk, map_zero]
      rfl
    · intro p x
      obtain ⟨t, ht⟩ := total p x
      refine ⟨t, ?_⟩
      let v : J → Fiber 𝕜 U p := fun j => (s j).inc.app p ((s j).proj.app p x)
      have hv : ∑ j ∈ t, v j = x := ht
      exact (map_sum (Fiber 𝕜 U p).subtype v t).symm.trans
        (congrArg (Fiber 𝕜 U p).subtype hv)
  obtain ⟨e, he⟩ := hd.coordinates hU
  exact ⟨e, fun j => (s j).iso_of_coordinate (he j)⟩

end TDA.General
