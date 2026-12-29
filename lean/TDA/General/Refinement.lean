import TDA.General.Barcode
import TDA.General.Neighborhood

/-! # Common refinement using arbitrary decompositions

The two parties may choose completely different barcodes. Only the refined
module Q must be shared. On the examples each choice reduces to the canonical
presentation by an actual isomorphism of diagrams. -/
namespace TDA.General

open Erosion Erosion.Diagram
open scoped DirectSum
universe u
variable {𝕜 : Type u} [Field 𝕜] {I J : Type}

/-- A bijection of summand labels induces a natural isomorphism of direct sums. -/
theorem sum_reindex (A : J → Diagram.{u,u} 𝕜) (e : J ≃ I) :
    Iso (sum A) (sum (fun i => A (e.symm i))) := by
  refine ⟨fun p => DirectSum.lequivCongrLeft 𝕜 (M := fun j => (A j).obj p) e, ?_⟩
  intro p q h x
  change (⨁ j, (A j).obj p) at x
  apply DFinsupp.ext
  intro i
  rfl

/-- A refinement may choose any indecomposable decomposition of the original module. -/
def Refined (M Q : Diagram.{u,u} 𝕜) {t : ℝ} (ht : 0 ≤ t) : Prop :=
  ∃ (J : Type) (X Y : J → Diagram.{u,u} 𝕜), Barcode M X ∧
    (∀ j, EN (X j) (Y j) ht) ∧ Iso Q (sum Y)

/-- A single arbitrary module, with two possibly different presentations. -/
def HasCommon (M N : Diagram.{u,u} 𝕜) {t : ℝ} (ht : 0 ≤ t) : Prop :=
  ∃ Q : Diagram.{u,u} 𝕜, Refined M Q ht ∧ Refined N Q ht

variable [Fintype I] {U V : I → Upset} {t : ℝ}

/-- For a finite separated family of upsets, a diagram refines the sum at scale
`t` exactly when it is a sum of erosion refinements of the given indicators up to isomorphism. -/
theorem refined_iff_family (hU : Summand.Separated U) (Q : Diagram.{u,u} 𝕜) (ht : 0 ≤ t) :
    Refined (family 𝕜 U) Q ht ↔ Erosion.Refinement U ht Q := by
  constructor
  · rintro ⟨J, X, Y, hX, hY, hQ⟩
    obtain ⟨e, he⟩ := barcode_recovery 𝕜 hU X hX
    refine ⟨fun i => Y (e.symm i), ?_, hQ.trans (sum_reindex Y e)⟩
    intro i
    have hy := (en_indicator (Y := Y (e.symm i)) (he (e.symm i)) ht).mp (hY (e.symm i))
    simpa only [e.apply_symm_apply] using hy
  · rintro ⟨Y, hY, hQ⟩
    refine ⟨I, _, Y, barcode_family 𝕜 U, fun i => ?_, hQ⟩
    exact (en_indicator (Iso.refl _) ht).mpr (hY i)

/-- Two finite separated families of upsets have a common refinement at scale
`t` exactly when their specified indicator sums pass the grade-wise refinement test. -/
theorem common_iff_family (𝕜 : Type u) [Field 𝕜] (hU : Summand.Separated U)
    (hV : Summand.Separated V) (ht : 0 ≤ t) :
    HasCommon (family 𝕜 U) (family 𝕜 V) ht ↔ GradeCommon 𝕜 U V t := by
  rw [gradeCommon_iff_erosion 𝕜 U V ht]
  constructor
  · rintro ⟨Q, h, k⟩
    exact ⟨ht, Q, (refined_iff_family hU Q ht).mp h, (refined_iff_family hV Q ht).mp k⟩
  · rintro ⟨_, Q, h, k⟩
    exact ⟨Q, (refined_iff_family hU Q ht).mpr h, (refined_iff_family hV Q ht).mpr k⟩

end TDA.General
