import TDA.General.MatchingBase
import TDA.General.Barcode

/-!
# Independence of the chosen barcodes on the constructed examples

Any two presentations of the separated sums induce the same matching test
at every nonnegative scale. In particular, quantifying over all possible
presentations gives exactly the test on the explicit indicators.
-/
namespace TDA.General
open Erosion Erosion.Diagram

universe u

/-- For any chosen barcodes, including ones with initially unrestricted
index sets, matching is equivalent to matching the given indicators. -/
theorem pairing_iff (𝕜 : Type u) [Field 𝕜] {I L J K : Type} [Fintype I] [Fintype L]
    {U : I → Upset} {V : L → Upset} (hu : Summand.Separated U) (hv : Summand.Separated V)
    {X : J → Diagram.{u,u} 𝕜} {Y : K → Diagram.{u,u} 𝕜}
    (hx : Barcode (family 𝕜 U) X) (hy : Barcode (family 𝕜 V) Y)
    {t : ℝ} (ht : 0 ≤ t) : Pairing X Y ht ↔ GradeMatched 𝕜 U V t := by
  obtain ⟨e, he⟩ := barcode_recovery 𝕜 hu X hx
  obtain ⟨f, hf⟩ := barcode_recovery 𝕜 hv Y hy
  rw [← pairing_family_iff 𝕜 U V ht]
  constructor
  · intro h
    refine h.transport e.symm f.symm ?_ ?_
    · intro i
      simpa only [Equiv.apply_symm_apply] using he (e.symm i)
    · intro j
      simpa only [Equiv.apply_symm_apply] using hf (f.symm j)
  · intro h
    exact h.transport e f (fun i => (he i).symm) (fun j => (hf j).symm)

/-- The forward construction from a prescribed matching needs no separation.
In particular, the same upset may occur in several summands. -/
theorem matching_of_grade (𝕜 : Type u) [Field 𝕜] {I L : Type} [Fintype I] [Fintype L]
    {U : I → Upset} {V : L → Upset} {t : ℝ} (ht : 0 ≤ t) (h : GradeMatched 𝕜 U V t) :
    Matching (family 𝕜 U) (family 𝕜 V) ht :=
  ⟨I, L, _, _, barcode_family 𝕜 U, barcode_family 𝕜 V, (pairing_family_iff 𝕜 U V ht).mpr h⟩

/-- A matching with arbitrary barcode choices exists exactly when a
partial matching of the specified summand labels does. -/
theorem matching_iff_families (𝕜 : Type u) [Field 𝕜] {I L : Type} [Fintype I] [Fintype L]
    {U : I → Upset} {V : L → Upset}
    (hu : Summand.Separated U) (hv : Summand.Separated V) {t : ℝ} (ht : 0 ≤ t) :
    Matching (family 𝕜 U) (family 𝕜 V) ht ↔ GradeMatched 𝕜 U V t := by
  constructor
  · rintro ⟨J, K, X, Y, hx, hy, hp⟩
    exact (pairing_iff 𝕜 hu hv hx hy ht).mp hp
  · exact matching_of_grade 𝕜 ht

/-- For the same index type, the statement used to compare distances. -/
theorem matching_iff (𝕜 : Type u) [Field 𝕜] {I : Type} [Fintype I] {U V : I → Upset}
    (hu : Summand.Separated U) (hv : Summand.Separated V) {t : ℝ} (ht : 0 ≤ t) :
    Matching (family 𝕜 U) (family 𝕜 V) ht ↔ GradeMatched 𝕜 U V t :=
  matching_iff_families 𝕜 hu hv ht

/-- Any fixed pair of barcodes of these diagrams may be used in place
of the existential choice in the definition of a matching. -/
theorem matching_iff_pairing (𝕜 : Type u) [Field 𝕜] {I L J K : Type} [Fintype I] [Fintype L]
    {U : I → Upset} {V : L → Upset} (hu : Summand.Separated U) (hv : Summand.Separated V)
    {X : J → Diagram.{u,u} 𝕜} {Y : K → Diagram.{u,u} 𝕜}
    (hx : Barcode (family 𝕜 U) X) (hy : Barcode (family 𝕜 V) Y)
    {t : ℝ} (ht : 0 ≤ t) : Matching (family 𝕜 U) (family 𝕜 V) ht ↔ Pairing X Y ht :=
  (matching_iff_families 𝕜 hu hv ht).trans (pairing_iff 𝕜 hu hv hx hy ht).symm

end TDA.General
