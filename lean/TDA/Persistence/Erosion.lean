import TDA.Persistence.ErosionDiagram
import TDA.Persistence.Refinement

/-!
# Common refinement via the erosion neighborhood

[Definitions 2.6 and 4.12](https://arxiv.org/pdf/2305.15550) use an arbitrary
common module and an erosion subquotient for each original indecomposable
summand. The two sums here have finite indexed barcodes of nonempty upset
indicators. A repeated support contributes a separate choice for each copy.
The common module and its refined summands can have arbitrary structure maps.
-/
namespace TDA
noncomputable section
universe u v w

namespace Erosion
open Diagram
variable {𝕜 : Type u} [Field 𝕜] {I : Type} {t : ℝ}

/-- The one-summand predicate in the paper agrees with Definition 3.8,
even if the quotient was only specified up to natural isomorphism. -/
theorem indicator_neighborhood_iff (𝕜 : Type u) [Field 𝕜] (Z U : Upset) (ht : 0 ≤ t) :
    Neighborhood U ht (family 𝕜 (indicator Z)) ↔ Refines Z U t := by
  rw [neighborhood_iff]
  constructor
  · rintro ⟨W, hw, h⟩
    have h0 := (grade_zero_iff_iso 𝕜 (indicator Z) (indicator W)).mpr
      ((family_iso_iff _ _ _).mp h)
    obtain ⟨hzw, hwz⟩ := (indicator_iff 𝕜 Z W le_rfl).mp h0
    have e : Z = W := Upset.ext fun p =>
      ⟨fun hp => by simpa only [shift_zero] using hzw p hp,
       fun hp => by simpa only [shift_zero] using hwz p hp⟩
    exact e.symm ▸ hw
  · exact fun h => ⟨Z, h, Iso.refl _⟩

/-- One representative from the erosion neighborhood of each summand,
followed by a natural isomorphism to their direct sum. -/
def Refinement (U : I → Upset) (ht : 0 ≤ t) (Q : Diagram.{u,v} 𝕜) : Prop :=
  ∃ A : I → Diagram.{u,u} 𝕜, (∀ i, Neighborhood (U i) ht (A i)) ∧ Iso Q (sum A)

/-- Classification of refinements, allowing the summands to be presented
by arbitrary isomorphic representatives. -/
theorem refinement_iff [Fintype I] (U : I → Upset) (ht : 0 ≤ t)
    (Q : Diagram.{u,v} 𝕜) :
    Refinement U ht Q ↔ ∃ Z : I → Upset, (∀ i, Refines (Z i) (U i) t) ∧
      Iso Q (family 𝕜 Z) := by
  constructor
  · rintro ⟨A, hA, e⟩
    choose Z hz he using fun i => (neighborhood_iff _ ht _).mp (hA i)
    exact ⟨Z, hz, (e.trans (sum_iso he)).trans (sum_family_iso 𝕜 Z)⟩
  · rintro ⟨Z, hz, e⟩
    refine ⟨fun i => family 𝕜 (indicator (Z i)), ?_, e.trans (sum_family_iso 𝕜 Z).symm⟩
    intro i
    exact (neighborhood_iff _ ht _).mpr ⟨Z i, hz i, Iso.refl _⟩

/-- Refined summands in a different universe can be replaced by the
canonical representatives without imposing a size restriction. -/
theorem refinement_of_sum [Fintype I] {U : I → Upset} {ht : 0 ≤ t}
    {Q : Diagram.{u,v} 𝕜} {A : I → Diagram.{u,w} 𝕜}
    (hA : ∀ i, Neighborhood (U i) ht (A i)) (hQ : Iso Q (sum A)) :
    Refinement U ht Q := by
  choose Z hz he using fun i => (neighborhood_iff _ ht _).mp (hA i)
  exact (refinement_iff _ ht _).mpr
    ⟨Z, hz, (hQ.trans (sum_iso he)).trans (sum_family_iso 𝕜 Z)⟩

end Erosion
open Erosion

variable (𝕜 : Type u) [Field 𝕜] {I : Type}

/-- The shared module is quantified before the two choices of refinements. -/
def ErosionCommon (U V : I → Upset) (t : ℝ) : Prop :=
  ∃ (ht : 0 ≤ t) (Q : Diagram.{u,u} 𝕜), Refinement U ht Q ∧ Refinement V ht Q

variable [Fintype I] [DecidableEq I] (U V : I → Upset) {t : ℝ}

omit [DecidableEq I] in
/-- An arbitrary shared diagram, in any universe, suffices. Each of its
presentations is naturally isomorphic to a sum in the field's universe. -/
theorem erosionCommon_of_refinements (ht : 0 ≤ t) (Q : Diagram.{u,v} 𝕜)
    (hu : Refinement U ht Q) (hv : Refinement V ht Q) : ErosionCommon 𝕜 U V t := by
  obtain ⟨Z, hz, e⟩ := (refinement_iff _ ht Q).mp hu
  obtain ⟨W, hw, f⟩ := (refinement_iff _ ht Q).mp hv
  exact ⟨ht, Diagram.family 𝕜 Z,
    (refinement_iff _ ht _).mpr ⟨Z, hz, Diagram.Iso.refl _⟩,
    (refinement_iff _ ht _).mpr ⟨W, hw, e.symm.trans f⟩⟩

/-- Exactly the common-refinement predicate at every nonnegative scale. -/
theorem common_iff_erosion (ht : 0 ≤ t) : Common 𝕜 U V t ↔ ErosionCommon 𝕜 U V t := by
  rw [common_iff_iso]
  constructor
  · rintro ⟨Z, W, hz, hw, e⟩
    exact ⟨ht, Diagram.family 𝕜 Z,
      (refinement_iff _ ht _).mpr ⟨Z, hz, Diagram.Iso.refl _⟩,
      (refinement_iff _ ht _).mpr ⟨W, hw, (Diagram.family_iso_iff _ _ _).mpr e⟩⟩
  · rintro ⟨_, Q, hu, hv⟩
    obtain ⟨Z, hz, e⟩ := (refinement_iff _ ht Q).mp hu
    obtain ⟨W, hw, f⟩ := (refinement_iff _ ht Q).mp hv
    exact ⟨Z, W, hz, hw, (Diagram.family_iso_iff _ _ _).mp (e.symm.trans f)⟩

omit [DecidableEq I] in
/-- The grade-wise predicate underlying the extended distance is equivalent
to existence of a common refinement in Definition 4.12. -/
theorem gradeCommon_iff_erosion (ht : 0 ≤ t) :
    GradeCommon 𝕜 U V t ↔ ErosionCommon 𝕜 U V t := by
  classical
  exact (common_iff_grade 𝕜 U V t).symm.trans (common_iff_erosion 𝕜 U V ht)

omit [DecidableEq I] in
/-- The grade and erosion definitions give the same nonnegative scales. -/
theorem admissible_erosion_eq :
    (fun r : ℝ => 0 ≤ r ∧ GradeCommon 𝕜 U V r) =
      (fun r : ℝ => 0 ≤ r ∧ ErosionCommon 𝕜 U V r) :=
  funext fun _ => propext (and_congr_right fun ht => gradeCommon_iff_erosion 𝕜 U V ht)

/-- Matching is equivalent to an actual common subquotient refinement
for these two finite sums of nonempty upset indicators. -/
theorem erosion_iff_gradeMatched (ht : 0 ≤ t) :
    ErosionCommon 𝕜 U V t ↔ GradeMatched 𝕜 U V t := by
  rw [← common_iff_erosion 𝕜 U V ht, common_iff_matched 𝕜 U V ht, gradeMatched_iff 𝕜 U V ht]

/-- Passing to the real infimum preserves the characterization. -/
theorem fR_eq_erosion : fR 𝕜 U V = distance (ErosionCommon 𝕜 U V) := by
  unfold fR distance
  apply congrArg sInf
  ext t
  exact and_congr_right fun ht => common_iff_erosion 𝕜 U V ht

end
end TDA
