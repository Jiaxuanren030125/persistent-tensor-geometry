import TDA.Persistence.Main
import TDA.Persistence.Erosion
import TDA.Persistence.IndicatorImages

/-!
# Refinements as subquotients and indecomposable summands as unsplit images

This is a second statement of the persistence conclusion in the original
scale formulation. The would-be common module is an arbitrary diagram.
It is not assumed to have a particular basis or support.
-/
namespace TDA
noncomputable section
open scoped ENNReal
open Erosion

universe u v
variable (𝕜 : Type u) [Field 𝕜] {I : Type}

/-- Pointwise equivalent tests at all nonnegative scales have equal infima. -/
theorem infScale_congr {P Q : ℝ → Prop} (h : ∀ t : ℝ, 0 ≤ t → (P t ↔ Q t)) :
    infScale P = infScale Q := by
  have h' : (fun t => 0 ≤ t ∧ P t) = (fun t => 0 ≤ t ∧ Q t) :=
    funext fun t => propext (and_congr_right (h t))
  exact congrArg (fun A : ℝ → Prop => ⨅ t : Subtype A, ENNReal.ofReal t.val) h'

/-- Compute indicator refinement distance using erosion subquotients. -/
theorem refinementDistance_eq_erosion [Fintype I] (U V : I → Upset) :
    refinementDistance 𝕜 U V = infScale (ErosionCommon 𝕜 U V) :=
  infScale_congr fun _ ht => gradeCommon_iff_erosion 𝕜 U V ht

/-- No convention on the infimum of the empty set is needed for this equality. -/
theorem matching_refinement_equal [Fintype I] (U V : I → Upset) :
    bottleneckDistance 𝕜 U V = refinementDistance 𝕜 U V := by
  classical
  rw [refinementDistance_eq_erosion]
  exact infScale_congr fun _ ht => (erosion_iff_gradeMatched 𝕜 U V ht).symm

/-- A summand is represented by the image of a projection. Its indecomposability
is tested by excluding any pair of nonzero complementary stable submodules. -/
def indecomposableRanks (U : I → Upset) : Set ℕ :=
  {n | ∃ f : Natural 𝕜 U U 0, Summand.Projection f ∧ Summand.Unsplit f ∧
    ∃ p, Module.finrank 𝕜 (Summand.image f p) = n}

/-- Unsplit projection images and primitive projections give the same rank supremum. -/
theorem rank_eq_sup (U : I → Upset) :
    summandRank 𝕜 U = sSup (indecomposableRanks 𝕜 U) :=
  congrArg sSup (Summand.ranks_eq_unsplit 𝕜 U)

/-- With ε = r = 1, even arbitrary common modules are ruled out at scale a.
The module Q may take its values in any fixed universe. -/
theorem counterexample_erosion (a : ℝ) (ha : 0 ≤ a) :
    ∃ (n : ℕ), 0 < n ∧ ∃ U V : Fin n → Upset,
      (∀ p, FiniteDimensional 𝕜 (Fiber 𝕜 U p)) ∧
      (∀ p, FiniteDimensional 𝕜 (Fiber 𝕜 V p)) ∧
      IsGreatest (indecomposableRanks 𝕜 U) 1 ∧
      GradeInterleaved 𝕜 U V 1 ∧ ¬ GradeMatched 𝕜 U V a ∧
      ¬ ∃ Q : Diagram.{u,v} 𝕜, Refinement U ha Q ∧ Refinement V ha Q := by
  obtain ⟨c, hc, hac⟩ := cutoff_above a
  obtain ⟨n, hn, U, V, h⟩ := gap_at_cutoff 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨n, hn, U, V, fiber_finiteDimensional 𝕜 U, fiber_finiteDimensional 𝕜 V,
    ?_, h.grade_unit, ?_, ?_⟩
  · unfold indecomposableRanks
    rw [← Summand.ranks_eq_unsplit 𝕜 U]
    exact Summand.ranks_max 𝕜 (U := U) h.sepU
  · exact fun hm => h.obstruction a hac.le ((gradeMatched_iff 𝕜 U V ha).mp hm)
  · rintro ⟨Q, hU, hV⟩
    exact h.no_common ha hac.le ((common_iff_erosion 𝕜 U V ha).mpr
      (erosionCommon_of_refinements 𝕜 U V ha Q hU hV))

end
end TDA
