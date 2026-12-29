import TDA.Persistence.Distances
import TDA.Persistence.IndicatorSummands
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENNReal.Operations

/-!
# Corollary 1 and the failure of a uniform refinement bound

The public distance functions take values in the extended nonnegative reals.
They use natural transformations, partial matchings with the zero-module
condition, and isomorphism of summandwise refinements, respectively.
-/
namespace TDA
noncomputable section
open scoped ENNReal
universe u

/-- The value is infinity if no finite scale works. -/
def infScale (P : ℝ → Prop) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ // 0 ≤ t ∧ P t}, ENNReal.ofReal t.val

/-- An admissible finite scale identifies the extended infimum with the real infimum. -/
theorem infScale_of_witness {P : ℝ → Prop} {t : ℝ} (ht : 0 ≤ t) (h : P t) :
    infScale P = ENNReal.ofReal (distance P) := by
  haveI : Nonempty {r : ℝ // 0 ≤ r ∧ P r} := ⟨⟨t, ht, h⟩⟩
  rw [infScale, ← ENNReal.ofReal_iInf, iInf, Subtype.range_val_subtype]
  rfl

variable {I : Type} (𝕜 : Type u) [Field 𝕜]

/-- Infimum of interleaving scales for the two grade-wise families. -/
def interleavingDistance (U V : I → Upset) := infScale (GradeInterleaved 𝕜 U V)
/-- Infimum of the scales of partial matchings of the labeled indicator summands. -/
def bottleneckDistance (U V : I → Upset) := infScale (GradeMatched 𝕜 U V)
/-- Infimum of scales admitting isomorphic direct sums of refined indicators. -/
def refinementDistance (U V : I → Upset) := infScale (GradeCommon 𝕜 U V)

/-- Supremum over the images of all primitive natural projections and all grades. -/
def summandRank (U : I → Upset) : ℕ := sSup (Summand.summandRanks 𝕜 U)

/-- Choose a positive odd cutoff strictly beyond the requested real gap. -/
theorem cutoff_above (K : ℝ) : ∃ c : ℕ, Odd c ∧ K < (c : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt K
  exact ⟨2*m+1, ⟨m, rfl⟩, hm.trans_le (by exact_mod_cast (show m ≤ 2*m+1 by omega))⟩

namespace Gap
variable {𝕜} [Fintype I] [DecidableEq I] {c : ℕ} {U V : I → Upset} (h : Gap 𝕜 c U V)
include h

/-- The two inverse matrices induce a grade-wise interleaving at scale one. -/
theorem grade_unit : GradeInterleaved 𝕜 U V 1 :=
  (grade_iff_matrix 𝕜 U V zero_le_one).mpr h.unit

/-- The unit witness and the obstruction below one determine the distance exactly. -/
theorem interleaving_eq_one : interleavingDistance 𝕜 U V = 1 := by
  rw [interleavingDistance, infScale_of_witness zero_le_one h.grade_unit,
    ← dI_eq_grade, h.interleaving, ENNReal.ofReal_one]

/-- The finite matching at the ceiling permits use of the real bottleneck infimum. -/
theorem bottleneck_eq : bottleneckDistance 𝕜 U V = ENNReal.ofReal (dB U V) := by
  have hm := (gradeMatched_iff 𝕜 U V (Nat.cast_nonneg _)).mpr h.finite
  rw [bottleneckDistance, infScale_of_witness (Nat.cast_nonneg _) hm, gradeMatched_distance]

/-- For these families the refinement and bottleneck distances agree. -/
theorem refinement_eq : refinementDistance 𝕜 U V = bottleneckDistance 𝕜 U V := by
  have hr := (common_iff_grade 𝕜 U V _).mp h.finite_common
  rw [refinementDistance, infScale_of_witness (Nat.cast_nonneg _) hr, ← fR_eq_grade,
    fR_eq_dB, h.bottleneck_eq]

/-- Indecomposable summands have fiber dimension at most one, and one is attained. -/
theorem rank_eq_one [Nonempty I] : summandRank 𝕜 U = 1 :=
  Summand.ranks_sup 𝕜 (U := U) h.sepU

/-- Any nonnegative real K below the cutoff yields the three distance conclusions. -/
theorem distances {K : ℝ} (hK : 0 ≤ K) (hc : K < (c : ℝ)) :
    interleavingDistance 𝕜 U V = 1 ∧
    ENNReal.ofReal K < bottleneckDistance 𝕜 U V ∧
    bottleneckDistance 𝕜 U V = refinementDistance 𝕜 U V ∧
    refinementDistance 𝕜 U V < ∞ := by
  refine ⟨h.interleaving_eq_one, ?_, h.refinement_eq.symm, ?_⟩
  · rw [h.bottleneck_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hK).mpr (hc.trans_le h.bottleneck.1)
  · rw [h.refinement_eq, h.bottleneck_eq]
    exact ENNReal.ofReal_lt_top

end Gap

/-- Finite presentations by nonempty, finitely generated, indecomposable indicators. -/
structure PlanarFamily {n : ℕ} (U : Fin n → Upset) : Prop where
  /-- Each grade carries a finite-dimensional vector space. -/
  pfd : ∀ p, FiniteDimensional 𝕜 (Fiber 𝕜 U p)
  /-- Each upset has one labeled generator per vertex of the two-sided graph. -/
  generated : ∀ i, ∃ g : Fin n ⊕ Fin n → Plane, GeneratedBy (U i) g
  /-- Every listed indicator is indecomposable. -/
  indecomposable : ∀ i, Indecomposable 𝕜 (indicator (U i))
  /-- Among the labeled supports, containment forces equality of labels. -/
  separated : Summand.Separated U
  /-- The supremum of indecomposable summand dimensions is one. -/
  one : summandRank 𝕜 U = 1

/-- Corollary 1. Arbitrarily large finite bottleneck and common-refinement
distances occur at interleaving distance one over every field. -/
theorem persistence_counterexample (K : ℝ) (hK : 1 ≤ K) :
    ∃ (n : ℕ), 0 < n ∧ ∃ U V : Fin n → Upset,
      PlanarFamily 𝕜 U ∧ PlanarFamily 𝕜 V ∧
      interleavingDistance 𝕜 U V = 1 ∧
      ENNReal.ofReal K < bottleneckDistance 𝕜 U V ∧
      bottleneckDistance 𝕜 U V = refinementDistance 𝕜 U V ∧
      refinementDistance 𝕜 U V < ∞ := by
  obtain ⟨c, hc, hkc⟩ := cutoff_above K
  obtain ⟨n, hn, U, V, g⟩ := gap_at_cutoff 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨n, hn, U, V, ?_, ?_, g.distances (zero_le_one.trans hK) hkc⟩
  · exact ⟨fiber_finiteDimensional 𝕜 U, g.generatedU, fun i => indicator_indecomposable 𝕜 (U i),
      g.sepU, g.rank_eq_one⟩
  · exact ⟨fiber_finiteDimensional 𝕜 V, g.generatedV, fun i => indicator_indecomposable 𝕜 (V i),
      g.sepV, Summand.ranks_sup 𝕜 (U := V) g.sepV⟩

/-- A necessary restriction of Conjecture 6.1 to finite sums on the real plane. -/
def UniformRefinementBound : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ (n : ℕ) (U V : Fin n → Upset),
    PlanarFamily 𝕜 U → PlanarFamily 𝕜 V →
    refinementDistance 𝕜 U V ≤
      ENNReal.ofReal a * (summandRank 𝕜 U : ℝ≥0∞) * interleavingDistance 𝕜 U V

/-- Already the rank-one subclass of planar modules violates the proposed bound. -/
theorem bjerkevik_6_1_false : ¬ UniformRefinementBound 𝕜 := by
  rintro ⟨a, _, h⟩
  obtain ⟨n, _, U, V, hu, hv, hi, hk, heq, _⟩ :=
    persistence_counterexample 𝕜 (max 1 a) (le_max_left _ _)
  have hbound := h n U V hu hv
  rw [hu.one, hi, Nat.cast_one, mul_one, mul_one, ← heq] at hbound
  exact hk.not_ge (hbound.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))

/-- Scale formulation, with an actual one-interleaving but no matching or
common refinement at the prescribed finite scale. -/
theorem no_uniform_scale (a : ℝ) (ha : 0 ≤ a) :
    ∃ (n : ℕ), 0 < n ∧ ∃ U V : Fin n → Upset, summandRank 𝕜 U = 1 ∧
      GradeInterleaved 𝕜 U V 1 ∧ ¬ GradeMatched 𝕜 U V a ∧ ¬ GradeCommon 𝕜 U V a := by
  obtain ⟨c, hc, hac⟩ := cutoff_above a
  obtain ⟨n, hn, U, V, h⟩ := gap_at_cutoff 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨n, hn, U, V, h.rank_eq_one, h.grade_unit,
    fun hm => h.obstruction a hac.le ((gradeMatched_iff 𝕜 U V ha).mp hm),
    fun hr => h.no_common ha hac.le ((common_iff_grade 𝕜 U V a).mpr hr)⟩

end
end TDA
