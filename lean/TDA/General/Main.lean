import TDA.General.Matching
import TDA.General.Refinement
import TDA.Persistence.Original

/-!
# The persistence statements for unrestricted planar diagrams

The conjectured inequalities quantify over diagrams, not over a fixed
presentation. The examples are finite direct sums of upset indicators.
The definitions of matching and refinement allow arbitrary barcodes on both sides.
-/
namespace TDA.General
open Erosion Erosion.Diagram
open scoped ENNReal

noncomputable section
universe u
variable {𝕜 : Type u} [Field 𝕜] {M N : Diagram.{u,u} 𝕜}

/-- The distance is infinite when no finite interleaving scale exists. -/
def interleavingDist (M N : Diagram.{u,u} 𝕜) : ℝ≥0∞ :=
  infScale fun t => ∃ ht : 0 ≤ t, Interleaving M N ht

/-- Infimum of partial matching scales over all choices of the two barcodes. -/
def bottleneckDist (M N : Diagram.{u,u} 𝕜) : ℝ≥0∞ :=
  infScale fun t => ∃ ht : 0 ≤ t, Matching M N ht

/-- Infimum of scales admitting one diagram as a refinement of both modules. -/
def refinementDist (M N : Diagram.{u,u} 𝕜) : ℝ≥0∞ :=
  infScale fun t => ∃ ht : 0 ≤ t, HasCommon M N ht

/-- A witness for upset decomposability, with a finite number of summands. -/
def FiniteUpsetSum (M : Diagram.{u,u} 𝕜) : Prop :=
  ∃ (n : ℕ) (U : Fin n → Upset), Iso M (sum (fun i => family 𝕜 (indicator (U i))))

section Comparison
variable (𝕜 : Type u) [Field 𝕜] {I : Type} [Fintype I] {U V : I → Upset}

omit [Fintype I] in
/-- For indicator sums, grade-wise maps compute the full interleaving distance. -/
theorem interleavingDist_family (U V : I → Upset) :
    interleavingDist (family 𝕜 U) (family 𝕜 V) = interleavingDistance 𝕜 U V := by
  refine infScale_congr fun t ht => ?_
  exact ⟨fun ⟨_, h⟩ => (interleaving_family_iff 𝕜 U V ht).mp h,
    fun h => ⟨ht, (interleaving_family_iff 𝕜 U V ht).mpr h⟩⟩

/-- For separated families the labeled matching criterion covers all decompositions. -/
theorem bottleneckDist_family (hu : Summand.Separated U) (hv : Summand.Separated V) :
    bottleneckDist (family 𝕜 U) (family 𝕜 V) = bottleneckDistance 𝕜 U V := by
  refine infScale_congr fun t ht => ?_
  exact ⟨fun ⟨_, h⟩ => (matching_iff 𝕜 hu hv ht).mp h,
    fun h => ⟨ht, (matching_iff 𝕜 hu hv ht).mpr h⟩⟩

/-- The indicator criterion computes refinement distance for separated families. -/
theorem refinementDist_family (hu : Summand.Separated U) (hv : Summand.Separated V) :
    refinementDist (family 𝕜 U) (family 𝕜 V) = refinementDistance 𝕜 U V := by
  refine infScale_congr fun t ht => ?_
  exact ⟨fun ⟨_, h⟩ => (common_iff_family 𝕜 hu hv ht).mp h,
    fun h => ⟨ht, (common_iff_family 𝕜 hu hv ht).mpr h⟩⟩

end Comparison

/-- Corollary 1, with all infima taken in the extended nonnegative reals.
Both modules are pointwise finite-dimensional and have maximal summand rank one. -/
theorem corollary_1 (𝕜 : Type u) [Field 𝕜] (K : ℝ) (hK : 1 ≤ K) :
    ∃ M N : Diagram.{u,u} 𝕜,
      PFD M ∧ PFD N ∧ FiniteUpsetSum M ∧ FiniteUpsetSum N ∧
      IsGreatest (ranks M) 1 ∧ IsGreatest (ranks N) 1 ∧
      Interleaving M N (zero_le_one : (0 : ℝ) ≤ 1) ∧
      interleavingDist M N = 1 ∧ ENNReal.ofReal K < bottleneckDist M N ∧
      bottleneckDist M N = refinementDist M N ∧ refinementDist M N < ∞ := by
  obtain ⟨c, hc, hkc⟩ := cutoff_above K
  obtain ⟨n, hn, U, V, h⟩ := gap_at_cutoff 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨family 𝕜 U, family 𝕜 V, fiber_finiteDimensional 𝕜 U,
    fiber_finiteDimensional 𝕜 V, ⟨n, U, (sum_family_iso 𝕜 U).symm⟩,
    ⟨n, V, (sum_family_iso 𝕜 V).symm⟩, family_ranks 𝕜 (U := U) h.sepU,
    family_ranks 𝕜 (U := V) h.sepV,
    (interleaving_family_iff 𝕜 U V zero_le_one).mpr h.grade_unit, ?_⟩
  rw [interleavingDist_family, bottleneckDist_family 𝕜 h.sepU h.sepV,
    refinementDist_family 𝕜 h.sepU h.sepV]
  exact h.distances (zero_le_one.trans hK) hkc

/-- A counterexample at an actual scale, with no infimum argument. -/
theorem no_scale (𝕜 : Type u) [Field 𝕜] (a : ℝ) (ha : 0 ≤ a) :
    ∃ M N : Diagram.{u,u} 𝕜, PFD M ∧ PFD N ∧ FiniteUpsetSum M ∧ FiniteUpsetSum N ∧
      IsGreatest (ranks M) 1 ∧ Interleaving M N (zero_le_one : (0 : ℝ) ≤ 1) ∧
      ¬ Matching M N ha ∧ ¬ HasCommon M N ha := by
  obtain ⟨c, hc, hac⟩ := cutoff_above a
  obtain ⟨n, hn, U, V, h⟩ := gap_at_cutoff 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨family 𝕜 U, family 𝕜 V, fiber_finiteDimensional 𝕜 U,
    fiber_finiteDimensional 𝕜 V, ⟨n, U, (sum_family_iso 𝕜 U).symm⟩,
    ⟨n, V, (sum_family_iso 𝕜 V).symm⟩, family_ranks 𝕜 (U := U) h.sepU,
    (interleaving_family_iff 𝕜 U V zero_le_one).mpr h.grade_unit, ?_, ?_⟩
  · rw [matching_iff 𝕜 h.sepU h.sepV, gradeMatched_iff 𝕜 U V ha]
    exact h.obstruction a hac.le
  · rw [common_iff_family 𝕜 h.sepU h.sepV, ← common_iff_grade]
    exact h.no_common ha hac.le

/-- Conjecture 6.1, scale formulation on the real plane. The factor r
is the finite supremum of pointwise dimensions of indecomposable summands. -/
def Conjecture61 (𝕜 : Type u) [Field 𝕜] : Prop :=
  ∃ (a : ℝ) (ha : 0 ≤ a), ∀ M N : Diagram.{u,u} 𝕜, PFD M → PFD N →
    BddAbove (ranks M) → ∀ (ε : ℝ) (hε : 0 ≤ ε), Interleaving M N hε →
      HasCommon M N (mul_nonneg (mul_nonneg ha (Nat.cast_nonneg (sSup (ranks M)))) hε)

/-- No universal constant can give a common refinement even for ε = r = 1. -/
theorem conjecture_6_1_false (𝕜 : Type u) [Field 𝕜] : ¬ Conjecture61 𝕜 := by
  rintro ⟨a, ha, h⟩
  obtain ⟨M, N, hm, hn, _, _, hr, hi, _, hno⟩ := no_scale 𝕜 a ha
  have hq := h M N hm hn ⟨1, hr.2⟩ 1 zero_le_one hi
  apply hno
  simpa only [hr.csSup_eq, Nat.cast_one, mul_one] using hq

/-- The distance formulation with the same order of quantifiers. -/
theorem no_distance_bound (𝕜 : Type u) [Field 𝕜] :
    ¬ ∃ a : ℝ, 0 ≤ a ∧ ∀ M N : Diagram.{u,u} 𝕜, PFD M → PFD N →
      BddAbove (ranks M) →
        refinementDist M N ≤ ENNReal.ofReal a * (↑(sSup (ranks M)) : ℝ≥0∞) * interleavingDist M N := by
  rintro ⟨a, _, h⟩
  obtain ⟨M, N, hm, hn, _, _, hr, _, _, hi, hK, hB, _⟩ :=
    corollary_1 𝕜 (max 1 a) (le_max_left _ _)
  have hq := h M N hm hn ⟨1, hr.2⟩
  rw [hr.csSup_eq, hi, Nat.cast_one, mul_one, mul_one, ← hB] at hq
  exact hK.not_ge (hq.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))

end
end TDA.General
