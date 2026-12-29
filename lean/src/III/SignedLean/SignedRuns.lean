import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Run maxima without sorting

A coordinate value is at the end of a run if the next interval of length
`t`, open on the left and closed on the right, contains no value.
The proof moves upward through the finite support one step at a time.
-/

namespace TensorTDA.Signed

noncomputable section

open Finset
open scoped Classical

/-- The value `y` belongs to the finite support and has no successor within `t`. -/
def RunEnd (s : Finset ℝ) (t y : ℝ) : Prop :=
  y ∈ s ∧ ∀ z ∈ s, z ≤ y + t → z ≤ y

/-- The least run end above a specified value, with a quantitative bound. -/
structure RunSpec (s : Finset ℝ) (t x y : ℝ) : Prop where
  lower : x ≤ y
  isEnd : RunEnd s t y
  least : ∀ v, x ≤ v → RunEnd s t v → y ≤ v
  width : y ≤ x + ((s.filter (x < ·)).card : ℝ) * t

variable {s : Finset ℝ} {t x y : ℝ}

/-- Every strictly upward step consumes at least one distinct support value. -/
theorem rank_drop (hy : y ∈ s) (hxy : x < y) :
    (s.filter (y < ·)).card < (s.filter (x < ·)).card := by
  have hsub : s.filter (y < ·) ⊆ s.filter (x < ·) := by
    intro z hz
    obtain ⟨hzs, hyz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzs, hxy.trans hyz⟩
  apply card_lt_card
  exact (ssubset_iff_of_subset hsub).mpr
    ⟨y, mem_filter.mpr ⟨hy, hxy⟩, fun hy' => lt_irrefl _ (mem_filter.mp hy').2⟩

/-- At a nonterminal value, advance to any available strictly larger value
within one step. Every candidate run end above the old value also lies
above the new value, so recursion still finds the least one. -/
theorem exists_runTop (ht : 0 ≤ t) (hx : x ∈ s) : ∃ y, RunSpec s t x y := by
  suffices aux : ∀ n : ℕ, ∀ u ∈ s, (s.filter (u < ·)).card ≤ n → ∃ y, RunSpec s t u y from
    aux _ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu huN
    by_cases h : ∀ z ∈ s, z ≤ u + t → z ≤ u
    · exact ⟨u, le_rfl, ⟨hu, h⟩, fun _ hle _ => hle,
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht)⟩
    push Not at h
    obtain ⟨z, hz, hzu, huz⟩ := h
    have hdrop := rank_drop hz huz
    obtain ⟨y, hy⟩ := ih _ (lt_of_lt_of_le hdrop huN) z hz le_rfl
    refine ⟨y, huz.le.trans hy.lower, hy.isEnd, ?_, ?_⟩
    · intro v huv hv
      exact hy.least v (hv.2 z hz (hzu.trans (add_le_add_left huv t))) hv
    · have hcast : (((s.filter (z < ·)).card + 1 : ℕ) : ℝ) ≤
          ((s.filter (u < ·)).card : ℝ) := Nat.cast_le.mpr hdrop
      rw [Nat.cast_add, Nat.cast_one] at hcast
      linarith only [hy.width, hzu, mul_le_mul_of_nonneg_right hcast ht]

/-- The value off the support is immaterial. -/
def runTop (s : Finset ℝ) (t x : ℝ) : ℝ :=
  if h : 0 ≤ t ∧ x ∈ s then (exists_runTop h.1 h.2).choose else x

theorem runTop_spec (ht : 0 ≤ t) (hx : x ∈ s) : RunSpec s t x (runTop s t x) := by
  unfold runTop
  rw [dif_pos (And.intro ht hx)]
  exact (exists_runTop ht hx).choose_spec

theorem runTop_le_iff (ht : 0 ≤ t) (hx : x ∈ s) (hy : RunEnd s t y) :
    runTop s t x ≤ y ↔ x ≤ y :=
  ⟨(runTop_spec ht hx).lower.trans, fun h => (runTop_spec ht hx).least y h hy⟩

/-- A common run has diameter at most one less than the number of distinct
coordinate values, multiplied by the allowed step. -/
theorem runTop_bound (ht : 0 ≤ t) (hx : x ∈ s) :
    runTop s t x ≤ x + ((s.card : ℝ) - 1) * t := by
  have hlt : (s.filter (x < ·)).card < s.card :=
    card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨x, hx, fun hx' => lt_irrefl _ (mem_filter.mp hx').2⟩)
  have hcast : (((s.filter (x < ·)).card + 1 : ℕ) : ℝ) ≤ (s.card : ℝ) :=
    Nat.cast_le.mpr hlt
  rw [Nat.cast_add, Nat.cast_one] at hcast
  exact (runTop_spec ht hx).width.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hcast) ht) x)

end

#print axioms rank_drop
#print axioms exists_runTop
#print axioms runTop_spec
#print axioms runTop_le_iff
#print axioms runTop_bound

end TensorTDA.Signed

