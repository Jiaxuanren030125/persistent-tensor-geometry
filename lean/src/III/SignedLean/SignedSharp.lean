import SignedEndpoints
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Sharpness examples for the finite-list estimates

With `m + 1` occurrences, one coordinate contains the even and odd
integers after shifting. All other coordinates copy a common height.
At a low threshold use the identity on the regular entries, and at a
high threshold rotate the indices. A single ambient bijection must move
the exceptional left point by at least `2m + 1 + s`.
-/

namespace TensorTDA.Signed.Sharp

noncomputable section

open Finset
open scoped Classical

variable {D : Type*} [DecidableEq D]

def height (m : ℕ) : ℝ := 2 * (m : ℝ) + 3

def left (x : D) (m : ℕ) (i : Fin (m + 1)) (k : D) : ℝ :=
  if k = x then 2 * (i.val : ℝ) else if i = 0 then height m else 0

/-- The right list after lowering the exceptional occurrence. -/
def lowered (x : D) (m : ℕ) (s : ℝ) (i : Fin (m + 1)) (k : D) : ℝ :=
  if k = x then 2 * (((finRotate (m + 1)).symm i).val : ℝ) + 1
  else if i = 0 then height m - s else 0

def flag {m : ℕ} (i : Fin (m + 1)) : Bool := decide (i = 0)

def right (x : D) (m : ℕ) (s : ℝ) (i : Fin (m + 1)) (k : D) : ℝ :=
  lowered x m s i k + if flag i then s else 0

variable {m : ℕ} {x : D} {s : ℝ}

theorem shifted_right (x : D) (m : ℕ) (s : ℝ) :
    oddShift (right x m s) flag s = lowered x m s := by
  funext i k
  simp only [oddShift, right, add_sub_cancel_right]

theorem regular_x (x : D) (s : ℝ) {i : Fin (m + 1)} (hi : i ≠ 0) :
    lowered x m s i x = 2 * (i.val : ℝ) - 1 := by
  have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun h => hi (Fin.ext h)
  simp only [lowered, if_true, coe_finRotate_symm_of_ne_zero hi, Nat.cast_sub hpos, Nat.cast_one]
  ring

theorem exceptional_x (x : D) (m : ℕ) (s : ℝ) :
    right x m s 0 x = 2 * (m : ℝ) + 1 + s := by
  have he : (finRotate (m + 1)).symm 0 = Fin.last m :=
    (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  simp [right, lowered, he, flag]

theorem exceptional_y (m : ℕ) (s : ℝ) {y : D} (hy : y ≠ x) :
    right x m s 0 y = height m := by
  simp [right, lowered, hy, flag]

theorem regular_near (x : D) (s : ℝ) {i : Fin (m + 1)} (hi : i ≠ 0) (k : D) :
    |left x m i k - lowered x m s i k| ≤ 1 := by
  by_cases hk : k = x
  · subst k
    rw [regular_x _ _ hi]
    simp [left]
  · simp [left, lowered, hk, hi]

theorem unit_test (x : D) (m : ℕ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    CountShift (left x m) (lowered x m s) 1 := by
  have hheight : 0 ≤ height m - s := by
    unfold height
    linarith only [Nat.cast_nonneg (α := ℝ) m, hs1]
  constructor
  · intro p
    by_cases hhigh : ∀ k, k ≠ x → height m ≤ p k
    · refine lowerCount_transport _ _ (finRotate (m + 1)) (finRotate (m + 1)).injective ?_
      intro i hi k
      by_cases hk : k = x
      · subst k
        simpa only [shift, lowered, if_true, Equiv.symm_apply_apply, left] using
          add_le_add_left (hi x) (1 : ℝ)
      · simp only [shift, lowered, if_neg hk]
        split <;> linarith only [hs, hheight, hhigh k hk]
    · refine lowerCount_transport _ _ id Function.injective_id ?_
      intro i hi k
      have hi0 : i ≠ 0 := by
        intro he
        subst i
        exact hhigh fun j hj => by simpa [left, hj] using hi j
      change lowered x m s i k ≤ p k + 1
      linarith only [hi k, (abs_le.mp (regular_near x s hi0 k)).1]
  · intro p
    by_cases hhigh : ∀ k, k ≠ x → height m - s ≤ p k
    · refine lowerCount_transport _ _ (finRotate (m + 1)).symm (finRotate (m + 1)).symm.injective ?_
      intro i hi k
      by_cases hk : k = x
      · subst k
        have hix := hi x
        simp only [lowered, if_true] at hix
        simp only [left, if_true, shift]
        linarith only [hix]
      · simp only [left, if_neg hk, shift]
        split <;> linarith only [hheight, hs1, hhigh k hk]
    · refine lowerCount_transport _ _ id Function.injective_id ?_
      intro i hi k
      have hi0 : i ≠ 0 := by
        intro he
        subst i
        exact hhigh fun j hj => by simpa [lowered, hj] using hi j
      change left x m i k ≤ p k + 1
      linarith only [hi k, (abs_le.mp (regular_near x s hi0 k)).2]

/-- The first coordinate of every shifted right point is at least one. -/
theorem tolerance_lower {h : ℝ} (hc : CountShift (left x m) (lowered x m s) h) : 1 ≤ h := by
  have ha : 0 < lowerCount (left x m) (left x m 0) :=
    card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  obtain ⟨j, hj⟩ := card_pos.mp (ha.trans_le (hc.1 _))
  have hle := (mem_filter.mp hj).2 x
  simp only [lowered, if_true, shift, left, Fin.val_zero, Nat.cast_zero] at hle
  linarith only [hle, Nat.cast_nonneg (α := ℝ) ((finRotate (m + 1)).symm j).val]

/-- Once the exceptional right point is restored, it dominates every
left point. In particular its projected time is never too early. -/
theorem le_exceptional (x : D) (hs : 0 ≤ s) (i : Fin (m + 1)) :
    left x m i ≤ right x m s 0 := by
  intro k
  by_cases hk : k = x
  · subst k
    rw [exceptional_x]
    have h : (i.val : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    simp only [left, if_true]
    linarith only [h, hs]
  · rw [exceptional_y m s hk]
    simp only [left, if_neg hk]
    split
    · exact le_rfl
    · unfold height
      linarith only [Nat.cast_nonneg (α := ℝ) m]

variable [Fintype D]

theorem forced_cost {y : D} (hy : y ≠ x) (hs1 : s ≤ 1) (j : Fin (m + 1)) :
    2 * (m : ℝ) + 1 + s ≤ dist (left x m 0) (right x m s j) := by
  have hd := (dist_pi_le_iff (dist_nonneg (x := left x m 0) (y := right x m s j))).mp le_rfl
  by_cases hj : j = 0
  · subst j
    have h := hd x
    rw [Real.dist_eq, exceptional_x, abs_le] at h
    simp only [left, if_true, Fin.val_zero, Nat.cast_zero] at h
    linarith only [h.1]
  · have h := hd y
    rw [Real.dist_eq, abs_le] at h
    simp only [left, if_neg hy, if_true, right, lowered, if_neg hj, flag,
      decide_eq_true_eq, height] at h
    linarith only [h.2, hs1]

variable [Nonempty D]

/-- The same examples also satisfy the projected endpoint hypotheses. -/
theorem diagonal_witness (x : D) (m : ℕ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    DiagonalPairs (left x m) (right x m s) (fun _ => false) flag 1 s := by
  intro p
  have hu := unit_test x m hs hs1
  rw [← shifted_right] at hu
  obtain ⟨σ, hσ⟩ := hu.lineMatch zero_le_one p 1 (fun _ => le_rfl)
  refine ⟨σ, fun i => ?_⟩
  have hi := hσ i
  rw [entry_oddShift] at hi
  by_cases he : σ i = 0
  · rw [he] at hi ⊢
    simp only [flag, decide_eq_true_eq, if_true] at hi
    apply EndpointPair.left
    · rw [diagonal_entry_le_iff]
      exact (le_exceptional x hs i).trans ((diagonal_entry_le_iff p _ _).mp le_rfl)
    · linarith only [(abs_le.mp hi).1]
  · have hf : flag (σ i) = false := by simp [flag, he]
    rw [hf]
    apply EndpointPair.matched
    simpa only [hf, Bool.false_eq_true, if_false, sub_zero] using hi

/-- Both the unit tolerance and the stated ambient bound are attained
for every positive list length and every `s` between zero and one. -/
theorem sharp_lists (x y : D) (hy : y ≠ x) {K : ℕ} (hK : 0 < K)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ (A B : Fin K → D → ℝ) (b : Fin K → Bool),
      DiagonalPairs A B (fun _ => false) b 1 s ∧
      CountShift A (oddShift B b s) 1 ∧
      (∀ h : ℝ, CountShift A (oddShift B b s) h → 1 ≤ h) ∧
      (∃ σ : Equiv.Perm (Fin K), ∀ i, dist (A i) (B (σ i)) ≤ 2 * (K : ℝ) - 1 + s) ∧
      (∀ σ : Equiv.Perm (Fin K), ∃ i, 2 * (K : ℝ) - 1 + s ≤ dist (A i) (B (σ i))) := by
  cases K with
  | zero => exact False.elim (Nat.not_lt_zero _ hK)
  | succ m =>
    have hp := diagonal_witness x m hs hs1
    refine ⟨left x m, right x m s, flag, hp, ?_, ?_, ?_, ?_⟩
    · rw [shifted_right]
      exact unit_test x m hs hs1
    · rw [shifted_right]
      exact fun _ hc => tolerance_lower hc
    · simpa only [Fintype.card_fin, mul_one] using hp.matching hs hs1
    · intro σ
      refine ⟨0, ?_⟩
      rw [Nat.cast_succ]
      linarith only [forced_cost hy hs1 (σ 0)]

/-- At zero displacement the witness gives sharpness for the free list
comparison using the full family of normalized positive lines. -/
theorem sharp_free (x y : D) (hy : y ≠ x) {K : ℕ} (hK : 0 < K) :
    ∃ A B : Fin K → D → ℝ,
      (∀ p v, Normalized v → LineMatch A B p v 1) ∧
      (∀ h : ℝ, (∀ p, LineMatch A B p 1 h) → 1 ≤ h) ∧
      (∃ σ : Equiv.Perm (Fin K), ∀ i, dist (A i) (B (σ i)) ≤ 2 * (K : ℝ) - 1) ∧
      (∀ σ : Equiv.Perm (Fin K), ∃ i, 2 * (K : ℝ) - 1 ≤ dist (A i) (B (σ i))) := by
  obtain ⟨A, B, b, _, hc, hmin, hu, hl⟩ := sharp_lists x y hy hK le_rfl zero_le_one
  have he : oddShift B b 0 = B := by funext i k; simp [oddShift]
  rw [he] at hc hmin
  exact ⟨A, B, (countShift_iff_lines zero_le_one).mp hc,
    fun h hp => hmin h (countShift_of_diagonal hp),
    by simpa only [add_zero] using hu, by simpa only [add_zero] using hl⟩

end

#print axioms shifted_right
#print axioms regular_x
#print axioms exceptional_x
#print axioms exceptional_y
#print axioms regular_near
#print axioms unit_test
#print axioms tolerance_lower
#print axioms le_exceptional
#print axioms forced_cost
#print axioms diagonal_witness
#print axioms sharp_lists
#print axioms sharp_free

end TensorTDA.Signed.Sharp

