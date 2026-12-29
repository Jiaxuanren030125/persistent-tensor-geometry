import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Basic

/-!
A coefficient-wise proof of the Toeplitz test in GENUS-3 §4.
P n i denotes [T^(i-3) Z^n] P, and Q n i denotes [T^(i-1) Z^n] Q.
Only positions i = 0,...,4 occur.  The order-zero terms are prescribed as 1.
The argument does not assume characteristic zero or division.
-/

namespace TensorTDA.IntegerReview

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

def spike (i j : ℕ) : R := if j = i then 1 else 0

/-- Coefficient at T^(k-4) of a product of two arrays with five entries. -/
def pairCoeff (p q : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range 5, if i ≤ k ∧ k - i ≤ 4 then p i * q (k - i) else 0

/-- Coefficient at T^(k-4) Z^n of the product. -/
def coeff (p q : ℕ → ℕ → R) (n k : ℕ) : R :=
  ∑ j ∈ Finset.range (n+1),
    pairCoeff (if j = 0 then spike 3 else p j)
      (if n-j = 0 then spike 1 else q (n-j)) k

private theorem extreme {a b c d : R}
    (h₁ : a+b=0) (h₂ : c+a*b=0) (h₃ : d+a*c=0) (h₄ : a*d=0) : a=0 := by
  by_contra hn
  have hd := (mul_eq_zero.mp h₄).resolve_left hn
  rw [hd, zero_add] at h₃
  have hc := (mul_eq_zero.mp h₃).resolve_left hn
  rw [hc, zero_add] at h₂
  have hb := (mul_eq_zero.mp h₂).resolve_left hn
  rw [hb, add_zero] at h₁
  exact hn h₁

set_option maxHeartbeats 1000000 in
/-- The Z-linear coefficients of two reciprocal short Laurent series are
constant in T. Input is the product test through Z-degree 4. -/
theorem short_first (p q : ℕ → ℕ → R)
    (h : ∀ n k : ℕ, 1 ≤ n → n ≤ 4 → coeff p q n k = 0) :
    (∀ i ≤ 4, i ≠ 3 → p 1 i = 0) ∧ (∀ i ≤ 4, i ≠ 1 → q 1 i = 0) := by
  have p10 : p 1 0 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ] using h 1 1 (by decide) (by decide)
  have p11 : p 1 1 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ] using h 1 2 (by decide) (by decide)
  have q13 : q 1 3 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ] using h 1 6 (by decide) (by decide)
  have q14 : q 1 4 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ] using h 1 7 (by decide) (by decide)
  have q24 : q 2 4 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, q13, q14] using
      h 2 7 (by decide) (by decide)
  have p20 : p 2 0 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, p10, p11] using
      h 2 1 (by decide) (by decide)
  have hi1 : p 1 4 + q 1 2 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, add_comm] using
      h 1 5 (by decide) (by decide)
  have hi2 : q 2 3 + p 1 4 * q 1 2 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, q13, q14, add_comm] using
      h 2 6 (by decide) (by decide)
  have hi3 : q 3 4 + p 1 4 * q 2 3 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, q13, q14, q24, add_comm] using
      h 3 7 (by decide) (by decide)
  have hi4 : p 1 4 * q 3 4 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, q14, q24] using
      h 4 8 (by decide) (by decide)
  have lo1 : q 1 0 + p 1 2 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, add_comm] using
      h 1 3 (by decide) (by decide)
  have lo2 : p 2 1 + q 1 0 * p 1 2 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, p10, p11, add_comm, mul_comm]
      using h 2 2 (by decide) (by decide)
  have lo3 : p 3 0 + q 1 0 * p 2 1 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, p10, p11, p20, add_comm, mul_comm]
      using h 3 1 (by decide) (by decide)
  have lo4 : q 1 0 * p 3 0 = 0 := by
    simpa [coeff, pairCoeff, spike, Finset.sum_range_succ, p10, p20, mul_comm]
      using h 4 0 (by decide) (by decide)
  have p14 := extreme hi1 hi2 hi3 hi4
  have q10 := extreme lo1 lo2 lo3 lo4
  rw [p14, zero_add] at hi1
  rw [q10, zero_add] at lo1
  constructor
  · intro i hi hne
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl <;> assumption
  · intro i hi hne
    have hi' : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl <;> assumption

#print axioms short_first
end TensorTDA.IntegerReview
