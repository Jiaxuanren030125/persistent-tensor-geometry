import TDA.CI.Count
import TDA.CI.Problem
import Mathlib.Data.Nat.Log

/-!
# No uniform weakening for constrained invertibility

The strict defect is certified at the explicit exponent from §4.
All arithmetic used to choose the witness is in the natural numbers.
-/
namespace TDA
universe u

/-- The tensor exponent prescribed in §4. -/
def witnessHeight (c : ℕ) := (Nat.log 2 (3 * layers c) + 1) * (alphabet c - 1)

private theorem bernoulli_nat (p h : ℕ) :
    (p + h) * p^h ≤ p * (p + 1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      (p + (h+1)) * p^(h+1) ≤ (p + (h+1)) * p^(h+1) + h * p^h :=
        Nat.le_add_right _ _
      _ = (p + h) * p^h * (p + 1) := by rw [pow_succ]; ring
      _ ≤ p * (p + 1)^h * (p + 1) := Nat.mul_le_mul_right _ ih
      _ = p * (p + 1)^(h+1) := by rw [pow_succ, mul_assoc]

/-- One block of p letters at least doubles the ratio of the two word counts. -/
theorem block_doubling {p : ℕ} (hp : 0 < p) : 2 * p ^ p ≤ (p+1) ^ p := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p * (2 * p^p) = (p+p) * p^p := by ring
    _ ≤ _ := bernoulli_nat p p

/-- Positive radius gives at least two cyclic sites. -/
theorem alphabet_lower {c : ℕ} (hc : 0 < c) : 1 < alphabet c :=
  Nat.one_lt_two_pow (by omega)

/-- The explicit witness uses a nonempty word at every positive radius. -/
theorem witnessHeight_pos {c : ℕ} (hc : 0 < c) : 0 < witnessHeight c := by
  have hb := alphabet_lower hc
  exact Nat.mul_pos (Nat.succ_pos _) (by omega)

/-- A quantitative variant at any number s of blocks of length p. -/
theorem amplified_gap {b : ℕ} (hb : 1 < b) (s : ℕ) :
    2^s * (b-1)^(s*(b-1)) ≤ b^(s*(b-1)) := by
  have d := block_doubling (p := b-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at d
  rw [Nat.mul_comm s (b-1), pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left d s

/-- At the chosen word length, all targets together are fewer than the starts. -/
theorem strict_defect (c : ℕ) (hc : 0 < c) :
    3 * layers c * (alphabet c - 1)^witnessHeight c < alphabet c^witnessHeight c := by
  have hb := alphabet_lower hc
  have hig := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 * layers c)
  have hpos : 0 < (alphabet c - 1)^witnessHeight c := Nat.pow_pos (by omega)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hig hpos)
    (amplified_gap hb (Nat.log 2 (3 * layers c) + 1))

/-- Even the boundary block alone has positive size. -/
theorem orderAt_pos (c h : ℕ) : 0 < orderAt c h := by
  unfold orderAt alphabet
  exact Nat.add_pos_left (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.pow_pos (by decide)))) _

/-- The explicit family has a strict Hall deficit at the chosen height. -/
theorem inverse_counterexample (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ (n : ℕ), 0 < n ∧ ∃ (A B : Matrix (Fin n) (Fin n) 𝕜) (S : Set (Fin n)),
      A * B = 1 ∧ B * A = 1 ∧ (neighbors (support A B) c S).ncard < S.ncard := by
  have hc' : 0 < c := by obtain ⟨l, rfl⟩ := hc; omega
  obtain ⟨A, B, S, hAB, hBA, hm, hq⟩ := exact_counts 𝕜 c hc (witnessHeight c)
  refine ⟨_, orderAt_pos _ _, A, B, S, hAB, hBA, ?_⟩
  rw [hm, hq]
  exact strict_defect c hc'

/-- Theorem 1 as a statement about stars, prescribed zeros and permutation solutions. -/
theorem counterexample (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ (n : ℕ), 0 < n ∧ ∃ P : CI n, CI.Feasible 𝕜 P ∧ ¬ CI.Simple 𝕜 (P.weaken c) := by
  obtain ⟨n, hn, A, B, S, hAB, _, hlt⟩ := inverse_counterexample 𝕜 c hc
  refine ⟨n, hn, CI.ofMatrices A B, ⟨A, B, hAB, fun _ _ h => h, fun _ _ h => h⟩, ?_⟩
  rw [CI.simple_iff, CI.ofMatrices_graph]
  rintro ⟨e, he⟩
  exact hlt.not_ge (hall_necessary S e he)

/-- Bjerkevik's Conjecture 6.10 fails for every fixed field. -/
theorem no_uniform_weakening (𝕜 : Type u) [Field 𝕜] : ¬ UniformWeakening 𝕜 := by
  rintro ⟨c, _, hc, hall⟩
  obtain ⟨n, hn, P, hp, hno⟩ := counterexample 𝕜 c hc
  exact hno (hall n hn P hp)

end TDA
