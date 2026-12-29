import TDA.CI.Seed

/-! # Dyadic jumps and the obstruction to short closed walks

The proof counts the low binary digits of one nonnegative integer lift of
the displacement. It allows repeated vertices and overlapping paths.
-/

namespace TDA

namespace Binary

/-- Number of ones in the low `k` binary digits. -/
def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + weight k (n / 2)

/-- Zero has no set bits at any truncation length. -/
@[simp] theorem weight_zero (k : ℕ) : weight k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [weight, ih]

/-- A dyadic jump can create at most one new one, even if the sum wraps. -/
theorem weight_add_pow (k n r : ℕ) : weight k (n + 2 ^ r) ≤ weight k n + 1 := by
  induction k generalizing n r with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, weight]
    cases r with
    | zero =>
      rw [pow_zero]
      by_cases h : n % 2 = 0
      · rw [show (n + 1) / 2 = n / 2 by omega]
        omega
      · rw [show (n + 1) / 2 = n / 2 + 1 by omega]
        have hcarry := ih (n / 2) 0
        rw [pow_zero] at hcarry
        omega
    | succ r =>
      rw [pow_succ, show (n + 2 ^ r * 2) / 2 = n / 2 + 2 ^ r by omega]
      have hhigh := ih (n / 2) r
      omega

/-- A representative of minus one modulo 2^k has all k low bits set. -/
theorem weight_of_dvd_succ {k n : ℕ} (h : 2 ^ k ∣ n + 1) : weight k n = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨q, hq⟩ := h
    rw [pow_succ, Nat.mul_right_comm] at hq
    have hhalf : 2 ^ k ∣ n / 2 + 1 := ⟨q, by omega⟩
    rw [weight, ih hhalf]
    omega

private theorem last_step {α : Type*} {R : α → α → Prop} {n : ℕ} {x z : α}
    (p : Steps R (n + 1) x z) :
    ∃ y, Steps R n x y ∧ R y z := by
  induction n generalizing x with
  | zero =>
    cases p with
    | cons e tail =>
      cases tail
      exact ⟨_, .nil _, e⟩
  | succ n ih =>
    cases p with
    | cons e tail =>
      obtain ⟨y, q, ey⟩ := ih tail
      exact ⟨y, .cons e q, ey⟩

variable {k h : ℕ} {T : Type}
  (R : Word k h ⊕ (Word k h ⊕ T) → Word k h ⊕ (Word k h ⊕ T) → Prop)
  (hll : ∀ x y, ¬R (.inl x) (.inl y))
  (hrr : ∀ a b, ¬R (.inr a) (.inr b))
  (hj : ∀ x y a, R (.inl x) (.inr a) → R (.inr a) (.inl y) → ∀ d, Jump (x d) (y d))

include hll hrr hj in
/-- Each pair of arcs can contribute at most one more low bit to a coordinate. -/
theorem left_walk_weight {n : ℕ} {x y : Word k h} (d : Fin h)
    (p : Steps R n (.inl x) (.inl y)) :
    ∃ s : ℕ, y d = x d + (s : Site k) ∧ 2 * weight k s ≤ n := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero =>
    cases p
    exact ⟨0, by simp, by simp⟩
  | one =>
    cases p with
    | cons e tail =>
      cases tail
      exact (hll _ _ e).elim
  | more n ih _ =>
    cases p with
    | @cons _ a _ _ e tail =>
      cases a with
      | inl a => exact (hll _ _ e).elim
      | inr a =>
        cases tail with
        | @cons _ b _ _ f tail' =>
          cases b with
          | inr b => exact (hrr _ _ f).elim
          | inl b =>
            obtain ⟨s, hs, hw⟩ := ih tail'
            rcases hj x b a e f d with hd | ⟨r, hd⟩
            · exact ⟨s, by rw [hs, hd], by omega⟩
            · refine ⟨s + 2 ^ r, ?_, ?_⟩
              · rw [hs, hd, add_assoc, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
                  add_comm (2 ^ r : Site k)]
              · have := weight_add_pow k s r
                omega

include hll hrr hj in
/-- Paper, Lemma 1. Rotate a nonempty closed walk to start at its visited
`W` label. The last and first arcs force a unit advance. All remaining arcs
must realize minus one in the same coordinate. -/
theorem closed_walk_lower_bound
    (hw : ∀ x y w, R (.inl x) (.inr (.inl w)) → R (.inr (.inl w)) (.inl y) →
      ∃ d, y d = x d + 1)
    {w : Word k h} {n : ℕ} (hn : 0 < n)
    (p : Steps R n (.inr (.inl w)) (.inr (.inl w))) : 2 * (k + 1) ≤ n := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    cases p with
    | @cons _ y _ _ e tail =>
      cases y with
      | inr y => exact (hrr _ _ e).elim
      | inl y =>
        cases n with
        | zero => cases tail
        | succ n =>
          obtain ⟨x, q, f⟩ := last_step tail
          cases x with
          | inr x => exact (hrr _ _ f).elim
          | inl x =>
            obtain ⟨d, hd⟩ := hw x y w f e
            obtain ⟨s, hs, hweight⟩ := left_walk_weight R hll hrr hj d q
            have hz : ((s + 1 : ℕ) : Site k) = 0 := by
              apply add_left_cancel (a := x d)
              rw [Nat.cast_add, Nat.cast_one, add_comm (s : Site k), ← add_assoc, ← hd,
                ← hs, add_zero]
            have hfull := weight_of_dvd_succ ((ZMod.natCast_eq_zero_iff _ _).mp hz)
            omega

end Binary

/-- A `W` label is never mutually reachable from a single word within budget `k`. -/
theorem no_short_W {k h : ℕ} (_hk : 0 < k) {T : Type}
    (R : Word k h ⊕ (Word k h ⊕ T) → Word k h ⊕ (Word k h ⊕ T) → Prop)
    (hll : ∀ x y, ¬R (.inl x) (.inl y)) (hrr : ∀ a b, ¬R (.inr a) (.inr b))
    (hj : ∀ x y a, R (.inl x) (.inr a) → R (.inr a) (.inl y) → ∀ d, Jump (x d) (y d))
    (hw : ∀ x y w, R (.inl x) (.inr (.inl w)) → R (.inr (.inl w)) (.inl y) →
      ∃ d, y d = x d + 1)
    (x w : Word k h) :
    ¬ (Reach R k (.inl x) (.inr (.inl w)) ∧ Reach R k (.inr (.inl w)) (.inl x)) := by
  rintro ⟨⟨m, hm, p⟩, ⟨n, hn, q⟩⟩
  have hm' : 0 < m := by
    cases m with
    | zero => cases p
    | succ m => exact Nat.succ_pos _
  have hbound := Binary.closed_walk_lower_bound R hll hrr hj hw
    (show 0 < n + m by omega) (q.append p)
  omega

/-- Apply the closed-walk obstruction to a rectangular factorization. -/
theorem Rect.no_short_W {𝕜 : Type*} [Field 𝕜] {k h : ℕ} {T : Type} [Fintype T]
    (S : Rect 𝕜 k h T) (hk : 0 < k) (x w : Word k h) :
    ¬ Mutual (support S.F S.G) k x (.inl w) :=
  TDA.no_short_W hk (support S.F S.G) (fun _ _ e => e) (fun _ _ e => e)
    S.jump S.advance x w

end TDA
