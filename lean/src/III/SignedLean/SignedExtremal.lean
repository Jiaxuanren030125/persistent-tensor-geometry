import SignedSharp

/-!
# The extremal example on every normalized positive line

Pair the largest shifted right time with the largest left time.
The latter is exactly the larger of the two times involved in
the single relation of the numerical example. Its unshifted death
occurs at most `1 + s` later, with equality on one diagonal.
-/

namespace TensorTDA.Signed.Sharp

noncomputable section

variable {D I : Type*}

theorem match_maxima (A B : I → ℝ) (a b : I) {h : ℝ}
    (ha : ∀ i, A i ≤ A a) (hb : ∀ j, B j ≤ B b)
    (e : Equiv.Perm I) (he : ∀ j, |A (e j) - B j| ≤ h) :
    ∃ f : Equiv.Perm I, f b = a ∧ ∀ j, |A (f j) - B j| ≤ h := by
  classical
  refine ⟨(Equiv.swap b (e.symm a)).trans e, by simp, ?_⟩
  intro j
  have h₁ := abs_le.mp (he b)
  have h₂ := abs_le.mp (he (e.symm a))
  rw [Equiv.apply_symm_apply] at h₂
  rw [Equiv.trans_apply]
  by_cases hbj : j = b
  · subst j
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply, abs_le]
    constructor <;> linarith only [ha (e b), hb (e.symm a), h₁.1, h₂.2]
  by_cases haj : j = e.symm a
  · subst j
    rw [Equiv.swap_apply_right, abs_le]
    constructor <;> linarith only [ha (e b), hb (e.symm a), h₁.1, h₂.2]
  rw [Equiv.swap_apply_of_ne_of_ne hbj haj]
  exact he j

variable [Fintype D] [Nonempty D] {m : ℕ} {s : ℝ}

theorem entry_mono (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) {x y : D → ℝ}
    (hxy : x ≤ y) : entry p v x ≤ entry p v y :=
  (entry_le_iff p v x hv _).mpr (hxy.trans ((entry_le_iff p v y hv _).mp le_rfl))

theorem entry_bound (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) {x y : D → ℝ}
    (hs : 0 ≤ s) (hxy : x ≤ shift y s) :
    entry p v x ≤ entry p v y + s := by
  apply (entry_le_iff p v x hv _).mpr
  intro k
  have hy := (entry_le_iff p v y hv _).mp le_rfl k
  refine (hxy k).trans ?_
  unfold lineAt at hy ⊢
  unfold shift
  linarith only [hy, mul_le_mul_of_nonneg_left (hv k) hs]

variable [DecidableEq D]

omit [Fintype D] [Nonempty D] in
theorem largest_lowered (x : D) (hs1 : s ≤ 1) (i : Fin (m + 1)) :
    lowered x m s i ≤ lowered x m s 0 := by
  intro k
  by_cases hi : i = 0
  · exact hi ▸ le_rfl
  by_cases hk : k = x
  · subst k
    have hh := exceptional_x x m s
    simp only [right, flag, decide_eq_true_eq, if_true] at hh
    rw [regular_x x s hi]
    have h : (i.val : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    linarith only [hh, h]
  · simp only [lowered, if_neg hk, if_neg hi, if_true, height]
    linarith only [Nat.cast_nonneg (α := ℝ) m, hs1]

theorem largest_left (x : D) (m : ℕ) (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) :
    ∃ a : Fin (m + 1),
      entry p v (left x m a) =
        max (entry p v (left x m 0)) (entry p v (left x m (Fin.last m))) ∧
      ∀ i, entry p v (left x m i) ≤ entry p v (left x m a) := by
  let T (i : Fin (m + 1)) := entry p v (left x m i)
  have hu (i : Fin (m + 1)) : T i ≤ max (T 0) (T (Fin.last m)) := by
    by_cases hi : i = 0
    · subst i
      exact le_max_left _ _
    refine le_trans (entry_mono p v hv (x := left x m i) (y := left x m (Fin.last m)) ?_)
      (le_max_right _ _)
    intro k
    by_cases hk : k = x
    · have h : (i.val : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
      simp only [left, if_pos hk, Fin.val_last]
      linarith only [h]
    · simp only [left, if_neg hk, if_neg hi]
      split
      · unfold height
        linarith only [Nat.cast_nonneg (α := ℝ) m]
      · exact le_rfl
  rcases le_total (T 0) (T (Fin.last m)) with h | h
  · exact ⟨Fin.last m, (max_eq_right h).symm, fun i => (hu i).trans_eq (max_eq_right h)⟩
  · exact ⟨0, (max_eq_left h).symm, fun i => (hu i).trans_eq (max_eq_left h)⟩

/-- The right label zero supplies the finite death. All other right
labels pair with the remaining left births within unit cost. -/
theorem one_relation_line (x : D) (m : ℕ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) :
    ∃ e : Equiv.Perm (Fin (m + 1)),
      (∀ j, j ≠ 0 → |entry p v (left x m (e j)) - entry p v (right x m s j)| ≤ 1) ∧
      entry p v (left x m (e 0)) =
        max (entry p v (left x m 0)) (entry p v (left x m (Fin.last m))) ∧
      entry p v (left x m (e 0)) ≤ entry p v (right x m s 0) ∧
      entry p v (right x m s 0) - entry p v (left x m (e 0)) ≤ 1 + s := by
  obtain ⟨σ, hσ⟩ := (unit_test x m hs hs1).lineMatch zero_le_one p v hv
  obtain ⟨a, ha, hmax⟩ := largest_left x m p v hv
  obtain ⟨e, he, hmatch⟩ := match_maxima
    (fun i => entry p v (left x m i)) (fun j => entry p v (lowered x m s j)) a 0 hmax
    (fun i => entry_mono p v hv (largest_lowered x hs1 i)) σ.symm
    (fun j => by simpa only [Equiv.apply_symm_apply] using hσ (σ.symm j))
  refine ⟨e, ?_, by rw [he, ha], entry_mono p v hv (le_exceptional x hs _), ?_⟩
  · intro j hj
    have heq : right x m s j = lowered x m s j := by
      funext k
      simp [right, flag, hj]
    rw [heq]
    exact hmatch j
  · have hb : right x m s 0 ≤ shift (lowered x m s 0) s := by
      intro k
      simp [right, flag, shift]
    linarith only [(abs_le.mp (hmatch 0)).1, entry_bound p v hv hs hb]

/-- On the diagonal through the exceptional birth the potential deletion
has length at least `1 + s`. Combined with the upper bound this is exact. -/
theorem forced_length (x : D) (m : ℕ) (s : ℝ) :
    let p := left x m 0
    1 + s ≤ entry p 1 (right x m s 0) -
      max (entry p 1 (left x m 0)) (entry p 1 (left x m (Fin.last m))) := by
  let p := left x m 0
  have hl : 2 * (m : ℝ) + 1 + s ≤ entry p 1 (right x m s 0) := by
    have hh := (diagonal_entry_le_iff p (right x m s 0) _).mp le_rfl x
    rw [exceptional_x] at hh
    simpa only [shift, p, left, if_true, Fin.val_zero, Nat.cast_zero, mul_zero,
      zero_add] using hh
  have hu (i : Fin (m + 1)) : entry p 1 (left x m i) ≤ 2 * (m : ℝ) := by
    apply (diagonal_entry_le_iff p _ _).mpr
    intro k
    by_cases hk : k = x
    · have h : (i.val : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
      simp only [p, left, shift, if_pos hk, Fin.val_zero, Nat.cast_zero]
      linarith only [h]
    · simp only [p, left, shift, if_neg hk, if_true, height]
      split <;> linarith only [Nat.cast_nonneg (α := ℝ) m]
  exact le_sub_iff_add_le.mpr (by
    linarith only [hl, max_le (hu 0) (hu (Fin.last m))])

end

#print axioms match_maxima
#print axioms entry_mono
#print axioms entry_bound
#print axioms largest_lowered
#print axioms largest_left
#print axioms one_relation_line
#print axioms forced_length

end TensorTDA.Signed.Sharp

