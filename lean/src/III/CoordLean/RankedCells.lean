import EventRanks
import SharpThreshold

/-!
# The rank-separated masks and the three adjacency checks

The scale r may be any integer at least 2N.  The old radius R is used
only in decoding the original upper tests from the table of lower limits.
The point rank and test rank are never equal.
-/

namespace PTG.Coord.Ranked

open PTG.Clause

variable {n m : ℕ} (cut : ℕ) (F : Inc n m) [∀ c u, Decidable (F c u)]
  {r t : ℤ}

/-- The threshold band is completely determined by one ordered comparison per axis. -/
theorem scalar_tests (hr : 2 * (N n m : ℤ) ≤ r) (ht : r - 1 ≤ t) (ht' : t ≤ r)
    (y : Out n m) (x : Inner n m) (k : Fin 4) :
    (b cut F r y k ≤ a cut F r x k + t ↔ L y k ≤ p F x k) ∧
    (a cut F r x k ≤ b cut F r y k + t ↔ p F x k ≤ L y k + 2 * R n m) := by
  have hx := rank_range cut F k (.inl x)
  have hy := rank_range cut F k (.inr y)
  have hw := priority_range cut x
  have hp := p_range F x k
  unfold a b
  by_cases hu : L y k < 0
  · rw [if_pos hu]
    by_cases h : p F x k ≤ L y k + 2 * R n m
    · have := rank_lt cut F k (x := .inl x) (y := .inr y) (by
        simp only [weight, if_pos hu]
        omega)
      omega
    · have := rank_lt cut F k (x := .inr y) (y := .inl x) (by
        simp only [weight, if_pos hu]
        omega)
      omega
  · rw [if_neg hu]
    by_cases h : L y k ≤ p F x k
    · have := rank_lt cut F k (x := .inr y) (y := .inl x) (by
        simp only [weight, if_neg hu]
        omega)
      omega
    · have := rank_lt cut F k (x := .inl x) (y := .inr y) (by
        simp only [weight, if_neg hu]
        omega)
      omega

theorem ranked_masks (hf : Contiguous F) (hr : 2 * (N n m : ℤ) ≤ r)
    (ht : r - 1 ≤ t) (ht' : t ≤ r) : HasMasks F (a cut F r) (b cut F r) t := by
  intro y x
  have h := raw_cells F y x
  have he : labelTest F = F := funext fun c => funext fun u => propext (label_exact F hf c u)
  rw [he] at h
  exact ⟨(forall_congr' (fun k => (scalar_tests cut F hr ht ht' y x k).1)).trans h.1,
    (forall_congr' (fun k => (scalar_tests cut F hr ht ht' y x k).2)).trans h.2⟩

theorem no_ties_masks (hf : Contiguous F) (hr : 2 * (N n m : ℤ) ≤ r) {s : ℝ}
    (h₁ : (r : ℝ) - 1 ≤ s) (h₂ : s < (r : ℝ) + 1) (y : Out n m) (x : Inner n m) :
    (Reach s (a cut F r x) (b cut F r y) ↔ lower y x) ∧
    (Reach s (b cut F r y) (a cut F r x) ↔ upper F y x) := by
  have h₀ : ((r-1 : ℤ) : ℝ) ≤ s := by simpa using h₁
  have hl := ranked_masks cut F hf hr le_rfl (by omega) y x
  have hu := ranked_masks cut F hf hr (by omega) le_rfl y x
  exact ⟨⟨fun h => hu.1.mp (test_of_reach h h₂), fun h => reach_of_test (hl.1.mpr h) h₀⟩,
    ⟨fun h => hu.2.mp (test_of_reach h h₂), fun h => reach_of_test (hl.2.mpr h) h₀⟩⟩

theorem priority_four (x : Inner n m) (h : priority cut x = 4) : x = .e := by
  cases x <;> simp [priority] at *
  split at h <;> omega

theorem priority_one (x : Inner n m) (h : priority cut x = 1) :
    x = .f ∨ ∃ c, x = .pre c := by
  cases x <;> simp [priority] at *
  split at h <;> omega

/-- At u=1 no third event can intervene between e and the upper test for zero. -/
theorem u_window (z : Event n m) (hl : 10 ≤ weight cut F 0 z) (hu : weight cut F 0 z ≤ 11) :
    z = .inl .e ∨ z = .inr (.inl .zero) := by
  rcases z with x | y
  · have hp := priority_range cut x
    rw [weight] at hl hu
    exact .inl (congrArg Sum.inl (priority_four cut x (by omega)))
  · rw [weight] at hl hu
    have he : L y 0 + 2 * R n m = 1 := by split at * <;> omega
    right
    rcases y with (_ | _ | u | c) | t
    · rfl
    · simp [L, R, N] at he
      omega
    · have := pair_range u
      simp [L] at he
      omega
    · simp [L, P, R, N, num] at he
      omega
    · simp [L, R, N] at he
      omega

theorem u_adjacent :
    rank cut F 0 (.inr (.inl .zero)) = rank cut F 0 (.inl .e) + 1 := by
  have h : (1 : ℤ) - 2 * R n m < 0 := by unfold R N; omega
  have he : weight cut F 0 (.inl .e) = 10 := by rfl
  have hz : weight cut F 0 (.inr (.inl .zero)) = 11 := by
    simp [weight, L, h]
  apply adjacent cut F 0 (by rw [hz, he]; omega)
  rw [hz, he]
  exact u_window cut F

/-- The exceptional reverse comparisons on the fourth axis are parametrized by
the star (none) and the clauses (some c). -/
def special : Option (Fin m) → Out n m
  | none => .inl .star
  | some c => .inl (.clause c)

def threshold : Option (Fin m) → ℤ
  | none => 2
  | some c => 3 + (m : ℤ) - num c

theorem threshold_bounds (i : Option (Fin m)) : 2 ≤ threshold i ∧ threshold i ≤ (m : ℤ) + 2 := by
  cases i <;> simp [threshold, num]
  omega

theorem threshold_inj : Function.Injective (threshold (m := m)) := by
  intro i j h
  cases i <;> cases j <;> simp [threshold, num] at * <;> omega

theorem special_L (i : Option (Fin m)) :
    L (special i : Out n m) 3 = threshold i - 2 * R n m := by
  cases i <;> rfl

theorem special_negative (i : Option (Fin m)) : L (special i : Out n m) 3 < 0 := by
  have := threshold_bounds i
  rw [special_L]
  unfold R N
  omega

theorem marked_upper (i : Option (Fin m)) :
    weight cut F 3 (.inr (special i)) = 6 * threshold i + 5 := by
  rw [weight, if_pos (special_negative _), special_L]
  omega

theorem marked_point (i : Option (Fin m)) :
    weight cut F 3 (.inl (assign (special i))) = 6 * threshold i + 7 := by
  cases i <;> simp [weight, special, assign, p, threshold, priority]
  omega

theorem marked_of_priority (x : Inner n m) (h : priority cut x = 1) :
    ∃ i, x = assign (special i) := by
  rcases priority_one cut x h with rfl | ⟨c, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some c, rfl⟩

theorem lower_or_marked (y : Out n m) : (0 ≤ L y 3 ∧ L y 3 ≤ 2) ∨ ∃ i, y = special i := by
  rcases y with (_ | _ | u | c) | t
  · left; simp [L]
  · exact .inr ⟨none, rfl⟩
  · left; simp [L]
  · exact .inr ⟨some c, rfl⟩
  · left; simp [L]

/-- At each exceptional fourth-axis position the next point is forced.
There is no lower test at or above three. -/
theorem w_window (i : Option (Fin m)) (z : Event n m)
    (hl : 6 * threshold i + 5 ≤ weight cut F 3 z)
    (hu : weight cut F 3 z ≤ 6 * threshold i + 7) :
    z = .inr (special i) ∨ z = .inl (assign (special i)) := by
  rcases z with x | y
  · have h : priority cut x = 1 := by
      have := priority_range cut x
      rw [weight] at hl hu
      omega
    obtain ⟨j, rfl⟩ := marked_of_priority cut x h
    rw [marked_point] at hl hu
    have he : j = i := threshold_inj (by omega)
    exact .inr (by rw [he])
  · rcases lower_or_marked y with h | ⟨j, rfl⟩
    · have := threshold_bounds i
      rw [weight, if_neg (not_lt.mpr h.1)] at hl
      omega
    · rw [marked_upper] at hl hu
      have he : j = i := threshold_inj (by omega)
      exact .inl (by rw [he])

theorem w_adjacent (i : Option (Fin m)) :
    rank cut F 3 (.inl (assign (special i))) = rank cut F 3 (.inr (special i)) + 1 := by
  apply adjacent cut F 3 (by rw [marked_point, marked_upper]; omega)
  rw [marked_point, marked_upper]
  exact w_window cut F i

theorem tight_zero (r : ℤ) :
    a cut F r .e 0 = b cut F r (.inl .zero) 0 + (r - 1) := by
  have hz : L (.inl .zero : Out n m) 0 < 0 := by
    change 1 - 2*R n m < 0
    unfold R N
    omega
  rw [a, b, if_pos hz, u_adjacent]
  omega

theorem tight_special (r : ℤ) (i : Option (Fin m)) :
    a cut F r (assign (special i)) 3 = b cut F r (special i) 3 + (r + 1) := by
  rw [a, b, if_pos (special_negative _), w_adjacent]
  omega

theorem other_three (i : Option (Fin m)) :
    ∀ k : Fin 4, k ≠ 3 → p F (assign (special i)) k ≤
      L (special i : Out n m) k + 2 * R n m := by
  rw [all4]
  cases i <;> simp [assign, special, p, L, D, P, R, N, num] <;> omega

theorem ranked_extra (hf : Contiguous F) (hr : 2 * (N n m : ℤ) ≤ r) (y : Out n m) :
    Test (r+1) (a cut F r (assign y)) (b cut F r y) ∧
    Test (r+1) (b cut F r y) (a cut F r (assign y)) := by
  have he := ranked_masks cut F hf hr (by omega) le_rfl y (assign y)
  constructor
  · intro k
    have := he.1.mpr (forward_assign y) k
    omega
  · have hs (i : Option (Fin m)) :
        Test (r+1) (b cut F r (special i)) (a cut F r (assign (special i))) := by
      intro k
      by_cases hk : k = 3
      · subst k
        exact (tight_special cut F r i).le
      · have := (scalar_tests cut F hr (by omega) le_rfl (special i) (assign (special i)) k).2.mpr
          (other_three F i k hk)
        omega
    rcases reverse_assign F y with h | rfl | ⟨c, rfl⟩
    · intro k
      have := he.2.mpr h k
      omega
    · exact hs none
    · exact hs (some c)

/-- The table is sharp at the two integer levels r-1 and r+1. -/
theorem sharp (hf : Contiguous F) (hr : 2 * (N n m : ℤ) ≤ r) :
    Sharp F (a cut F r) (b cut F r) (r-1) r where
  start := by unfold N at hr; omega
  stop := by omega
  rangeA := fun x k => by
    have h := value_range cut F k hr (.inl x)
    exact ⟨h.1, h.2.le⟩
  rangeB := fun y k => by
    have h := value_range cut F k hr (.inr y)
    exact ⟨h.1, h.2.le⟩
  left := ranked_masks cut F hf hr le_rfl (by omega)
  right := ranked_masks cut F hf hr (by omega) le_rfl
  tight := ⟨0, .inr (tight_zero cut F r)⟩
  extra := ranked_extra cut F hf hr

#print axioms scalar_tests
#print axioms ranked_masks
#print axioms no_ties_masks
#print axioms u_adjacent
#print axioms w_adjacent
#print axioms tight_zero
#print axioms tight_special
#print axioms ranked_extra
#print axioms sharp

end PTG.Coord.Ranked
