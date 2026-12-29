import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Reconstruction from small marginals

Choose any common finite support P. Distinct support elements are labeled by
distinct patterns in I → B. The coordinate set I and alphabet B need not be
finite. We first count distinct winning patterns over ordered weights. Natural
multiplicities yield a bound on the residual mass. The empty marginal is included.
-/

namespace TensorTDA.Marginals
noncomputable section
open scoped Classical

variable {I B P : Type*} [Fintype P]
variable {c : P → I → B} {r : ℕ}

/-- Agreement with the prescribed assignment on the selected coordinates. -/
def Matches (c : P → I → B) (S : Finset I) (p : I → B) (x : P) : Prop :=
  ∀ i ∈ S, c x i = p i

section OrderedWeights
variable {A : Type*} [AddCommMonoid A] {μ ν : P → A}

def marginal (c : P → I → B) (μ : P → A) (S : Finset I) (p : I → B) : A :=
  ∑ x, if Matches c S p x then μ x else 0

/-- Equality of all marginals of order at most r. -/
def Agree (c : P → I → B) (r : ℕ) (μ ν : P → A) : Prop :=
  ∀ S : Finset I, S.card ≤ r → ∀ p, marginal c μ S p = marginal c ν S p

/-- Total mass, counting multiplicities. -/
def mass (μ : P → A) : A := ∑ x, μ x

theorem Agree.symm (h : Agree c r μ ν) : Agree c r ν μ :=
  fun S hS p => (h S hS p).symm

theorem Agree.total (h : Agree c r μ ν) : mass μ = mass ν := by
  cases isEmpty_or_nonempty P with
  | inl hP => simp [mass]
  | inr hP =>
    obtain ⟨x⟩ := hP
    simpa [mass, marginal, Matches] using h ∅ (by simp) (c x)

/-- A nonzero balanced difference has a point of positive sign. -/
theorem Agree.positive [LinearOrder A] [IsOrderedCancelAddMonoid A]
    (h : Agree c r μ ν) (hne : μ ≠ ν) : ∃ x, ν x < μ x := by
  by_contra hnone
  have le (x : P) : μ x ≤ ν x := le_of_not_gt (fun k => hnone ⟨x, k⟩)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have lt : mass μ < mass ν := Finset.sum_lt_sum (fun a _ => le a)
    ⟨x, Finset.mem_univ x, lt_of_le_of_ne (le x) hx⟩
  exact lt.ne h.total

/-- Retain only the patterns with value b in coordinate i. -/
def slice (c : P → I → B) (i : I) (b : B) (μ : P → A) (x : P) : A :=
  if c x i = b then μ x else 0

private theorem slice_marginal {i : I} {b : B} {S : Finset I} {p : I → B} {x : P}
    (hx : Matches c S p x) (hb : c x i = b) (μ : P → A) :
    marginal c (slice c i b μ) S p = marginal c μ (insert i S) (c x) := by
  apply Finset.sum_congr rfl
  intro y _
  have hh : Matches c (insert i S) (c x) y ↔ Matches c S p y ∧ c y i = b := by
    constructor
    · intro u
      exact ⟨fun j hj => (u j (Finset.mem_insert_of_mem hj)).trans (hx j hj),
        (u i (Finset.mem_insert_self i S)).trans hb⟩
    · rintro ⟨u, v⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact v.trans hb.symm
      · exact (u j hj).trans (hx j hj).symm
  by_cases ht : Matches c S p y <;> simp [hh, ht, slice]

private theorem slice_empty {i : I} {b : B} {S : Finset I} {p : I → B}
    (h : ¬ ∃ x, Matches c S p x ∧ c x i = b) (μ : P → A) :
    marginal c (slice c i b μ) S p = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : Matches c S p x
  · have hne : c x i ≠ b := fun hb => h ⟨x, hx, hb⟩
    simp [hx, slice, hne]
  · simp [hx]

/-- Fixing a coordinate consumes at most one order of marginal information.
This proof includes assignments conflicting with a coordinate already in S. -/
theorem Agree.slice (h : Agree c (r + 1) μ ν) (i : I) (b : B) :
    Agree c r (slice c i b μ) (slice c i b ν) := by
  intro S hS p
  by_cases hp : ∃ x, Matches c S p x ∧ c x i = b
  · obtain ⟨x, hx, hb⟩ := hp
    rw [slice_marginal hx hb, slice_marginal hx hb]
    exact h _ ((Finset.card_insert_le i S).trans (Nat.succ_le_succ hS)) (c x)
  · rw [slice_empty hp, slice_empty hp]

omit [Fintype P] in
theorem slice_ne {x : P} (hx : μ x ≠ ν x) (i : I) :
    slice c i (c x i) μ ≠ slice c i (c x i) ν := by
  intro h
  exact hx (by simpa [slice] using congrFun h x)

variable [LinearOrder A]

/-- Count distinct patterns on which the first weight is larger. -/
def wins (μ ν : P → A) : ℕ := ∑ x, if ν x < μ x then 1 else 0

omit [AddCommMonoid A] in
theorem wins_card (μ ν : P → A) :
    wins μ ν = (Finset.univ.filter fun x => ν x < μ x).card := by
  simp [wins, ← Finset.sum_filter]

/-- Two distinct slices never count a winning pattern twice. -/
theorem slices_le (c : P → I → B) (μ ν : P → A) (i : I) {a b : B} (hab : a ≠ b) :
    wins (slice c i a μ) (slice c i a ν) + wins (slice c i b μ) (slice c i b ν)
      ≤ wins μ ν := by
  unfold wins
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : c x i = a
  · simp [slice, ha, hab]
  · by_cases hb : c x i = b <;> simp [slice, ha, hb, hab.symm]

variable [IsOrderedCancelAddMonoid A]

/-- Any nonzero discrepancy with vanishing low-order marginals is positive
on at least 2^r distinct patterns. The alphabet may have more than two symbols. -/
theorem wins_threshold (hc : Function.Injective c) (h : Agree c r μ ν) (hne : μ ≠ ν) :
    2 ^ r ≤ wins μ ν := by
  induction r generalizing μ ν with
  | zero =>
    obtain ⟨x, hx⟩ := h.positive hne
    rw [pow_zero, wins_card]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  | succ r ih =>
    obtain ⟨x, hx⟩ := h.positive hne
    obtain ⟨y, hy⟩ := h.symm.positive hne.symm
    have hxy : x ≠ y := by
      rintro rfl
      exact (not_lt_of_ge hx.le) hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hc.ne hxy)
    have a := ih (h.slice i (c x i)) (slice_ne hx.ne' i)
    have b := ih (h.slice i (c y i)) (slice_ne hy.ne i)
    rw [pow_succ, Nat.mul_two]
    exact (Nat.add_le_add a b).trans (slices_le c μ ν i hi)

/-- One side with small support forces uniqueness against any nonnegative rival. -/
theorem sparse_reconstruct (hc : Function.Injective c) (h : Agree c r μ ν)
    (hn : ∀ x, 0 ≤ ν x)
    (small : (Finset.univ.filter fun x => μ x ≠ 0).card < 2 ^ r) : μ = ν := by
  by_contra hne
  have bound := wins_threshold hc h hne
  rw [wins_card] at bound
  apply (not_le_of_gt small) (bound.trans (Finset.card_le_card ?_))
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    ((hn x).trans_lt (Finset.mem_filter.mp hx).2).ne'⟩

end OrderedWeights

section Binary
variable {A : Type*} [AddCancelCommMonoid A] {μ ν : P → A} {c : P → I → Bool}

/-- It suffices to observe the joint true events, including the empty one. -/
def OnesAgree (c : P → I → Bool) (r : ℕ) (μ ν : P → A) : Prop :=
  ∀ S : Finset I, S.card ≤ r →
    marginal c μ S (fun _ => true) = marginal c ν S (fun _ => true)

/-- Mass with prescribed true and false sets. Inconsistent requirements give zero. -/
def both (c : P → I → Bool) (μ : P → A) (T F : Finset I) : A :=
  ∑ x, if (∀ i ∈ T, c x i = true) ∧ (∀ i ∈ F, c x i = false) then μ x else 0

theorem both_split (c : P → I → Bool) (μ : P → A) (T F : Finset I) (j : I) :
    both c μ T (insert j F) + both c μ (insert j T) F = both c μ T F := by
  unfold both
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : c x j <;> simp [h]

theorem OnesAgree.both_eq (h : OnesAgree c r μ ν) (T F : Finset I)
    (bound : (T ∪ F).card ≤ r) : both c μ T F = both c ν T F := by
  induction F using Finset.induction_on generalizing T with
  | empty =>
    have empty (w : P → A) : both c w T ∅ = marginal c w T (fun _ => true) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases k : ∀ i ∈ T, c x i = true <;> simp [Matches, k]
    rw [empty, empty]
    exact h T (by simpa using bound)
  | @insert j F _ ih =>
    have b₁ : (T ∪ F).card ≤ r :=
      (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl T)
        (Finset.subset_insert j F))).trans bound
    have b₂ : (insert j T ∪ F).card ≤ r := by
      simpa only [Finset.insert_union, Finset.union_insert] using bound
    have k := ih (insert j T) b₂
    apply add_right_cancel (b := both c μ (insert j T) F)
    rw [both_split, ih T b₁, k, both_split]

theorem both_marginal (c : P → I → Bool) (μ : P → A) (S : Finset I) (p : I → Bool) :
    both c μ (S.filter fun i => p i = true) (S.filter fun i => p i = false) =
    marginal c μ S p := by
  apply Finset.sum_congr rfl
  intro x _
  have hh : ((∀ i ∈ S.filter (fun i => p i = true), c x i = true) ∧
      (∀ i ∈ S.filter (fun i => p i = false), c x i = false)) ↔ Matches c S p x := by
    constructor
    · rintro ⟨u, v⟩ i hi
      cases h : p i with
      | false => exact v i (Finset.mem_filter.mpr ⟨hi, h⟩)
      | true => exact u i (Finset.mem_filter.mpr ⟨hi, h⟩)
    · intro k
      constructor
      · intro i hi
        obtain ⟨a, b⟩ := Finset.mem_filter.mp hi
        exact (k i a).trans b
      · intro i hi
        obtain ⟨a, b⟩ := Finset.mem_filter.mp hi
        exact (k i a).trans b
  simp only [hh]

/-- Binary all-ones counts and full binary marginal tables determine each other. -/
theorem ones_iff : OnesAgree c r μ ν ↔ Agree c r μ ν := by
  constructor
  · intro h S hs p
    rw [← both_marginal, ← both_marginal]
    apply h.both_eq
    exact (Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ S) (Finset.filter_subset _ S))).trans hs
  · exact fun h S hs => h S hs (fun _ => true)

end Binary

section Multiplicities
variable {μ ν : P → ℕ}

/-- Positive mass remaining after cancellation of common copies. -/
def excess (μ ν : P → ℕ) : ℕ := ∑ x, (μ x - ν x)

theorem excess_add_common (μ ν : P → ℕ) :
    excess μ ν + (∑ x, min (μ x) (ν x)) = mass μ := by
  unfold excess mass
  rw [← Finset.sum_add_distrib]
  simp only [Nat.sub_add_min_cancel]

theorem excess_le (μ ν : P → ℕ) : excess μ ν ≤ mass μ :=
  Finset.sum_le_sum fun x _ => Nat.sub_le (μ x) (ν x)

theorem Agree.balance (h : Agree c r μ ν) : excess μ ν = excess ν μ := by
  apply Nat.add_right_cancel (m := ∑ x, min (μ x) (ν x))
  rw [excess_add_common, h.total]
  simpa only [min_comm] using (excess_add_common ν μ).symm

theorem wins_le_excess (μ ν : P → ℕ) : wins μ ν ≤ excess μ ν := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ν x < μ x
  · rw [if_pos hx]
    exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt hx)
  · simp [hx]

theorem excess_threshold (hc : Function.Injective c) (h : Agree c r μ ν) (hne : μ ≠ ν) :
    2 ^ r ≤ excess μ ν :=
  (wins_threshold hc h hne).trans (wins_le_excess μ ν)

/-- Both sides of the trade have the same positive mass after cancellation. -/
theorem threshold (hc : Function.Injective c) (h : Agree c r μ ν) (hne : μ ≠ ν) :
    mass μ = mass ν ∧ excess μ ν = excess ν μ ∧
    2 ^ r ≤ excess μ ν ∧ 2 ^ r ≤ mass μ ∧ 2 ^ r ≤ mass ν := by
  have e := excess_threshold hc h hne
  have k := e.trans (excess_le μ ν)
  exact ⟨h.total, h.balance, e, k, k.trans_eq h.total⟩

theorem reconstruct (hc : Function.Injective c) (h : Agree c r μ ν)
    (small : mass μ < 2 ^ r) : μ = ν := by
  by_contra hne
  exact (not_le_of_gt small) (threshold hc h hne).2.2.2.1

/-- For binary data, only joint true counts up to order r and the size
of one support are needed. -/
theorem sparse_ones {b : P → I → Bool} (hb : Function.Injective b)
    (h : OnesAgree b r μ ν) (small : (Finset.univ.filter fun x => μ x ≠ 0).card < 2 ^ r) :
    μ = ν :=
  sparse_reconstruct hb (ones_iff.mp h) (fun _ => Nat.zero_le _) small

theorem binary_threshold {b : P → I → Bool} (hb : Function.Injective b)
    (h : OnesAgree b r μ ν) (hne : μ ≠ ν) :
    mass μ = mass ν ∧ 2 ^ r ≤ mass μ ∧ 2 ^ r ≤ mass ν := by
  obtain ⟨e, _, _, k⟩ := threshold hb (ones_iff.mp h) hne
  exact ⟨e, k⟩

end Multiplicities

section Parity

/-- Two complementary halves of a Boolean cube supply sharp witnesses. -/
abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def weight (x : Cube n) : ℕ := ∑ j, (x j).toNat

def evens (x : Cube n) : ℕ := if weight x % 2 = 0 then 1 else 0

def odds (x : Cube n) : ℕ := if weight x % 2 = 0 then 0 else 1

def toggle (i : Fin n) (x : Cube n) : Cube n :=
  fun j => if j = i then !(x j) else x j

theorem toggle_twice (i : Fin n) (x : Cube n) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

def flip (i : Fin n) : Cube n ≃ Cube n :=
  ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩

theorem odd_flip (i : Fin n) (x : Cube n) : odds (flip i x) = evens x := by
  have eq : ∑ j ∈ Finset.univ.erase i, ((flip i x) j).toNat =
      ∑ j ∈ Finset.univ.erase i, (x j).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    change (toggle i x j).toNat = _
    rw [toggle, if_neg hji]
  have split (y : Cube n) :
      weight y = (y i).toNat + ∑ j ∈ Finset.univ.erase i, (y j).toNat :=
    (Finset.add_sum_erase _ (fun j => (y j).toNat) (Finset.mem_univ i)).symm
  have hi : flip i x i = !(x i) := by
    change toggle i x i = _
    simp [toggle]
  have opp : weight (flip i x) % 2 = 0 ↔ ¬ weight x % 2 = 0 := by
    rw [split, split x, eq, hi]
    cases e : x i <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true,
      Bool.toNat_false] <;> omega
  simp only [odds, evens, opp, ite_not]

theorem parity_agree (r : ℕ) :
    Agree (id : Cube (r + 1) → Cube (r + 1)) r evens odds := by
  intro S hS p
  obtain ⟨i, hi⟩ : ∃ i : Fin (r + 1), i ∉ S := by
    by_contra h
    have hsub : Finset.univ ⊆ S := fun i _ => by
      by_contra k
      exact h ⟨i, k⟩
    have hc := (Finset.card_le_card hsub).trans hS
    simp at hc
  apply Fintype.sum_equiv (flip i)
  intro x
  have same (j : Fin (r + 1)) (hj : j ∈ S) : flip i x j = x j := by
    have ne : j ≠ i := by
      rintro rfl
      exact hi hj
    change toggle i x j = _
    rw [toggle, if_neg ne]
  have hm : Matches id S p (flip i x) ↔ Matches id S p x :=
    ⟨fun h j hj => (same j hj).symm.trans (h j hj),
      fun h j hj => (same j hj).trans (h j hj)⟩
  simp only [hm, odd_flip]

theorem parity_ne (n : ℕ) : (evens : Cube n → ℕ) ≠ odds := by
  intro h
  have k := congrFun h (fun _ => false)
  simp [evens, odds, weight] at k

theorem parity_masses (r : ℕ) :
    mass (evens : Cube (r + 1) → ℕ) = 2 ^ r ∧
    mass (odds : Cube (r + 1) → ℕ) = 2 ^ r := by
  have h := (parity_agree r).total
  have add : mass (evens : Cube (r + 1) → ℕ) + mass (odds : Cube (r + 1) → ℕ) =
      2 ^ r * 2 := by
    have one (x : Cube (r + 1)) : evens x + odds x = 1 := by
      unfold evens odds
      split <;> rfl
    unfold mass
    rw [← Finset.sum_add_distrib]
    simp [one, Cube, pow_succ]
  omega

/-- The strict threshold cannot be increased, even for simple binary data. -/
theorem sharp (r : ℕ) :
    ∃ μ ν : Cube (r + 1) → ℕ, μ ≠ ν ∧ Agree id r μ ν ∧
      mass μ = 2 ^ r ∧ mass ν = 2 ^ r :=
  ⟨evens, odds, parity_ne _, parity_agree r, parity_masses r⟩

end Parity

end
end TensorTDA.Marginals

#print axioms TensorTDA.Marginals.Agree.slice
#print axioms TensorTDA.Marginals.wins_threshold
#print axioms TensorTDA.Marginals.sparse_reconstruct
#print axioms TensorTDA.Marginals.ones_iff
#print axioms TensorTDA.Marginals.threshold
#print axioms TensorTDA.Marginals.reconstruct
#print axioms TensorTDA.Marginals.sparse_ones
#print axioms TensorTDA.Marginals.binary_threshold
#print axioms TensorTDA.Marginals.parity_agree
#print axioms TensorTDA.Marginals.parity_masses
#print axioms TensorTDA.Marginals.sharp
