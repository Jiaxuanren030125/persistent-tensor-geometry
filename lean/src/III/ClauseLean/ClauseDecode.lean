import ClauseMasks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Reading a satisfying assignment from a constrained right inverse

Only zero products and nonzero products are needed here. Thus the argument
also works over any nontrivial semiring without zero divisors.
-/

namespace PTG.Clause

section Orthogonality

variable {X Y : Type} [Fintype X] [DecidableEq Y]
  {K : Type*} [Semiring K]
  {A : Matrix Y X K} {B : Matrix X Y K}

/-- An entry with at most one contributing term. -/
private theorem single_term (h : A * B = 1) (i j : Y) (x : X)
    (hs : ∀ z, A i z ≠ 0 → B z j ≠ 0 → z = x) :
    A i x * B x j = (1 : Matrix Y Y K) i j := by
  rw [← h, Matrix.mul_apply]
  symm
  apply Fintype.sum_eq_single x
  intro z hz
  by_contra hp
  exact hz (hs z (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp))

variable [Nontrivial K]

/-- A unique possible intersection in a diagonal entry forces both factors. -/
private theorem diagonal_term (h : A * B = 1) (i : Y) (x : X)
    (hs : ∀ z, A i z ≠ 0 → B z i ≠ 0 → z = x) :
    A i x ≠ 0 ∧ B x i ≠ 0 := by
  have h₁ := single_term h i i x hs
  rw [Matrix.one_apply_eq] at h₁
  exact ⟨left_ne_zero_of_mul_eq_one h₁, right_ne_zero_of_mul_eq_one h₁⟩

variable [NoZeroDivisors K]

omit [Nontrivial K] in
/-- A nonzero term off the diagonal requires a second nonzero term. -/
private theorem other_term (h : A * B = 1) {i j : Y} (hne : i ≠ j) {x : X}
    (ha : A i x ≠ 0) (hb : B x j ≠ 0) :
    ∃ z, z ≠ x ∧ A i z ≠ 0 ∧ B z j ≠ 0 := by
  by_contra hn
  have hx := single_term h i j x (fun z a b => by
    by_contra hz
    exact hn ⟨z, hz, a, b⟩)
  rw [Matrix.one_apply_ne hne] at hx
  exact mul_ne_zero ha hb hx

/-- Distinct columns of a right inverse cannot both be supported on one slot. -/
private theorem separate_columns (h : A * B = 1) {i j : Y} (hne : i ≠ j) (x : X)
    (hi : ∀ z, B z i ≠ 0 → z = x) (hj : ∀ z, B z j ≠ 0 → z = x) : False := by
  have hu := (diagonal_term h i x fun z _ => hi z).1
  have hv := (diagonal_term h j x fun z _ => hj z).2
  obtain ⟨z, hz, _, hb⟩ := other_term h hne hu hv
  exact hz (hj z hb)

end Orthogonality

section Decode

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
  {K : Type*} [Semiring K] [Nontrivial K] [NoZeroDivisors K]
  {F : C → V × Bool → Prop}
  {A : Matrix (Row V C) (Slot V C) K} {B : Matrix (Slot V C) (Row V C) K}

open scoped Classical in
/-- Read the positive coefficient in row zero. An unused variable defaults to false. -/
noncomputable def readAssignment (A : Matrix (Row V C) (Slot V C) K) (i : V) : Bool :=
  decide (A .zero (.lit (i, true)) ≠ 0)

/-- The two special diagonals and their off-diagonal force the common clause term. -/
theorem common_nonzero (h : A * B = 1)
    (ha : ∀ y x, A y x ≠ 0 → forward y x) (hb : ∀ y x, B x y ≠ 0 → reverse F y x) :
    A .zero .d ≠ 0 := by
  have h₀ := (diagonal_term h .zero .e (by
    intro z a b
    have hz := And.intro (ha _ _ a) (hb _ _ b)
    cases z <;> simp [forward, reverse] at hz ⊢)).1
  have h₁ := (diagonal_term h .star .e (by
    intro z a b
    have hz := And.intro (ha _ _ a) (hb _ _ b)
    cases z <;> simp [forward, reverse] at hz ⊢)).2
  obtain ⟨z, hz, a, b⟩ := other_term h (by intro he; cases he) h₀ h₁
  have h₂ := And.intro (ha _ _ a) (hb _ _ b)
  cases z <;> simp [forward, reverse] at hz h₂
  exact a

omit [Nontrivial K] in
/-- A nonzero literal coefficient forces its entire reverse sign column onto the middle. -/
theorem middle_only (h : A * B = 1)
    (ha : ∀ y x, A y x ≠ 0 → forward y x) (hb : ∀ y x, B x y ≠ 0 → reverse F y x)
    {u : V × Bool} (hu : A .zero (.lit u) ≠ 0) :
    ∀ z, B z (.sign u) ≠ 0 → z = .mid u.1 := by
  have h₁ := single_term h .zero (.sign u) (.lit u) (by
    intro z a b
    have hz := And.intro (ha _ _ a) (hb _ _ b)
    cases z <;> simp [forward, reverse] at hz ⊢
    exact hz)
  rw [Matrix.one_apply_ne (by intro he; cases he)] at h₁
  have h₂ := (mul_eq_zero.mp h₁).resolve_left hu
  intro z b
  have hz := hb _ _ b
  cases z <;> simp [reverse] at hz ⊢
  · subst_vars
    exact (b h₂).elim
  · exact hz

/-- Opposite signs cannot both have nonzero coefficients in row zero. -/
theorem signs_exclusive (h : A * B = 1)
    (ha : ∀ y x, A y x ≠ 0 → forward y x) (hb : ∀ y x, B x y ≠ 0 → reverse F y x)
    (i : V) (hp : A .zero (.lit (i, true)) ≠ 0)
    (hn : A .zero (.lit (i, false)) ≠ 0) : False :=
  separate_columns h (by simp) (.mid i) (middle_only h ha hb hp) (middle_only h ha hb hn)

/-- The strict inequalities on the corrections leave only the common slot
on a clause diagonal. Orthogonality to row zero then forces a literal. -/
theorem clause_hit (h : A * B = 1)
    (ha : ∀ y x, A y x ≠ 0 → forward y x) (hb : ∀ y x, B x y ≠ 0 → reverse F y x)
    (c : C) : ∃ u, F c u ∧ A .zero (.lit u) ≠ 0 := by
  have hd := (diagonal_term h (.clause c) .d (by
    intro z a b
    have hz := And.intro (ha _ _ a) (hb _ _ b)
    cases z <;> simp [forward, reverse] at hz ⊢
    · exact (ne_of_gt hz.2 hz.1).elim
    · exact (ne_of_lt hz.2 hz.1).elim)).2
  obtain ⟨z, hz, a, b⟩ := other_term h (by intro he; cases he) (common_nonzero h ha hb) hd
  have h₂ := And.intro (ha _ _ a) (hb _ _ b)
  cases z <;> simp [forward, reverse] at hz h₂
  exact ⟨_, h₂, a⟩

/-- Soundness for each proposed witness, with a fixed decoding rule. -/
theorem decode (h : A * B = 1)
    (ha : ∀ y x, A y x ≠ 0 → forward y x) (hb : ∀ y x, B x y ≠ 0 → reverse F y x) :
    ∀ c, ∃ u, F c u ∧ readAssignment A u.1 = u.2 := by
  intro c
  obtain ⟨⟨i, s⟩, hc, hu⟩ := clause_hit h ha hb c
  refine ⟨(i, s), hc, ?_⟩
  cases s
  · have hp : A .zero (.lit (i, true)) = 0 := by
      by_contra ht
      exact signs_exclusive h ha hb i ht hu
    simp [readAssignment, hp]
  · simp [readAssignment, hu]

end Decode

#print axioms common_nonzero
#print axioms middle_only
#print axioms signs_exclusive
#print axioms clause_hit
#print axioms decode

end PTG.Clause
