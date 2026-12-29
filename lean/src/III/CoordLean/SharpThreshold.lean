import ClauseInverse
import IntegerCorners
import OrderedCNF
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact threshold and exact matching radius

The tests at the smaller radius imply the required lower bound from a
single diagonal entry.  At the larger radius, an explicit permutation is
independent of the formula.  The argument also applies to perturbed tables
with two consecutive integer levels realizing the same pair of masks.
-/

namespace PTG.Coord

open PTG.Clause

variable {n m : ℕ}

def assign : Out n m → Inner n m
  | .inl .zero => .e
  | .inl .star => .f
  | .inl (.sign u) => .lit u
  | .inl (.clause c) => .pre c
  | .inr (.inl _) => .d
  | .inr (.inr (.inl i)) => .mid i
  | .inr (.inr (.inr c)) => .post c

/-- A fixed perfect matching of the two index sets for all formulas. -/
def pairing (n m : ℕ) : Out n m ≃ Inner n m where
  toFun := assign
  invFun
    | .e => .inl .zero
    | .f => .inl .star
    | .d => .inr (.inl ())
    | .lit u => .inl (.sign u)
    | .mid i => .inr (.inr (.inl i))
    | .pre c => .inl (.clause c)
    | .post c => .inr (.inr (.inr c))
  left_inv := by rintro ((_ | _ | u | c) | (⟨⟩ | i | c)) <;> rfl
  right_inv := by intro x; cases x <;> rfl

theorem forward_assign (y : Out n m) : lower y (assign y) := by
  rcases y with (_ | _ | u | c) | (⟨⟩ | i | c) <;> first | exact trivial | rfl

/-- Only the star and clause columns need one extra unit in reverse. -/
theorem reverse_assign (F : Inc n m) (y : Out n m) :
    upper F y (assign y) ∨ y = .inl .star ∨ ∃ c, y = .inl (.clause c) := by
  rcases y with (_ | _ | u | c) | t
  · exact .inl trivial
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inr (.inr ⟨c, rfl⟩)
  · exact .inl trivial

def Test (r : ℤ) (a b : Point) := ∀ k, b k ≤ a k + r
def Reach (t : ℝ) (a b : Point) := ∀ k, (b k : ℝ) ≤ (a k : ℝ) + t

/-- Integer tests imply the corresponding real tests at all larger delays. -/
theorem reach_of_test {a b : Point} {r : ℤ} {t : ℝ} (h : Test r a b) (ht : (r : ℝ) ≤ t) :
    Reach t a b := by
  intro k
  have hk : (b k : ℝ) ≤ (a k : ℝ) + (r : ℝ) := by exact_mod_cast h k
  exact hk.trans (add_le_add_right ht _)

/-- The open right endpoint is essential. -/
theorem test_of_reach {a b : Point} {r : ℤ} {t : ℝ}
    (h : Reach t a b) (ht : t < (r : ℝ) + 1) : Test r a b := by
  intro k
  by_contra hn
  have hh : (a k : ℝ) + (r : ℝ) + 1 ≤ (b k : ℝ) := by
    exact_mod_cast (show a k + r + 1 ≤ b k by omega)
  linarith [h k]

def HasMasks (F : Inc n m) (a : Inner n m → Point) (b : Out n m → Point) (r : ℤ) : Prop :=
  ∀ y x, (Test r (a x) (b y) ↔ lower y x) ∧ (Test r (b y) (a x) ↔ upper F y x)

/-- Numerical hypotheses for both the ordinary and the strictly ordered tables. -/
structure Sharp (F : Inc n m) (a : Inner n m → Point) (b : Out n m → Point)
    (l r : ℤ) : Prop where
  start : 0 ≤ l
  stop : l ≤ r
  rangeA : ∀ x, InRange r (a x)
  rangeB : ∀ y, InRange r (b y)
  left : HasMasks F a b l
  right : HasMasks F a b r
  tight : ∃ k, b (.inl .zero) k = a .e k + l ∨ a .e k = b (.inl .zero) k + l
  extra : ∀ y, Test (r+1) (a (assign y)) (b y) ∧ Test (r+1) (b y) (a (assign y))

theorem ordinary_extra (F : Inc n m) [∀ c u, Decidable (F c u)] (y : Out n m) :
    Test (R n m + 1) (inner F (assign y)) (outer y) ∧
    Test (R n m + 1) (outer y) (inner F (assign y)) := by
  have h := masks_hull F y (assign y)
  constructor
  · intro k
    have := h.1.mpr (forward_assign y) k
    omega
  · rcases reverse_assign (labelTest F) y with hg | rfl | ⟨c, rfl⟩
    · intro k
      have := h.2.mpr hg k
      omega
    · rw [Test, all4]
      simp [outer, inner, q, p, L, assign, D, P, R, N]
      omega
    · rw [Test, all4]
      simp [outer, inner, q, p, L, assign, D, P, R, N, num]
      omega

/-- The table in the review has a tight forward coordinate at the zero row. -/
theorem ordinary_sharp (F : Inc n m) [∀ c u, Decidable (F c u)] (hf : Contiguous F) :
    Sharp F (inner F) outer (R n m) (R n m) where
  start := radius_nonneg n m
  stop := le_rfl
  rangeA := inner_range F
  rangeB := outer_range
  left := masks F hf
  right := masks F hf
  tight := by
    refine ⟨3, .inl ?_⟩
    change 2 + R n m + R n m = 2 + R n m + R n m
    rfl
  extra := ordinary_extra F

section Matrices

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {K : Type*} [Field K] {A B C D : Y → X → Prop}

theorem weaken (h : InversePair K A B) (ha : ∀ y x, A y x → C y x)
    (hb : ∀ y x, B y x → D y x) : InversePair K C D := by
  obtain ⟨a, b, h₁, h₂, f, g⟩ := h
  exact ⟨a, b, h₁, h₂, fun y x hx => ha y x (f y x hx), fun y x hx => hb y x (g y x hx)⟩

/-- Every diagonal of an inverse product uses a slot present in both directions. -/
theorem diagonal (h : InversePair K A B) (y : Y) : ∃ x, A y x ∧ B y x := by
  obtain ⟨a, b, h₁, _, f, g⟩ := h
  have he : (∑ x, a y x * b x y) = 1 := by rw [← Matrix.mul_apply, h₁, Matrix.one_apply_eq]
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  exact ⟨x, f y x (left_ne_zero_of_mul hx), g y x (right_ne_zero_of_mul hx)⟩

/-- A matching gives a pair of explicit inverse permutation matrices. -/
theorem permutation_pair (K : Type*) [Field K] (e : Y ≃ X)
    (h : ∀ y, A y (e y) ∧ B y (e y)) : InversePair K A B := by
  let a : Matrix Y X K := Matrix.of fun y x => if e y = x then 1 else 0
  let b : Matrix X Y K := Matrix.of fun x y => if e.symm x = y then 1 else 0
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · ext y z
    simp [a, b, Matrix.mul_apply, Matrix.one_apply, e.symm_apply_eq]
  · ext x w
    simp [a, b, Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq_symm_apply]
  · intro y x hx
    by_cases he : e y = x
    · exact he ▸ (h y).1
    · exact (hx (by simp [a, he])).elim
  · intro y x hx
    by_cases he : e.symm x = y
    · have he' := (e.symm_apply_eq.mp he).symm
      exact he' ▸ (h y).2
    · exact (hx (by simp [b, he])).elim

end Matrices

variable {F : Inc n m} {a : Inner n m → Point} {b : Out n m → Point} {l r : ℤ}

def Feasible (K : Type*) [Field K] (a : Inner n m → Point) (b : Out n m → Point)
    (t : ℝ) : Prop :=
  InversePair K (fun y x => Reach t (a x) (b y)) (fun y x => Reach t (b y) (a x))

def Matched (a : Inner n m → Point) (b : Out n m → Point) (t : ℝ) : Prop :=
  ∃ e : Out n m ≃ Inner n m, ∀ y, Reach t (a (e y)) (b y) ∧ Reach t (b y) (a (e y))

theorem zero_slot {x : Inner n m} (ha : lower (.inl .zero) x)
    (hb : upper F (.inl .zero) x) : x = .e := by
  cases x <;> simp [lower, upper, forward, reverse] at *

theorem star_slot {x : Inner n m} (ha : lower (.inl .star) x)
    (hb : upper F (.inl .star) x) : x = .e := by
  cases x <;> simp [lower, upper, forward, reverse] at *

namespace Sharp

variable (h : Sharp F a b l r)

include h

theorem matching_iff (t : ℝ) : Matched a b t ↔ (r : ℝ) + 1 ≤ t := by
  constructor
  · rintro ⟨e, he⟩
    by_contra! ht
    have hh (y : Out n m) : lower y (e y) ∧ upper F y (e y) :=
      ⟨(h.right y (e y)).1.mp (test_of_reach (he y).1 ht),
       (h.right y (e y)).2.mp (test_of_reach (he y).2 ht)⟩
    have hz := zero_slot (hh (.inl .zero)).1 (hh (.inl .zero)).2
    have hs := star_slot (hh (.inl .star)).1 (hh (.inl .star)).2
    exact (by simp : (Sum.inl Row.zero : Out n m) ≠ .inl .star) (e.injective (hz.trans hs.symm))
  · intro ht
    have he : ((r + 1 : ℤ) : ℝ) ≤ t := by simpa using ht
    exact ⟨pairing n m, fun y => ⟨reach_of_test (h.extra y).1 he, reach_of_test (h.extra y).2 he⟩⟩

/-- Exact classification at every real threshold, including both jump values. -/
theorem feasible_iff (K : Type*) [Field K] (t : ℝ) :
    Feasible K a b t ↔ ((l : ℝ) ≤ t ∧ Satisfiable F) ∨ (r : ℝ) + 1 ≤ t := by
  constructor
  · intro ht
    by_cases he : (r : ℝ) + 1 ≤ t
    · exact .inr he
    have hu := lt_of_not_ge he
    have hf (y : Out n m) (x : Inner n m) (hf : Reach t (a x) (b y)) : lower y x :=
      (h.right y x).1.mp (test_of_reach hf hu)
    have hg (y : Out n m) (x : Inner n m) (hg : Reach t (b y) (a x)) : upper F y x :=
      (h.right y x).2.mp (test_of_reach hg hu)
    refine .inl ⟨?_, (inversePair_iff K F).mp (weaken ht hf hg)⟩
    obtain ⟨x, h₁, h₂⟩ := diagonal ht (.inl .zero)
    have hx := zero_slot (hf _ _ h₁) (hg _ _ h₂)
    subst x
    obtain ⟨k, hh | hh⟩ := h.tight
    · have hk := h₁ k
      rw [hh, Int.cast_add] at hk
      exact le_of_add_le_add_left hk
    · have hk := h₂ k
      rw [hh, Int.cast_add] at hk
      exact le_of_add_le_add_left hk
  · rintro (⟨hl, hs⟩ | he)
    · exact weaken ((inversePair_iff K F).mpr hs)
        (fun y x hx => reach_of_test ((h.left y x).1.mpr hx) hl)
        (fun y x hx => reach_of_test ((h.left y x).2.mpr hx) hl)
    · obtain ⟨e, h'⟩ := (h.matching_iff t).mpr he
      exact permutation_pair K e h'

end Sharp

theorem triples_feasible (G : Triples n m) (K : Type*) [Field K] (t : ℝ) :
    Feasible K (inner (ordered G)) outer t ↔
      ((R (n + m * 3) (m + m * 3) : ℝ) ≤ t ∧ Satisfiable (source G)) ∨
        (R (n + m * 3) (m + m * 3) : ℝ) + 1 ≤ t := by
  rw [(ordinary_sharp (ordered G) (ordered_contiguous G)).feasible_iff, ordered_sat]

#print axioms ordinary_extra
#print axioms ordinary_sharp
#print axioms diagonal
#print axioms permutation_pair
#print axioms Sharp.matching_iff
#print axioms Sharp.feasible_iff
#print axioms triples_feasible

end PTG.Coord
