import HookDescent.Paths
import HookDescent.Summands
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Arbitrarily large distance gaps in dimension three
-/

noncomputable section
open scoped ENNReal
namespace HookDescent.Transport

universe u
variable {K : Type u} [Field K] {n : ℕ}

abbrev Axis := Fin 3

def start (s : ℕ) (k : Axis) : ℝ :=
  if k.val = 0 then s else if k.val = 1 then -(s : ℝ) else 0

def length (n : ℕ) (k : Axis) : ℝ := if k.val = 2 then 2*(n : ℝ) else 5

theorem long_length (hn : 3 ≤ n) (k : Axis) : 2 + 2 < length n k := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold length
  split <;> linarith

theorem max_length (hn : 3 ≤ n) (k : Axis) : length n k ≤ 2*(n : ℝ) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold length
  split <;> linarith

def family (hn : 3 ≤ n) (a : Label n → ℕ) (i : Label n) : Bar Axis where
  birth := start (a i)
  death k := start (a i) k + length n k
  strict k := by linarith [long_length hn k]

def Close (x y : ℕ) : Prop := x ≤ y+2 ∧ y ≤ x+2

theorem close_axes {x y : ℕ} (h : Close x y) (k : Axis) :
    start x k ≤ start y k + 2 ∧ start y k ≤ start x k + 2 := by
  have l : (x : ℝ) ≤ y + 2 := by exact_mod_cast h.1
  have r : (y : ℝ) ≤ x + 2 := by exact_mod_cast h.2
  fin_cases k <;> norm_num [start] <;> constructor <;> linarith

theorem different (n : ℕ) {x y : ℕ} (h : x ≠ y) :
    ∃ k, start y k + length n k ≤ start x k + 2 + 2 := by
  rcases lt_or_gt_of_ne h with l | l
  · refine ⟨1, ?_⟩
    change -(y : ℝ) + 5 ≤ -(x : ℝ) + 2 + 2
    have hh : (x : ℝ) + 1 ≤ y := by exact_mod_cast l
    linarith
  · refine ⟨0, ?_⟩
    change (y : ℝ) + 5 ≤ (x : ℝ) + 2 + 2
    have hh : (y : ℝ) + 1 ≤ x := by exact_mod_cast l
    linarith

variable (hn : 3 ≤ n) {a b : Label n → ℕ} {w : Label n → Label n → K}

theorem compatible (hn : 3 ≤ n) (h : ∀ i j, w i j ≠ 0 → Close (a i) (b j)) :
    Weighted.Compatible (rects (family hn a)) (rects (family hn b)) (Shift.diag Axis 2) w := by
  intro p q hpq i j hw hi hj
  refine ⟨⟨hi.1.trans hpq, fun k => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩
  · change q k < start (a i) k + length n k
    have hh : q k + 2 < start (b j) k + length n k := hj.2 k
    linarith [(close_axes (h i j hw) k).2]
  · exact (close_axes (h i j hw) k).2.trans (add_le_add_left (hi.1 k) 2)
  · exact (add_le_add_left (hpq k) 2).trans_lt (hj.2 k)

theorem returns (hn : 3 ≤ n) (h : ∀ i j, w i j ≠ 0 → Close (a i) (b j))
    (ha : Function.Injective a) :
    Weighted.Returns (rects (family hn a)) (rects (family hn b)) (Shift.diag Axis 2) w := by
  intro p i j hi hj
  have e : i = j := by
    by_contra bad
    obtain ⟨k, hk⟩ := different n (ha.ne bad)
    have hp : start (a i) k ≤ p k := hi.1 k
    have hq : p k + 2 + 2 < start (a j) k + length n k := hj.2 k
    linarith
  subst j
  refine ⟨rfl, fun j hw => ⟨fun k => ?_, fun k => ?_⟩⟩
  · exact (close_axes (h i j hw) k).2.trans (add_le_add_left (hi.1 k) 2)
  · change p k + 2 < start (b j) k + length n k
    have hq : p k + 2 + 2 < start (a i) k + length n k := hj.2 k
    linarith [(close_axes (h i j hw) k).1]

open Classical in
def forward (K : Type u) [Field K] (i j : Label n) : K :=
  if Adjacent i j then 1 else 0

def backward (K : Type u) [Field K] (j i : Label n) : K := weight K i j

theorem product (K : Type u) [Field K] (i j : Label n) :
    backward K j i * forward K i j = weight K i j := by
  unfold backward forward
  by_cases h : Adjacent i j
  · rw [if_pos h, mul_one]
  · rw [weight_off K h, zero_mul]

def A := family hn left
def B := family hn right

theorem rectangles (K : Type u) [Field K] (hn : 3 ≤ n) :
    Interleaved K (rects (A hn)) (rects (B hn)) 2 := by
  have f : ∀ i j : Label n, forward K i j ≠ 0 → Close (left i) (right j) := by
    intro i j h
    by_contra bad
    exact h (if_neg (show ¬ Adjacent i j from bad))
  have g : ∀ j i : Label n, backward K j i ≠ 0 → Close (right j) (left i) := by
    intro j i h
    have he : Adjacent i j := by_contra fun bad => h (weight_off K bad)
    exact he.symm
  refine ⟨by norm_num, ⟨Weighted.witness (compatible hn f) (compatible hn g)
    (returns hn f left_inj) (returns hn g right_inj) (Shift.extensive_diag Axis (by norm_num))
    ?_ ?_⟩⟩
  · intro i
    simp only [product]
    exact row K i
  · intro j
    calc
      _ = ∑ i, weight K i j := Finset.sum_congr rfl fun i _ =>
        (mul_comm _ _).trans (product K i j)
      _ = 1 := column K j

theorem significant (K : Type u) [Field K] (hn : 3 ≤ n) (a : Label n → ℕ) (i : Label n) :
    ¬ Interleaved K (rects (fun _ : Unit => family hn a i)) (empty Axis) 2 := by
  rintro ⟨_, h⟩
  refine survives_zero (U := rects (fun _ : Unit => family hn a i)) (p := start (a i))
    (T := Shift.diag Axis 2) (S := Shift.diag Axis 2) K ()
    (family hn a i).rect_birth ?_ h
  refine ⟨fun k => ?_, fun k => ?_⟩
  · change start (a i) k ≤ start (a i) k + 2 + 2
    linarith
  · change start (a i) k + 2 + 2 < start (a i) k + length n k
    linarith [long_length hn k]

end HookDescent.Transport

end

/-!
# A rank lower bound growing linearly in the number of summands

At the grade (n,0,0), all n+1 positions from 0 to n are active on
the left. The common last coordinate keeps all these hooks alive through
every delay strictly below n. The right diagram can use at most n slots.
-/

noncomputable section
namespace HookDescent.Transport

universe u
variable {n : ℕ} {K : Type u} [Field K]

def first (i : Fin (n+1)) : Label n :=
  if i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩ else
    if h : i.val / 2 < n then .inr ⟨i.val / 2, h⟩ else base n 0

theorem first_left (i : Fin (n+1)) : left (first i) = i.val := by
  unfold first
  split
  · simp only [left]
    omega
  · split
    · simp only [left]
      omega
    · omega

theorem first_inj : Function.Injective (@first n) := by
  intro i j h
  exact Fin.ext ((first_left i).symm.trans ((congrArg left h).trans (first_left j)))

def test (n : ℕ) (k : Axis) : ℝ := if k.val = 0 then n else 0

theorem early_left (i : Fin (n+1)) : start (left (first i)) ≤ test n := by
  rw [first_left]
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
  intro k
  fin_cases k
  · exact hi
  · exact neg_nonpos.mpr (Nat.cast_nonneg i.val)
  · exact le_rfl

def available (i : Fin n) : Label n := .inl ⟨i.val, by omega⟩

theorem cover {j : Label n} (hj : right j < 2*n) : ∃ i, available i = j := by
  cases j with
  | inl i =>
    simp only [right] at hj
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  | inr i =>
    simp only [right] at hj
    omega

theorem hooks_lower_of_right (hn : 3 ≤ n) {b : Label n → ℕ}
    (hb : ∀ j, right j ≤ b j) {ε : ℝ}
    (h : Interleaved K (hooks (A hn)) (hooks (family hn b)) ε) : (n : ℝ) ≤ ε := by
  by_contra! small
  obtain ⟨he, ⟨w⟩⟩ := h
  let T := Shift.diag Axis ε
  have hp : test n ≤ T (T (test n)) := (w.hT _).trans (w.hS _)
  have alive (i : Fin (n+1)) : ¬ (A hn (first i)).death ≤ T (T (test n)) := by
    intro bad
    have hz : (0 : ℝ) + 2*(n : ℝ) ≤ 0 + ε + ε := bad 2
    linarith
  have right_live (j : Label n) (hj : (hooks (family hn b) j).live (T (test n))) :
      ∃ t, available t = j := by
    apply cover
    have hx : (b j : ℝ) ≤ (n : ℝ) + ε := hj.1 0
    have hr : (right j : ℝ) ≤ b j := by exact_mod_cast hb j
    have lt : (right j : ℝ) < 2*(n : ℝ) := by linarith
    exact_mod_cast lt
  have impossible := rank_bound (p := test n) w first first_inj available
    (fun i => ⟨early_left i, fun e => alive i (e.trans hp)⟩)
    (fun i => ⟨(early_left i).trans hp, alive i⟩) right_live
  simp at impossible

theorem hooks_lower (hn : 3 ≤ n) {ε : ℝ}
    (h : Interleaved K (hooks (A hn)) (hooks (B hn)) ε) : (n : ℝ) ≤ ε :=
  hooks_lower_of_right hn (fun _ => le_rfl) h

private def zeroMap (K : Type u) [Field K] (U V : Label n → Support Axis)
    (T : Shift Axis) : Natural K U V T where
  app _ := 0
  natural _ _ := (map_zero _).symm

private theorem zero_return (K : Type u) [Field K] (hn : 3 ≤ n)
    (a : Label n → ℕ) (V : Label n → Support Axis)
    (ht : (Shift.diag Axis (n : ℝ)).Extensive) :
    (zeroMap K V (hooks (family hn a)) (Shift.diag Axis (n : ℝ))).comp
      (zeroMap K (hooks (family hn a)) V (Shift.diag Axis (n : ℝ))) =
      Natural.eta K (hooks (family hn a)) (Shift.extensive_comp ht ht) := by
  apply Natural.ext
  intro p x
  let T := Shift.diag Axis (n : ℝ)
  change 0 = move K (hooks (family hn a)) ((ht p).trans (ht (T p))) x
  symm
  apply DFinsupp.ext
  intro i
  by_cases hi : (hooks (family hn a) i).live p
  · have dead : ¬ (hooks (family hn a) i).live (T (T p)) := by
      intro bad
      apply bad.2
      intro k
      change start (a i) k + length n k ≤ p k + (n : ℝ) + (n : ℝ)
      have hs : start (a i) k ≤ p k := hi.1 k
      linarith [max_length hn k]
    exact slot_dead dead _
  · rw [move_apply, slot_dead hi (x i), map_zero]
    rfl

theorem hooks_upper_of_right (K : Type u) [Field K] (hn : 3 ≤ n) (b : Label n → ℕ) :
    Interleaved K (hooks (A hn)) (hooks (family hn b)) (n : ℝ) := by
  have he : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  let T := Shift.diag Axis (n : ℝ)
  have hT : T.Extensive := Shift.extensive_diag Axis he
  exact ⟨he, ⟨⟨hT, hT, zeroMap K (hooks (A hn)) (hooks (family hn b)) T,
    zeroMap K (hooks (family hn b)) (hooks (A hn)) T,
    zero_return K hn left (hooks (family hn b)) hT, zero_return K hn b (hooks (A hn)) hT⟩⟩⟩

theorem hooks_upper (K : Type u) [Field K] (hn : 3 ≤ n) :
    Interleaved K (hooks (A hn)) (hooks (B hn)) (n : ℝ) :=
  hooks_upper_of_right K hn right

theorem distances (K : Type u) [Field K] (hn : 3 ≤ n) :
    dI K (rects (A hn)) (rects (B hn)) ≤ ENNReal.ofReal 2 ∧
    dI K (hooks (A hn)) (hooks (B hn)) = ENNReal.ofReal (n : ℝ) := by
  refine ⟨sInf_le ⟨_, rectangles K hn, rfl⟩,
    le_antisymm (sInf_le ⟨_, hooks_upper K hn, rfl⟩) ?_⟩
  apply le_sInf
  rintro _ ⟨ε, h, rfl⟩
  exact ENNReal.ofReal_le_ofReal (hooks_lower hn h)

theorem unbounded (K : Type u) [Field K] (r : ℝ) :
    ∃ (n : ℕ) (hn : 3 ≤ n),
      (∀ i, ¬ Interleaved K (rects (fun _ : Unit => A hn i)) (empty Axis) 2) ∧
      (∀ j, ¬ Interleaved K (rects (fun _ : Unit => B hn j)) (empty Axis) 2) ∧
      Interleaved K (rects (A hn)) (rects (B hn)) 2 ∧
      ∀ ε : ℝ, ε ≤ r → ¬ Interleaved K (hooks (A hn)) (hooks (B hn)) ε := by
  obtain ⟨n, hr⟩ := exists_nat_gt r
  have hn : 3 ≤ n+3 := by omega
  refine ⟨n+3, hn, significant K hn left, significant K hn right, rectangles K hn, ?_⟩
  intro ε le h
  have hh := hooks_lower hn h
  push_cast at hh
  linarith

end HookDescent.Transport

end

/-!
# Moving the first right endpoint gives exact rectangle distance 2

Only the position zero is changed, to position three. The diagonal entry
at the old origin already vanishes in the signed matrix.
-/

noncomputable section
namespace HookDescent.Transport

universe u
variable {n : ℕ} {K : Type u} [Field K]

namespace Exact

def shiftedRight (i : Label n) : ℕ := if right i = 0 then 3 else right i

theorem increase (i : Label n) : right i ≤ shiftedRight i := by
  unfold shiftedRight
  split <;> omega

theorem injective (hn : 3 ≤ n) : Function.Injective (@shiftedRight n) := by
  intro i j h
  have exc (t : Label n) : right t ≠ 3 := by
    cases t <;> simp only [right] <;> omega
  apply right_inj
  unfold shiftedRight at h
  split at h <;> split at h <;> grind

theorem min_right (hn : 3 ≤ n) (j : Label n) : 2 ≤ shiftedRight j := by
  cases j <;> simp only [shiftedRight, right] <;> split <;> omega

theorem base_ne (hn : 3 ≤ n) {t : ℕ} (ht : t ≠ 0) : base n 0 ≠ base n t := by
  simp [base, Fin.ext_iff]
  omega

theorem correction_base (K : Type u) [Field K] (hn : 3 ≤ n) (k : Fin n) :
    correction K k (base n 0) (base n 0) = if k.val = 0 then -1 else 0 := by
  have he : unitAt K (.inr k : Label n) (base n 0) = 0 := if_neg (by simp [base])
  have hz (m : ℕ) (hm : m ≠ 0) : unitAt K (base n m) (base n 0) = 0 :=
    if_neg (base_ne hn hm)
  have ht : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  unfold correction
  rw [Finset.sum_eq_single_of_mem 0 ht]
  · simp only [edge, he, hz (k.val+n) (by omega), hz (k.val+(0+1)) (by omega),
      zero_mul, mul_zero, add_zero, sub_self, zero_add]
    by_cases h : k.val = 0
    · rw [if_pos h, h]
      simp [unitAt]
    · rw [if_neg h, hz k.val h, zero_mul, sub_self]
  · intro t _ h
    simp [edge, hz (k.val+t) (by omega)]

theorem weight_base (K : Type u) [Field K] (hn : 3 ≤ n) :
    weight K (base n 0) (base n 0) = 0 := by
  let k : Fin n := ⟨0, by omega⟩
  have hd : diagonal K (base n 0) (base n 0) = 1 := by simp [base, diagonal, unitAt]
  unfold weight
  rw [hd, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [correction_base K hn, if_pos (show k.val = 0 from rfl), add_neg_cancel]
  · intro j _ hj
    exact (correction_base K hn j).trans (if_neg (fun he => hj (Fin.ext he)))

theorem supported (hn : 3 ≤ n) {i j : Label n} (hw : weight K i j ≠ 0) :
    Close (left i) (shiftedRight j) := by
  have adj : Adjacent i j := by_contra fun h => hw (weight_off K h)
  unfold shiftedRight
  split
  · rename_i hj
    have hj0 : j = base n 0 := right_inj (hj.trans (by simp [right, base]))
    have hi : left i ≠ 0 := by
      intro h
      have hi0 : i = base n 0 := left_inj (h.trans (by simp [left, base]))
      rw [hi0, hj0] at hw
      exact hw (weight_base K hn)
    unfold Close
    unfold Adjacent at adj
    omega
  · exact adj

open Classical in
def mask (K : Type u) [Field K] (i j : Label n) : K :=
  if weight K i j = 0 then 0 else 1

theorem entry (K : Type u) [Field K] (i j : Label n) :
    backward K j i * mask K i j = weight K i j := by
  unfold mask backward
  split
  · rename_i h
    rw [h, zero_mul]
  · rw [mul_one]

def C (hn : 3 ≤ n) := family hn shiftedRight

theorem rectangles (K : Type u) [Field K] (hn : 3 ≤ n) :
    Interleaved K (rects (A hn)) (rects (C hn)) 2 := by
  have f : ∀ i j : Label n, mask K i j ≠ 0 → Close (left i) (shiftedRight j) :=
    fun _ _ h => supported (K := K) hn (fun hw => h (if_pos hw))
  have g : ∀ j i : Label n, backward K j i ≠ 0 → Close (shiftedRight j) (left i) :=
    fun _ _ h => (supported hn h).symm
  refine ⟨by norm_num, ⟨Weighted.witness (compatible hn f) (compatible hn g)
    (returns hn f left_inj) (returns hn g (injective hn)) (Shift.extensive_diag Axis (by norm_num))
    ?_ ?_⟩⟩
  · intro i
    simp only [entry]
    exact row K i
  · intro j
    calc
      _ = ∑ i, weight K i j := Finset.sum_congr rfl fun i _ =>
        (mul_comm _ _).trans (entry K i j)
      _ = 1 := column K j

theorem rectangles_lower (hn : 3 ≤ n) {ε : ℝ}
    (h : Interleaved K (rects (A hn)) (rects (C hn)) ε) : 2 ≤ ε := by
  by_contra! low
  obtain ⟨he,w⟩ := h
  let i := base n 0
  refine through_dead (U := rects (A hn)) (W := rects (C hn)) (p := start (left i))
    (T := Shift.diag Axis ε) (S := Shift.diag Axis ε) K i (A hn i).rect_birth ?_ ?_ w
  · refine ⟨fun k => ?_, fun k => ?_⟩
    · change start (left i) k ≤ start (left i) k + ε + ε
      linarith
    · change start (left i) k + ε + ε < start (left i) k + length n k
      linarith [long_length hn k]
  · intro j hj
    have h0 : (shiftedRight j : ℝ) ≤ (left i : ℝ) + ε := hj.1 0
    have hl : left i = 0 := by simp [i, base, left]
    have hh : (2 : ℝ) ≤ shiftedRight j := by exact_mod_cast (min_right hn j)
    rw [hl, Nat.cast_zero] at h0
    linarith

/-- An exact unbounded gap at a fixed, positive rectangle distance. -/
theorem distances (K : Type u) [Field K] (hn : 3 ≤ n) :
    dI K (rects (A hn)) (rects (C hn)) = ENNReal.ofReal 2 ∧
    dI K (hooks (A hn)) (hooks (C hn)) = ENNReal.ofReal (n : ℝ) := by
  constructor
  · refine le_antisymm (sInf_le ⟨_, rectangles K hn, rfl⟩) ?_
    apply le_sInf
    rintro _ ⟨ε, h, rfl⟩
    exact ENNReal.ofReal_le_ofReal (rectangles_lower hn h)
  · refine le_antisymm (sInf_le ⟨_, hooks_upper_of_right K hn shiftedRight, rfl⟩) ?_
    apply le_sInf
    rintro _ ⟨ε, h, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hooks_lower_of_right hn increase h)

end Exact
end HookDescent.Transport

end

/-!
# The unbounded family in the functor category
-/

noncomputable section
open CategoryTheory
namespace HookDescent.Diagram

-- Use the preorder category of the product, so its arrows are inequalities.
attribute [local instance 2000] Preorder.smallCategory

universe u
open HookDescent.Transport
variable {n : ℕ}

theorem isolated_family (hn : 3 ≤ n) {a : Label n → ℕ} (ha : Function.Injective a) :
    Isolated (family hn a) 2 := by
  constructor
  · intro i k
    change start (a i) k + 2 + 2 < start (a i) k + length n k
    linarith [long_length hn k]
  · intro i j h
    by_contra ne
    obtain ⟨k,hk⟩ := different n (ha.ne ne)
    have hle : start (a i) k ≤ start (a j) k := h k
    linarith [long_length hn k]

/-- No nonzero retract is 2-interleaved with zero. Rectangle distance is
at most 2 and hook distance is exactly n. -/
theorem unbounded_family (K : Type u) [Field K] (hn : 3 ≤ n) :
    NoShortSummand (sum K (rects (A hn))) 2 ∧
    NoShortSummand (sum K (rects (B hn))) 2 ∧
    Interleaved (sum K (rects (A hn))) (sum K (rects (B hn))) 2 ∧
    dI (sum K (rects (A hn))) (sum K (rects (B hn))) ≤ ENNReal.ofReal 2 ∧
    dI (sum K (hooks (A hn))) (sum K (hooks (B hn))) = ENNReal.ofReal (n : ℝ) := by
  refine ⟨no_short_of_isolated K (isolated_family hn left_inj),
    no_short_of_isolated K (isolated_family hn right_inj), sum_iff.mpr (rectangles K hn), ?_⟩
  rw [sum_distance, sum_distance]
  exact distances K hn

/-- After replacing right position zero by position three, the
rectangle distance is exactly 2. Every nonzero retract is still long. -/
theorem exact_unbounded_family (K : Type u) [Field K] (hn : 3 ≤ n) :
    NoShortSummand (sum K (rects (A hn))) 2 ∧
    NoShortSummand (sum K (rects (Exact.C hn))) 2 ∧
    Interleaved (sum K (rects (A hn))) (sum K (rects (Exact.C hn))) 2 ∧
    dI (sum K (rects (A hn))) (sum K (rects (Exact.C hn))) = ENNReal.ofReal 2 ∧
    dI (sum K (hooks (A hn))) (sum K (hooks (Exact.C hn))) = ENNReal.ofReal (n : ℝ) := by
  refine ⟨no_short_of_isolated K (isolated_family hn left_inj),
    no_short_of_isolated K (isolated_family hn (Exact.injective hn)),
    sum_iff.mpr (Exact.rectangles K hn), ?_⟩
  rw [sum_distance, sum_distance]
  exact Exact.distances K hn

theorem family_card (n : ℕ) : Fintype.card (Label n) = 3*n+1 := by
  simp only [Label, Fintype.card_sum, Fintype.card_fin]
  omega

end HookDescent.Diagram

end
