import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# The double cover, two copies, and the cone

The optimization part of the reduction from Min-UnCut to transport.
No combinatorial complexity or oracle hypothesis enters this file.
All sums in the transport objective count ordered pairs.
-/

noncomputable section

namespace TensorTDA.Transport
open Finset

universe u v

section Independent
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] [DecidableEq I]
variable {P : I → J → ℝ}

/-- The product measure with the given rows as marginals. -/
def weight (P : I → J → ℝ) (x : I → J) : ℝ := ∏ i, P i (x i)

theorem total_weight (rows : ∀ i, ∑ a, P i a = 1) :
    ∑ x, weight P x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [rows]

theorem independent_product (rows : ∀ i, ∑ a, P i a = 1)
    {i j : I} (hne : i ≠ j) (f g : J → ℝ) :
    ∑ x, weight P x * (f (x i) * g (x j)) =
      (∑ a, P i a * f a) * (∑ b, P j b * g b) := by
  let L (k : I) (a : J) := if k = i then f a else 1
  let R (k : I) (a : J) := if k = j then g a else 1
  have H (k : I) :
      ∑ a, P k a * (L k a * R k a) =
       (if k = i then ∑ a, P i a * f a else 1) *
       (if k = j then ∑ b, P j b * g b else 1) := by
    by_cases hi : k = i
    · subst k
      simp [L, R, hne]
    by_cases hj : k = j
    · subst k
      simp [L, R, hne.symm]
    simp [L, R, hi, hj, rows]
  calc
    _ = ∑ x : I → J, ∏ k, P k (x k) * (L k (x k) * R k (x k)) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [weight, prod_mul_distrib, L, R, Fintype.prod_ite_eq']
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : I => J)
        (fun k a => P k a * (L k a * R k a))]
      simp_rw [H]
      rw [prod_mul_distrib]
      simp

theorem independent_pair [DecidableEq J] (rows : ∀ i, ∑ a, P i a = 1)
    {i j : I} (hne : i ≠ j) (c : J → J → ℝ) :
    ∑ x, weight P x * c (x i) (x j) =
      ∑ a, ∑ b, P i a * P j b * c a b := by
  calc
    _ = ∑ a, ∑ x, weight P x * ((if x i = a then 1 else 0) * c a (x j)) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp [ite_mul]
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      rw [independent_product rows hne (fun z => if z = a then 1 else 0) (c a)]
      simp only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
      rw [Finset.mul_sum]
      simp only [mul_assoc]


/-- Finite expansion of the expectation on distinct indices. -/
theorem independent_sum [DecidableEq J] (rows : ∀ i, ∑ a, P i a = 1)
    (c : I → I → J → J → ℝ) (diag : ∀ i a b, c i i a b = 0) :
    ∑ x : I → J, weight P x * (∑ i, ∑ j, c i j (x i) (x j)) =
    ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * c i j a b := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [diag]
  exact independent_pair rows h (c i j)

theorem independent_tight [DecidableEq J] (pos : ∀ i a, 0 ≤ P i a)
    (rows : ∀ i, ∑ a, P i a = 1)
    (c : I → I → J → J → ℝ) (diag : ∀ i a b, c i i a b = 0)
    (r : ℝ) (hr : ∀ x : I → J, r ≤ ∑ i, ∑ j, c i j (x i) (x j))
    (he : (∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * c i j a b) = r)
    (x : I → J) (hx : ∀ i, 0 < P i (x i)) :
    ∑ i, ∑ j, c i j (x i) (x j) = r := by
  rw [← independent_sum rows c diag] at he
  have q0 : ∑ y : I → J, weight P y * ((∑ i, ∑ j, c i j (y i) (y j)) - r) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [he,← Finset.sum_mul, total_weight rows, one_mul,sub_self]
  have q1 : ∀ y : I → J, 0 ≤ weight P y * ((∑ i, ∑ j, c i j (y i) (y j)) - r) :=
    fun y => mul_nonneg (prod_nonneg (fun i _ => pos i (y i))) (sub_nonneg.mpr (hr y))
  have q2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => q1 y)).mp q0 x (mem_univ _)
  have q3 : 0 < weight P x := Finset.prod_pos (fun i _ => hx i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp q2).resolve_left q3.ne')

/-- A bound on every labelled assignment passes to arbitrary product rows.
The diagonal condition is necessary because repeated row variables are shared. -/
theorem independent_lower [DecidableEq J] (pos : ∀ i a, 0 ≤ P i a)
    (rows : ∀ i, ∑ a, P i a = 1)
    (c : I → I → J → J → ℝ) (diag : ∀ i a b, c i i a b = 0)
    (r : ℝ) (hr : ∀ x : I → J, r ≤ ∑ i, ∑ j, c i j (x i) (x j)) :
    r ≤ ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * c i j a b := by
  calc
    r = ∑ x, weight P x * r := by rw [← Finset.sum_mul, total_weight rows, one_mul]
    _ ≤ ∑ x : I → J, weight P x * (∑ i, ∑ j, c i j (x i) (x j)) := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x)
        (prod_nonneg fun i _ => pos i (x i))
    _ = _ := independent_sum rows c diag

end Independent


/-- A simple undirected graph in Boolean table form. -/
structure Graph (V : Type u) where
  edge : V → V → Bool
  symmetric : ∀ i j, edge i j = edge j i
  loopless : ∀ i, edge i i = false

/-- The apex is none. A core vertex is a layer and a vertex of the input graph. -/
abbrev Cone (V : Type u) := Option (Bool × V)

variable {V : Type u}

def mark (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem mark_true : mark true = 1 := rfl
@[simp] theorem mark_false : mark false = 0 := rfl

theorem mark_nonneg (b : Bool) : 0 ≤ mark b := by
  cases b <;> simp

theorem mark_le_one (b : Bool) : mark b ≤ 1 := by
  cases b <;> simp

/-- true asks for opposite layers (X), false for equal layers (Y). -/
def adj (G : Graph V) (cross : Bool) : Cone V → Cone V → Bool
  | none, none => false
  | none, some _ => true
  | some _, none => true
  | some (s,i), some (t,j) => G.edge i j && ((s ^^ t) == cross)

theorem adj_symm (G : Graph V) (cross : Bool) (i j : Cone V) :
    adj G cross i j = adj G cross j i := by
  rcases i with _|⟨s,i⟩ <;> rcases j with _|⟨t,j⟩
  · rfl
  · rfl
  · rfl
  cases s <;> cases t <;> simp [adj, G.symmetric i j]

@[simp] theorem adj_diag (G : Graph V) (cross : Bool) (i : Cone V) :
    adj G cross i i = false := by
  rcases i with _|⟨s,i⟩
  · rfl
  simp [adj, G.loopless]

def sameEdge (G : Graph V) (c : V → Bool) (i j : V) : ℝ :=
  mark (G.edge i j && (c i == c j))

section Counts
variable [Fintype V] [LinearOrder V]

/-- The unordered convention used in MinUncut.Output.uncut. -/
def uncut (G : Graph V) (c : V → Bool) : ℕ :=
  (Finset.univ.filter fun ij : V × V =>
    ij.1 < ij.2 ∧ G.edge ij.1 ij.2 = true ∧ c ij.1 = c ij.2).card

def best (G : Graph V) : ℕ :=
  (Finset.univ.image (uncut G)).min' (Finset.univ_nonempty.image _)

theorem best_le (G : Graph V) (c : V → Bool) : best G ≤ uncut G c := by
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))

theorem best_witness (G : Graph V) : ∃ c : V → Bool, uncut G c = best G := by
  have h : best G ∈ Finset.univ.image (uncut G) :=
    Finset.min'_mem _ _
  obtain ⟨c,_,e⟩ := Finset.mem_image.mp h
  exact ⟨c,e⟩

theorem ordered_uncut (G : Graph V) (c : V → Bool) :
    ∑ i, ∑ j, sameEdge G c i j = 2 * (uncut G c : ℝ) := by
  let h (i j : V) : ℝ :=
    if i < j ∧ G.edge i j = true ∧ c i = c j then 1 else 0
  have half : ∑ i, ∑ j, h i j = (uncut G c : ℝ) := by
    unfold h uncut
    rw [← Fintype.sum_prod_type' (fun i j : V =>
      if i < j ∧ G.edge i j = true ∧ c i = c j then (1 : ℝ) else 0)]
    exact Finset.sum_boole _ _
  have split (i j : V) : sameEdge G c i j = h i j + h j i := by
    rcases lt_trichotomy i j with h'|h'|h'
    · simp [h, sameEdge, mark, h', not_lt_of_ge h'.le]
    · subst j
      simp [h, sameEdge, G.loopless]
    · simp [h, sameEdge, mark, h', not_lt_of_ge h'.le, G.symmetric i j,
        eq_comm (a := c i) (b := c j)]
  simp_rw [split, Finset.sum_add_distrib]
  rw [half, sum_comm (f := fun i j => h j i), half]
  ring

end Counts

section Balanced

variable [Fintype V]

/-- Each row, not just the total count, has equal degree in the two cones. -/
theorem degree_eq (G : Graph V) (i : Cone V) :
    ∑ j, mark (adj G false i j) = ∑ j, mark (adj G true i j) := by
  rcases i with _|⟨s,i⟩
  · simp [Fintype.sum_option, adj]
  cases s <;> simp [Fintype.sum_option, Fintype.sum_prod_type, adj]

theorem total_eq (G : Graph V) :
    ∑ i, ∑ j, mark (adj G false i j) = ∑ i, ∑ j, mark (adj G true i j) :=
  Finset.sum_congr rfl fun i _ => degree_eq G i

/-- Every core vertex of X has at least n+1 non-neighbours, including itself. -/
theorem nonneighbors [DecidableEq V] (G : Graph V) (u : Bool × V) :
    (Fintype.card V : ℝ) + 1 ≤ ∑ j, (1 - mark (adj G true (some u) j)) := by
  rcases u with ⟨s,i⟩
  have h : (1 : ℝ) ≤ ∑ j, (1 - mark (G.edge i j)) := by
    simpa [G.loopless] using Finset.single_le_sum
      (f := fun j => (1 : ℝ) - mark (G.edge i j))
      (fun j _ => sub_nonneg.mpr (mark_le_one _)) (Finset.mem_univ i)
  simp at h
  cases s <;> simp [Fintype.sum_option, Fintype.sum_prod_type, adj]
  all_goals linarith

end Balanced


/-- Row and column sums are one. For a uniform coupling λ, these are P=Nλ. -/
structure Balanced {A : Type u} [Fintype A] (P : A → A → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ P i a
  row : ∀ i, ∑ a, P i a = 1
  col : ∀ a, ∑ i, P i a = 1

section Average
variable {A : Type u} [Fintype A]
variable {P : A → A → ℝ}

def avg (P : A → A → ℝ) (i j : A) (f : A → A → ℝ) :=
  ∑ a, ∑ b, P i a * P j b * f a b

theorem avg_add (i j : A) (f g : A → A → ℝ) :
    avg P i j (fun a b => f a b + g a b) = avg P i j f + avg P i j g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (i j : A) (f g : A → A → ℝ) :
    avg P i j (fun a b => f a b - g a b) = avg P i j f - avg P i j g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_smul (i j : A) (x : ℝ) (f : A → A → ℝ) :
    avg P i j (fun a b => x * f a b) = x * avg P i j f := by
  simp only [avg, Finset.mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem avg_mono (h : Balanced P) (i j : A) (f g : A → A → ℝ)
    (e : ∀ a b, f a b ≤ g a b) :
    avg P i j f ≤ avg P i j g := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  exact mul_le_mul_of_nonneg_left (e a b) (mul_nonneg (h.nonneg i a) (h.nonneg j b))

theorem avg_const (h : Balanced P) (i j : A) (x : ℝ) :
    avg P i j (fun _ _ => x) = x := by
  simp only [avg, ← Finset.sum_mul, ← Finset.mul_sum, h.row, mul_one, one_mul]

theorem avg_left (h : Balanced P) (i j : A) (f : A → ℝ) :
    avg P i j (fun a _ => f a) = ∑ a, P i a * f a := by
  simp only [avg, ← Finset.sum_mul, ← Finset.mul_sum, h.row, mul_one]

theorem avg_right (h : Balanced P) (i j : A) (f : A → ℝ) :
    avg P i j (fun _ b => f b) = ∑ b, P j b * f b := by
  simp only [avg, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, h.row, one_mul]

theorem avg_swap (i j : A) (f : A → A → ℝ) :
    avg P i j f = avg P j i (fun b a => f a b) := by
  unfold avg
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [mul_comm (P i a) (P j b)]

theorem avg_col (h : Balanced P) (i : A) (f : A → A → ℝ) :
    ∑ j, avg P i j f = ∑ a, P i a * ∑ b, f a b := by
  unfold avg
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, h.col, mul_one]

theorem avg_total (h : Balanced P) (f : A → A → ℝ) :
    ∑ i, ∑ j, avg P i j f = ∑ a, ∑ b, f a b := by
  simp_rw [avg_col h]
  rw [sum_comm]
  simp only [← Finset.sum_mul, h.col, one_mul]

/-- The transport objective before normalization by the square of the cardinality. -/
def raw (P : A → A → ℝ) (c : A → A → A → A → ℝ) := ∑ i, ∑ j, avg P i j (c i j)

end Average


def coneHit : Cone V → ℝ
  | none => 1
  | some _ => 0

def color : Cone V → Bool
  | none => false
  | some (b,_) => b

def nonadj (G : Graph V) (a b : Cone V) : ℝ :=
  1 - mark (adj G true a b)

def loss (G : Graph V) (i j a b : Cone V) : ℝ :=
  mark (adj G false i j) * nonadj G a b

def charged (G : Graph V) (i j : V) (a b : Cone V) : ℝ :=
  mark (G.edge i j) * nonadj G a b +
    mark (G.edge i j) * coneHit a + mark (G.edge i j) * coneHit b

@[simp] theorem charged_self (G : Graph V) (i : V) (a b : Cone V) :
    charged G i i a b = 0 := by simp [charged, G.loopless]

theorem vertex_charge (G : Graph V) (z : V → Cone V) (i j : V) :
    sameEdge G (fun v => color (z v)) i j ≤ charged G i j (z i) (z j) := by
  unfold sameEdge charged
  dsimp only
  rcases h : z i with _|⟨s,a⟩ <;> rcases h' : z j with _|⟨t,b⟩
  · cases G.edge i j <;> norm_num [nonadj, coneHit, color, adj]
  · cases G.edge i j <;> cases t <;> norm_num [nonadj, coneHit, color, adj]
  · cases G.edge i j <;> cases s <;> norm_num [nonadj, coneHit, color, adj]
  · cases G.edge i j <;> cases s <;> cases t <;>
      norm_num [nonadj, coneHit, color, adj, mark] <;> split <;> norm_num

section CoreCost
variable [Fintype V] [LinearOrder V]
variable {P : Cone V → Cone V → ℝ}

theorem charged_total (G : Graph V) (z : V → Cone V) :
    2 * (best G : ℝ) ≤ ∑ i, ∑ j, charged G i j (z i) (z j) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (best_le G (fun v => color (z v)))
  apply le_trans (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
  rw [← ordered_uncut]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => vertex_charge G z i j

omit [LinearOrder V] in
theorem coneHit_avg (P : Cone V → Cone V → ℝ) (i : Cone V) :
    ∑ a, P i a * coneHit a = P i none := by
  simp [Fintype.sum_option, coneHit]

omit [LinearOrder V] in
theorem charged_avg (G : Graph V) (h : Balanced P) (s : Bool) (i j : V) :
    avg P (some (s,i)) (some (s,j)) (charged G i j) =
      avg P (some (s,i)) (some (s,j)) (loss G (some (s,i)) (some (s,j))) +
        mark (G.edge i j) * P (some (s,i)) none + mark (G.edge i j) * P (some (s,j)) none := by
  unfold charged
  rw [avg_add, avg_add, avg_smul _ _ _ (fun a _ => coneHit a),
    avg_smul _ _ _ (fun _ b => coneHit b), avg_left h, avg_right h, coneHit_avg, coneHit_avg]
  cases s <;> simp [avg, loss, adj]

omit [LinearOrder V] in
theorem deg_bound (G : Graph V) (i : V) :
    ∑ j, mark (G.edge i j) ≤ (Fintype.card V : ℝ) - 1 := by
  have h : (1 : ℝ) ≤ ∑ j, (1 - mark (G.edge i j)) := by
    simpa [G.loopless] using Finset.single_le_sum
      (f := fun j => (1 : ℝ) - mark (G.edge i j))
      (fun j _ => sub_nonneg.mpr (mark_le_one _)) (Finset.mem_univ i)
  simp at h
  linarith

omit [LinearOrder V] in
theorem charged_bound (G : Graph V) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, ∑ j, mark (G.edge i j) * w i ≤
      ((Fintype.card V : ℝ) - 1) * ∑ i, w i := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (deg_bound G i) (hw i)

theorem layer_bound (G : Graph V) (h : Balanced P) (s : Bool) :
    2 * (best G : ℝ) ≤
      (∑ i, ∑ j, avg P (some (s,i)) (some (s,j)) (loss G (some (s,i)) (some (s,j)))) +
        2 * ((Fintype.card V : ℝ) - 1) * ∑ i, P (some (s,i)) none := by
  have hi := independent_lower (P := fun i => P (some (s,i)))
    (fun i a => h.nonneg _ a) (fun i => h.row _) (charged G)
    (charged_self G) _ (charged_total G)
  change 2 * (best G : ℝ) ≤ ∑ i, ∑ j, avg P (some (s,i)) (some (s,j)) (charged G i j) at hi
  simp_rw [charged_avg G h, Finset.sum_add_distrib] at hi
  have he : (∑ i, ∑ j, mark (G.edge i j) * P (some (s,j)) none) =
      ∑ i, ∑ j, mark (G.edge i j) * P (some (s,i)) none := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [G.symmetric]
  rw [he] at hi
  have hb := charged_bound G (fun i => P (some (s,i)) none) (fun _ => h.nonneg _ _)
  linarith only [hi,hb]

end CoreCost


section ConeCost
variable [Fintype V] {P : Cone V → Cone V → ℝ}

def leak (P : Cone V → Cone V → ℝ) : ℝ := ∑ u, P (some u) none

theorem leak_eq (h : Balanced P) : leak P = 1 - P none none := by
  have hc := h.col none
  rw [Fintype.sum_option] at hc
  unfold leak
  linarith

theorem leak_row (h : Balanced P) : leak P = ∑ u, P none (some u) := by
  have hr := h.row none
  rw [Fintype.sum_option] at hr
  rw [leak_eq h]
  linarith

omit [Fintype V] in
theorem nonadj_nonneg (G : Graph V) (a b : Cone V) : 0 ≤ nonadj G a b :=
  sub_nonneg.mpr (mark_le_one _)

theorem unit_bound (h : Balanced P) (i a : Cone V) : P i a ≤ 1 := by
  rw [← h.row i]
  exact Finset.single_le_sum (f := P i) (fun _ _ => h.nonneg _ _) (Finset.mem_univ a)

/-- Expected number of missed star edges, conditional on the image of the apex. -/
def residual (G : Graph V) (P : Cone V → Cone V → ℝ) (a : Cone V) : ℝ :=
  (∑ b, nonadj G a b) - ∑ b, P none b * nonadj G a b

theorem residual_nonneg (G : Graph V) (h : Balanced P) (a : Cone V) :
    0 ≤ residual G P a := by
  unfold residual
  apply sub_nonneg.mpr
  refine Finset.sum_le_sum fun b _ => ?_
  exact mul_le_of_le_one_left (nonadj_nonneg G a b) (unit_bound h _ _)

theorem residual_core [DecidableEq V] (G : Graph V) (h : Balanced P) (u : Bool × V) :
    (Fintype.card V : ℝ) ≤ residual G P (some u) := by
  have ha : ∑ b, P none b * nonadj G (some u) b ≤ 1 := by
    rw [← h.row none]
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_of_le_one_right (h.nonneg _ _) (sub_le_self _ (mark_nonneg _))
  have hb := nonneighbors G u
  change (Fintype.card V : ℝ) + 1 ≤ ∑ b, nonadj G (some u) b at hb
  unfold residual
  linarith only [ha,hb]

theorem star_eq (G : Graph V) (h : Balanced P) :
    ∑ u, avg P none (some u) (nonadj G) = ∑ a, P none a * residual G P a := by
  have hc := avg_col h none (nonadj G)
  rw [Fintype.sum_option] at hc
  unfold residual
  simp only [mul_sub, Finset.sum_sub_distrib]
  have he : avg P none none (nonadj G) =
      ∑ a, P none a * ∑ b, P none b * nonadj G a b := by
    simp only [avg, Finset.mul_sum, mul_assoc]
  rw [he] at hc
  linarith only [hc]

theorem star_bound [DecidableEq V] (G : Graph V) (h : Balanced P) :
    (Fintype.card V : ℝ) * leak P ≤ ∑ u, avg P none (some u) (nonadj G) := by
  rw [star_eq G h, leak_row h, Fintype.sum_option, Finset.mul_sum]
  refine le_add_of_nonneg_of_le (mul_nonneg (h.nonneg _ _) (residual_nonneg G h _))
    (sum_le_sum fun u _ => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (residual_core G h u) (h.nonneg _ _)

theorem loss_swap (G : Graph V) (P : Cone V → Cone V → ℝ) (i j : Cone V) :
    avg P i j (loss G i j) = avg P j i (loss G j i) := by
  rw [avg_swap]
  apply congrArg
  funext a b
  simp only [loss, nonadj, adj_symm G false i j, adj_symm G true b a]

theorem loss_apex (G : Graph V) (P : Cone V → Cone V → ℝ) (u : Bool × V) :
    avg P none (some u) (loss G none (some u)) =
      avg P none (some u) (nonadj G) := by
  simp [avg, loss, adj]

theorem loss_zero (G : Graph V) (P : Cone V → Cone V → ℝ) (i j : Cone V)
    (h : adj G false i j = false) : avg P i j (loss G i j) = 0 := by
  simp [avg, loss, h]

theorem total_loss (G : Graph V) (P : Cone V → Cone V → ℝ) :
    raw P (loss G) =
      2 * (∑ u, avg P none (some u) (nonadj G)) +
      (∑ i, ∑ j, avg P (some (true,i)) (some (true,j))
        (loss G (some (true,i)) (some (true,j)))) +
      (∑ i, ∑ j, avg P (some (false,i)) (some (false,j))
        (loss G (some (false,i)) (some (false,j)))) := by
  have e1 (i j : V) :
      avg P (some (true,i)) (some (false,j)) (loss G (some (true,i)) (some (false,j))) = 0 :=
    loss_zero G P _ _ (by simp [adj])
  have e2 (i j : V) :
      avg P (some (false,i)) (some (true,j)) (loss G (some (false,i)) (some (true,j))) = 0 :=
    loss_zero G P _ _ (by simp [adj])
  have e0 := loss_zero G P none none rfl
  have es (u : Bool × V) :
      avg P (some u) none (loss G (some u) none) = avg P none (some u) (nonadj G) :=
    (loss_swap G P _ _).trans (loss_apex G P _)
  simp only [raw, Fintype.sum_option, e0, es, loss_apex, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Fintype.sum_bool, e1, e2, Finset.sum_const_zero, zero_add, add_zero]
  ring

theorem loss_bound [LinearOrder V] (G : Graph V) (h : Balanced P) :
    4 * (best G : ℝ) + 2 * leak P ≤ raw P (loss G) := by
  rw [total_loss]
  have hs := star_bound G h
  have ht := layer_bound G h true
  have hf := layer_bound G h false
  simp only [leak, Fintype.sum_prod_type, Fintype.sum_bool] at hs ⊢
  linarith only [hs,ht,hf]

end ConeCost


section TransportCost
variable [DecidableEq V]

/-- Base L = 1 gives the cone graph distance. The stretched version puts its
two off-diagonal values at L and L+1, and still has the same optimal cost. -/
def dist (G : Graph V) (cross : Bool) (L : ℝ) (i j : Cone V) : ℝ :=
  if adj G cross i j then L else if i = j then 0 else L+1

def discrepancy (G : Graph V) (L p : ℝ) (i j a b : Cone V) : ℝ :=
  |dist G false L i j - dist G true L a b| ^ p

@[simp] theorem dist_self (G : Graph V) (c : Bool) (L : ℝ) (i : Cone V) :
    dist G c L i i = 0 := by simp [dist]

theorem dist_symm (G : Graph V) (c : Bool) (L : ℝ) (i j : Cone V) :
    dist G c L i j = dist G c L j i := by
  simp only [dist, adj_symm G c i j, eq_comm (a := i) (b := j)]

theorem dist_ge (G : Graph V) (c : Bool) {L : ℝ} (i j : Cone V) (hne : i ≠ j) :
    L ≤ dist G c L i j := by
  unfold dist
  rw [if_neg hne]
  split <;> linarith

theorem dist_nonneg (G : Graph V) (c : Bool) {L : ℝ} (hL : 1 ≤ L) (i j : Cone V) :
    0 ≤ dist G c L i j := by
  by_cases he : i = j
  · subst j
    simp
  exact le_trans (le_trans zero_le_one hL) (dist_ge G c _ _ he)

theorem dist_triangle (G : Graph V) (c : Bool) {L : ℝ} (hL : 1 ≤ L) (i j a : Cone V) :
    dist G c L i a ≤ dist G c L i j + dist G c L j a := by
  by_cases h1 : i = j
  · subst j
    simp
  by_cases h2 : j = a
  · subst a
    simp
  have hi : dist G c L i a ≤ L + 1 := by
    unfold dist
    split_ifs <;> linarith
  linarith only [hi,hL,dist_ge G c (L := L) i j h1,dist_ge G c (L := L) j a h2]

theorem adj_other_gap (G : Graph V) (c : Bool) {L : ℝ} (hL : 1 ≤ L)
    (i j : Cone V) (he : adj G c i j = false) : 1 ≤ |L - dist G c L i j| := by
  simp only [dist, he, Bool.false_eq_true, ↓reduceIte]
  by_cases h : i = j
  · rw [if_pos h, sub_zero]
    exact le_trans hL (le_abs_self _)
  rw [if_neg h]
  have he' : L - (L + 1) = -1 := by ring
  rw [he']
  norm_num

theorem cost_charge (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p)
    (i j a b : Cone V) :
    2 * loss G i j a b ≤
     discrepancy G L p i j a b + mark (adj G false i j) - mark (adj G true a b) := by
  have hn : 0 ≤ discrepancy G L p i j a b := Real.rpow_nonneg (abs_nonneg _) _
  unfold loss nonadj
  cases hyv : adj G false i j <;> cases hxv : adj G true a b
  · simp [hn]
  · have hh := Real.one_le_rpow (adj_other_gap G false hL i j hyv) hp
    have he : dist G true L a b = L := by simp [dist,hxv]
    unfold discrepancy
    rw [he,abs_sub_comm]
    simp only [mark_false,mark_true]
    linarith only [hh]
  · have hh := Real.one_le_rpow (adj_other_gap G true hL a b hxv) hp
    have he : dist G false L i j = L := by simp [dist,hyv]
    unfold discrepancy
    rw [he]
    simp only [mark_false,mark_true]
    linarith only [hh]
  · simp [hn]

end TransportCost

section Lower
variable [Fintype V] [LinearOrder V] {P : Cone V → Cone V → ℝ}

/-- An arbitrary doubly stochastic matrix incurs the same lower bound as
permutations. Any mass of the apex sent to the core increases the bound. -/
theorem lower_bound (G : Graph V) (h : Balanced P)
    {L p : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p) :
    8 * (best G : ℝ) + 4 * leak P ≤ raw P (discrepancy G L p) := by
  let X := fun a b => mark (adj G true a b)
  have ha (i j : Cone V) :
      2 * avg P i j (loss G i j) ≤
        avg P i j (discrepancy G L p i j) + mark (adj G false i j) - avg P i j X := by
    have h1 := avg_mono h i j (fun a b => 2 * loss G i j a b)
      (fun a b => discrepancy G L p i j a b + mark (adj G false i j) - X a b)
      (cost_charge G hL hp i j)
    rw [avg_smul,avg_sub,avg_add,avg_const h] at h1
    exact h1
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha i j))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hb
  rw [avg_total h X, total_eq G] at hb
  unfold X at hb
  have hc := loss_bound G h
  unfold raw at hc ⊢
  linarith only [hb,hc]

end Lower


/-- Flip the two layers over the vertices whose assigned colour is true. -/
def twist (c : V → Bool) : Cone V → Cone V
  | none => none
  | some (s,i) => some (s ^^ c i,i)

theorem twist_twice (c : V → Bool) : Function.Involutive (twist c) := by
  intro u
  rcases u with _|⟨s,i⟩
  · rfl
  cases h : c i <;> cases s <;> simp [twist,h]

def twistEquiv (c : V → Bool) : Equiv.Perm (Cone V) where
  toFun := twist c
  invFun := twist c
  left_inv := twist_twice c
  right_inv := twist_twice c

section Upper
variable [DecidableEq V]

theorem twist_pair (G : Graph V) (c : V → Bool) {L p : ℝ} (hp : p ≠ 0)
    (s t : Bool) (i j : V) :
    discrepancy G L p (some (s,i)) (some (t,j)) (twist c (some (s,i)))
      (twist c (some (t,j))) = sameEdge G c i j := by
  have same : (twist c (some (s,i)) = twist c (some (t,j))) ↔
      some (s,i) = some (t,j) := (twist_twice c).injective.eq_iff
  by_cases he : some (s,i) = some (t,j)
  · rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl,rfl⟩
    simp [discrepancy, sameEdge, G.loopless, Real.zero_rpow hp]
  have hne := mt same.mp he
  have minus : L - (L+1) = -1 := by ring
  have plus : L+1 - L = 1 := by ring
  unfold discrepancy dist sameEdge
  rw [if_neg he,if_neg hne]
  cases s <;> cases t <;> cases h₁ : c i <;> cases h₂ : c j <;> cases h₃ : G.edge i j <;>
    simp [twist, adj, h₁, h₂, h₃, Real.zero_rpow hp, minus, plus]

theorem twist_apex_left (G : Graph V) (c : V → Bool) {L p : ℝ} (hp : p ≠ 0)
    (i : Cone V) :
    discrepancy G L p none i (twist c none) (twist c i) = 0 := by
  rcases i with _|⟨s,i⟩ <;> simp [discrepancy, dist, twist, adj, Real.zero_rpow hp]

theorem twist_apex_right (G : Graph V) (c : V → Bool) {L p : ℝ} (hp : p ≠ 0)
    (i : Cone V) :
    discrepancy G L p i none (twist c i) (twist c none) = 0 := by
  unfold discrepancy
  rw [dist_symm G false L i none, dist_symm G true L (twist c i) (twist c none)]
  exact twist_apex_left G c hp i

end Upper

section Perm
variable {A : Type u} [DecidableEq A]

def matrixOf (e : Equiv.Perm A) (i a : A) : ℝ := if e i = a then 1 else 0

variable [Fintype A]

theorem matrix_balanced (e : Equiv.Perm A) : Balanced (matrixOf e) where
  nonneg i a := by unfold matrixOf; split <;> simp
  row i := by simp [matrixOf]
  col a := by simp [matrixOf, e.apply_eq_iff_eq_symm_apply]

theorem matrix_raw (e : Equiv.Perm A) (f : A → A → A → A → ℝ) :
    raw (matrixOf e) f = ∑ i, ∑ j, f i j (e i) (e j) := by
  unfold raw avg
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [matrixOf, ite_mul, mul_ite ]

end Perm

section Optimum
variable [Fintype V] [LinearOrder V]

/-- Each monochromatic unordered edge causes exactly eight unit charges.
All other pairs have cost zero. -/
theorem twist_cost (G : Graph V) (c : V → Bool) {L p : ℝ} (hp : p ≠ 0) :
    raw (matrixOf (twistEquiv c)) (discrepancy G L p) = 8 * (uncut G c : ℝ) := by
  rw [matrix_raw]
  change (∑ i, ∑ j, discrepancy G L p i j (twist c i) (twist c j)) = _
  simp only [Fintype.sum_option, twist_apex_left G c hp, twist_apex_right G c hp,
    Fintype.sum_prod_type, Fintype.sum_bool, twist_pair G c hp, Finset.sum_const_zero,
    zero_add, Finset.sum_add_distrib, ordered_uncut]
  ring

theorem exact_min (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    IsLeast {y : ℝ | ∃ P : Cone V → Cone V → ℝ, Balanced P ∧
       raw P (discrepancy G L p) = y} (8 * (best G : ℝ)) := by
  constructor
  · obtain ⟨c,hc⟩ := best_witness G
    refine ⟨_,matrix_balanced (twistEquiv c),?_⟩
    rw [twist_cost G c hp.ne',hc]
  · rintro y ⟨P,hP,rfl⟩
    have h0 : 0 ≤ leak P := Finset.sum_nonneg (fun _ _ => hP.nonneg _ _)
    linarith only [h0,lower_bound G hP hL hp.le]

theorem exact_permutation (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    IsLeast {y : ℝ | ∃ e : Equiv.Perm (Cone V),
       (∑ i, ∑ j, discrepancy G L p i j (e i) (e j)) = y} (8 * (best G : ℝ)) := by
  constructor
  · obtain ⟨c,hc⟩ := best_witness G
    refine ⟨twistEquiv c,?_⟩
    rw [← matrix_raw,twist_cost G c hp.ne',hc]
  · rintro y ⟨e,rfl⟩
    exact (exact_min G hL hp).2 ⟨_, matrix_balanced e, matrix_raw _ _⟩

theorem apex_fixed (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p)
    {P : Cone V → Cone V → ℝ} (hP : Balanced P)
    (he : raw P (discrepancy G L p) = 8 * (best G : ℝ)) : P none none = 1 := by
  have hh := lower_bound G hP hL hp
  rw [leak_eq hP, he] at hh
  linarith only [hh,unit_bound hP none none]

end Optimum


section Normalize
variable {A : Type u} [Fintype A]

/-- A coupling of the two uniform probability measures. -/
structure Uniform (Q : A → A → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ Q i a
  row : ∀ i, ∑ a, Q i a = (Fintype.card A : ℝ)⁻¹
  col : ∀ a, ∑ i, Q i a = (Fintype.card A : ℝ)⁻¹

theorem rescale_raw (P : A → A → ℝ) (c : A → A → A → A → ℝ) (d : ℝ) :
    raw (fun i a => d * P i a) c = d^2 * raw P c := by
  simp only [raw, avg, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem uniform_of_balanced {P : A → A → ℝ} (h : Balanced P) :
    Uniform (fun i a => (Fintype.card A : ℝ)⁻¹ * P i a) where
  nonneg i a := mul_nonneg (by positivity) (h.nonneg i a)
  row i := by simp only [← Finset.mul_sum, h.row, mul_one]
  col a := by simp only [← Finset.mul_sum, h.col, mul_one]

theorem balanced_of_uniform [Nonempty A] {Q : A → A → ℝ} (h : Uniform Q) :
    Balanced (fun i a => (Fintype.card A : ℝ) * Q i a) where
  nonneg i a := mul_nonneg (by positivity) (h.nonneg i a)
  row i := by
    rw [← Finset.mul_sum, h.row]
    exact mul_inv_cancel₀ (by positivity)
  col a := by
    rw [← Finset.mul_sum, h.col]
    exact mul_inv_cancel₀ (by positivity)

end Normalize

section Normalized
variable [Fintype V] [LinearOrder V]

/-- Taking the p-th root and scaling by one half, with uniform marginals. -/
def gwObjective (G : Graph V) (L p : ℝ) (Q : Cone V → Cone V → ℝ) : ℝ :=
  (raw Q (discrepancy G L p)) ^ p⁻¹ / 2

def gw (G : Graph V) (L p : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ Q : Cone V → Cone V → ℝ, Uniform Q ∧ gwObjective G L p Q = y}

theorem normalized_min (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    IsLeast {y : ℝ | ∃ Q : Cone V → Cone V → ℝ, Uniform Q ∧
                   raw Q (discrepancy G L p) = y}
      (8 * (best G : ℝ) / (Fintype.card (Cone V) : ℝ)^2) := by
  constructor
  · obtain ⟨P,hP,hcost⟩ := (exact_min G hL hp).1
    refine ⟨_,uniform_of_balanced hP,?_⟩
    rw [rescale_raw,hcost,inv_pow,div_eq_mul_inv,mul_comm]
  · rintro y ⟨Q,hQ,rfl⟩
    have hw := (exact_min G hL hp).2
      (show raw (fun i a => (Fintype.card (Cone V) : ℝ) * Q i a) (discrepancy G L p) ∈
        {y : ℝ | ∃ P : Cone V → Cone V → ℝ, Balanced P ∧ raw P (discrepancy G L p) = y}
        from ⟨_,balanced_of_uniform hQ,rfl⟩)
    rw [rescale_raw,mul_comm ((Fintype.card (Cone V) : ℝ)^2)] at hw
    exact (div_le_iff₀ (by positivity)).mpr hw

theorem gw_min (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    IsLeast {y : ℝ | ∃ Q : Cone V → Cone V → ℝ, Uniform Q ∧ gwObjective G L p Q = y}
      ((8 * (best G : ℝ) / (Fintype.card (Cone V) : ℝ)^2) ^ p⁻¹ / 2) := by
  have hm := normalized_min G hL hp
  constructor
  · obtain ⟨Q,hQ,hcost⟩ := hm.1
    exact ⟨Q,hQ,by rw [gwObjective,hcost]⟩
  · rintro y ⟨Q,hQ,rfl⟩
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.rpow_le_rpow (by positivity) (hm.2 ⟨Q,hQ,rfl⟩) (inv_nonneg.mpr hp.le)

theorem gw_eq (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    gw G L p = (8 * (best G : ℝ) / (Fintype.card (Cone V) : ℝ)^2) ^ p⁻¹ / 2 :=
  (gw_min G hL hp).csInf_eq

/-- Exact formula for all positive finite real exponents. Standard GW uses p ≥ 1. -/
theorem gw_power (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    (Fintype.card (Cone V) : ℝ)^2 * (2 * gw G L p) ^ p = 8 * (best G : ℝ) := by
  rw [gw_eq G hL hp, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_inv_rpow (by positivity) hp.ne', mul_div_cancel₀ _ (by positivity)]

theorem gw_nonneg (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    0 ≤ gw G L p := by
  rw [gw_eq G hL hp]
  positivity

theorem gw_attained_by_twist (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    ∃ c : V → Bool, uncut G c = best G ∧
      gwObjective G L p (fun i a =>
         (Fintype.card (Cone V) : ℝ)⁻¹ * matrixOf (twistEquiv c) i a) = gw G L p := by
  obtain ⟨c,hc⟩ := best_witness G
  refine ⟨c,hc,?_⟩
  rw [gwObjective, rescale_raw, twist_cost G c hp.ne', hc, gw_eq G hL hp, inv_pow,
      div_eq_mul_inv (8 * (best G : ℝ)), mul_comm (((Fintype.card (Cone V) : ℝ)^2)⁻¹)]

end Normalized


section Gap
variable [Fintype V] [LinearOrder V]

/-- The scaled score used for separating the two promise cases. -/
def score (V : Type u) [Fintype V] (p z : ℝ) :=
  (Fintype.card (Cone V) : ℝ)^2 * (2*z)^p

theorem score_scale (V : Type u) [Fintype V] {p z A w : ℝ}
    (hp : 0 < p) (hz : 0 ≤ z) (hA : 1 ≤ A) (hw : 0 ≤ w) (h : z ≤ A*w) :
    score V p z ≤ A^p * score V p w := by
  have hm : 2*z ≤ A*(2*w) := by linarith only [h]
  unfold score
  rw [mul_left_comm (A^p)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← Real.mul_rpow (by linarith : 0 ≤ A) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hm hp.le

/-- Real threshold separation. Runtime, output representation and upstream
hardness are external to this mathematical implication. -/
theorem gap_separation (G : Graph V) {p A L z : ℝ} {K k : ℕ}
    (hL : 1 ≤ L) (hp : 0 < p) (hA : 1 ≤ A) (hK : (A^p)^2 ≤ (K : ℝ))
    (hz : 0 ≤ z) (lo : gw G L p ≤ A*z) (hi : z ≤ A*gw G L p)
    (promise : best G ≤ k ∨ K*k < best G) :
    score V p z ≤ A^p * (8*(k : ℝ)) ↔ best G ≤ k := by
  have hw := gw_nonneg G hL hp
  have hf : score V p (gw G L p) = 8 * (best G : ℝ) := gw_power G hL hp
  have hAp : 0 ≤ A^p := Real.rpow_nonneg (by linarith) _
  constructor
  · intro htest
    rcases promise with h | h
    · exact h
    have ht : (K : ℝ) * (k : ℝ) < (best G : ℝ) := by exact_mod_cast h
    have hc : 8 * (best G : ℝ) ≤ 8 * ((K : ℝ) * (k : ℝ)) := by
      calc
        _ = score V p (gw G L p) := hf.symm
        _ ≤ A^p * score V p z := score_scale V hp hw hA hz lo
        _ ≤ A^p * (A^p * (8 * (k : ℝ))) := mul_le_mul_of_nonneg_left htest hAp
        _ = (A^p)^2 * (8 * (k : ℝ)) := by ring
        _ ≤ (K : ℝ) * (8 * (k : ℝ)) := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = _ := by ring
    linarith only [ht,hc]
  · intro h
    apply le_trans (score_scale V hp hz hA hw hi)
    rw [hf]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) hAp

end Gap


section Exact
variable [Fintype V] [LinearOrder V] {P : Cone V → Cone V → ℝ}

/-- The discrepancy remaining after the adjacency lower bound. -/
def slack (G : Graph V) (L p : ℝ) (i j a b : Cone V) :=
  discrepancy G L p i j a b + mark (adj G false i j) - mark (adj G true a b) -
    2 * loss G i j a b

theorem raw_slack (G : Graph V) (h : Balanced P) (L p : ℝ) :
    raw P (slack G L p) = raw P (discrepancy G L p) - 2 * raw P (loss G) := by
  let X := fun a b => mark (adj G true a b)
  have ha (i j : Cone V) :
      avg P i j (slack G L p i j) =
        avg P i j (discrepancy G L p i j) + mark (adj G false i j) -
          avg P i j X - 2 * avg P i j (loss G i j) := by
    unfold slack
    rw [avg_sub,avg_sub,avg_add,avg_const h,avg_smul]
  unfold raw
  simp_rw [ha, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [avg_total h X, total_eq G]
  unfold X
  ring

theorem raw_of_nonneg {A : Type v} [Fintype A] {Q : A → A → ℝ} (hQ : Balanced Q)
    (f : A → A → A → A → ℝ) (hf : ∀ i j a b, 0 ≤ f i j a b) : 0 ≤ raw Q f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hQ.nonneg i a) (hQ.nonneg j b)) (hf i j a b)

theorem raw_zero_support {A : Type v} [Fintype A] {Q : A → A → ℝ} (hQ : Balanced Q)
    (f : A → A → A → A → ℝ) (hf : ∀ i j a b, 0 ≤ f i j a b) (he : raw Q f = 0)
    {i j a b : A} (hi : 0 < Q i a) (hj : 0 < Q j b) : f i j a b = 0 := by
  have ht (u v x y : A) : 0 ≤ Q u x * Q v y * f u v x y :=
    mul_nonneg (mul_nonneg (hQ.nonneg u x) (hQ.nonneg v y)) (hf u v x y)
  have hs (u v x : A) := Finset.sum_nonneg (s := Finset.univ) (fun y _ => ht u v x y)
  have hr (u v : A) := Finset.sum_nonneg (s := Finset.univ) (fun x _ => hs u v x)
  have hu (u : A) := Finset.sum_nonneg (s := Finset.univ) (fun v _ => hr u v)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hu u)).mp he i (mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hr i v)).mp h1 j (mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hs i j x)).mp h2 a (mem_univ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => ht i j a y)).mp h3 b (mem_univ _)
  exact (mul_eq_zero.mp h4).resolve_left (mul_pos hi hj).ne'

theorem tight (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (h : Balanced P) (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ)) :
    raw P (loss G) = 4 * (best G : ℝ) ∧ raw P (slack G L p) = 0 := by
  have h0 : 0 ≤ leak P := Finset.sum_nonneg (fun _ _ => h.nonneg _ _)
  have hh := raw_of_nonneg h (slack G L p)
    (fun i j a b => sub_nonneg.mpr (cost_charge G hL hp.le i j a b))
  have hm := loss_bound G h
  have hr := raw_slack G h L p
  constructor <;> linarith only [h0,hh,hm,hr,opt]

theorem optimal_support (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (h : Balanced P) (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    {i j a b : Cone V} (hi : 0 < P i a) (hj : 0 < P j b) :
    slack G L p i j a b = 0 :=
  raw_zero_support h (slack G L p)
    (fun i j a b => sub_nonneg.mpr (cost_charge G hL hp.le i j a b))
    (tight G hL hp h opt).2 hi hj

theorem common_column (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (h : Balanced P) (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    {i j a : Cone V} (hi : 0 < P i a) (hj : 0 < P j a) (hne : i ≠ j) :
    adj G false i j = true := by
  have hs := optimal_support G hL hp h opt hi hj
  cases he : adj G false i j
  · have hd := dist_ge G false (L := L) i j hne
    have hh : 0 < |dist G false L i j| ^ p :=
      Real.rpow_pos_of_pos (abs_pos.mpr (by linarith : 0 < dist G false L i j).ne') _
    simp [slack, discrepancy, loss, he] at hs
    exact False.elim (hh.ne' hs)
  · rfl

theorem common_row (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (h : Balanced P) (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    {i a b : Cone V} (ha : 0 < P i a) (hb : 0 < P i b) (hne : a ≠ b) :
    adj G true a b = true := by
  have hs := optimal_support G hL hp h opt ha hb
  cases he : adj G true a b
  · have hd := dist_ge G true (L := L) a b hne
    have hh : 0 < |dist G true L a b| ^ p :=
      Real.rpow_pos_of_pos (abs_pos.mpr (by linarith : 0 < dist G true L a b).ne') _
    simp [slack, discrepancy, loss, he] at hs
    exact False.elim (hh.ne' hs)
  · rfl

end Exact


section Support
variable [Fintype V] [LinearOrder V] {P : Cone V → Cone V → ℝ}

omit [LinearOrder V] in
theorem apex_column_zero (h : Balanced P) (ho : P none none = 1) (u : Bool × V) :
    P (some u) none = 0 := by
  have h0 := leak_eq h
  rw [ho,sub_self] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun w => P (some w) none) (fun _ _ => h.nonneg _ _)).mp h0 u (mem_univ _)

omit [LinearOrder V] in
theorem apex_row_zero (h : Balanced P) (ho : P none none = 1) (u : Bool × V) :
    P none (some u) = 0 := by
  have h0 := leak_eq h
  rw [ho,sub_self, leak_row h] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun w => P none (some w)) (fun _ _ => h.nonneg _ _)).mp h0 u (mem_univ _)

def layerLoss (G : Graph V) (P : Cone V → Cone V → ℝ) (s : Bool) : ℝ :=
  ∑ i, ∑ j, avg P (some (s,i)) (some (s,j)) (loss G (some (s,i)) (some (s,j)))

theorem exact_layer (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (h : Balanced P) (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    (s : Bool) : layerLoss G P s = 2 * (best G : ℝ) := by
  have ho := apex_fixed G hL hp.le h opt
  have h0 := leak_eq h
  rw [ho,sub_self] at h0
  have hb (b : Bool) : 2 * (best G : ℝ) ≤ layerLoss G P b := by
    simpa only [layerLoss,apex_column_zero h ho,Finset.sum_const_zero,mul_zero,add_zero]
      using layer_bound G h b
  have ht := (tight G hL hp h opt).1
  rw [total_loss] at ht
  have hs := star_bound G h
  rw [h0,mul_zero] at hs
  have ht' := hb true
  have hf' := hb false
  unfold layerLoss at ht' hf' ⊢
  cases s <;> linarith only [hs,ht,ht',hf']

/-- Every independent choice from the positive support of the rows of a
single layer has an optimal binary colouring, not just the average choice. -/
theorem supported_uncut (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (h : Balanced P) (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    (s : Bool) (z : V → Cone V) (hz : ∀ i, 0 < P (some (s,i)) (z i)) :
    ∑ i, ∑ j, sameEdge G (fun v => color (z v)) i j = 2 * (best G : ℝ) := by
  have ho := apex_fixed G hL hp.le h opt
  have he : ∑ i, ∑ j, avg P (some (s,i)) (some (s,j)) (charged G i j) =
      2 * (best G : ℝ) := by
    simp_rw [charged_avg G h, apex_column_zero h ho, mul_zero, add_zero]
    exact exact_layer G hL hp h opt s
  have hch := independent_tight (P := fun i => P (some (s,i)))
    (fun i a => h.nonneg _ a) (fun i => h.row _) (charged G)
    (charged_self G) _ (charged_total G) he z hz
  apply le_antisymm
  · rw [← hch]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => vertex_charge G z i j
  · rw [ordered_uncut]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best_le G _)) (by norm_num)

end Support


section Difference

variable [Fintype V] [LinearOrder V]

def force (z : V → Cone V) (i j : V) (a b : Cone V) (v : V) : Cone V :=
  if v = i then a else if v = j then b else z v

def fixedCost (G : Graph V) (z : V → Cone V) (i j : V) (a b : Cone V) (x y : V) :=
  sameEdge G (fun v => color (force z i j a b v)) x y

omit [Fintype V] in
theorem mixed_term (G : Graph V) (z : V → Cone V)
    {i j : V} (he : G.edge i j = true) {a b d : Cone V}
    (hab : color a ≠ color b) (had : color a ≠ color d) (x y : V) :
    fixedCost G z i j a a x y + fixedCost G z i j b d x y -
      fixedCost G z i j a d x y - fixedCost G z i j b a x y =
    (if x = i then if y = j then 2 else 0 else 0) +
    (if x = j then if y = i then 2 else 0 else 0) := by
  have hij : i ≠ j := by
    intro e
    subst j
    simp [G.loopless] at he
  have hji : G.edge j i = true := (G.symmetric j i).trans he
  have hbd : color b = color d := by
    cases h1 : color a <;> cases h2 : color b <;> cases h3 : color d <;>
      simp_all
  by_cases hx : x = i
  · subst x
    by_cases hy : y = j
    · subst y
      norm_num [fixedCost, sameEdge, force, hij, hij.symm, mark, he, hab, hab.symm, ← hbd]
    simp [fixedCost, sameEdge, force, hij, hy]
  by_cases hx' : x = j
  · subst x
    by_cases hy : y = i
    · subst y
      norm_num [fixedCost, sameEdge, force, hij, hij.symm, mark, hji, hab, hab.symm, ← hbd]
    simp [fixedCost, sameEdge, force, hij.symm, hy]
  simp [fixedCost, sameEdge, force, hx, hx']
  split_ifs <;> ring

theorem mixed_total (G : Graph V) (z : V → Cone V)
    {i j : V} (he : G.edge i j = true) {a b d : Cone V}
    (hab : color a ≠ color b) (had : color a ≠ color d) :
    (∑ x, ∑ y, fixedCost G z i j a a x y) + (∑ x, ∑ y, fixedCost G z i j b d x y) -
    (∑ x, ∑ y, fixedCost G z i j a d x y) - (∑ x, ∑ y, fixedCost G z i j b a x y) = 4 := by
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mixed_term G z he hab had]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Fintype.sum_ite_eq',
    Finset.sum_const_zero]
  norm_num

end Difference


section Pure
variable {A : Type v} [Fintype A]

theorem positive_member (f : A → ℝ) (hf : ∑ a, f a = 1) : ∃ a, 0 < f a := by
  by_contra! h
  have hn := Finset.sum_nonpos (s := Finset.univ) (fun a _ => h a)
  linarith

theorem another_member (f : A → ℝ) (hf : ∑ a, f a = 1)
    (h0 : ∀ a, 0 ≤ f a) (a : A) (ha : f a < 1) :
    ∃ b, a ≠ b ∧ 0 < f b := by
  by_contra! h
  have he := Fintype.sum_eq_single (f := f) a
    (fun b hb => le_antisymm (h b hb.symm) (h0 b))
  linarith

theorem row_one [DecidableEq A] {Q : A → A → ℝ}
    (h : Balanced Q) (i a : A) (he : Q i a = 1) :
    ∀ b, Q i b = if a = b then 1 else 0 := by
  intro b
  by_cases hba : a = b
  · subst b
    simpa using he
  rw [if_neg hba]
  have h1 : ∑ j, (Q i j - (if a = j then 1 else 0)) = 0 := by
    rw [Finset.sum_sub_distrib,h.row]
    simp
  have h2 (j : A) : 0 ≤ Q i j - (if a = j then 1 else 0) := by
    by_cases haj : a = j
    · subst j
      simp [he]
    rw [if_neg haj,sub_zero]
    exact h.nonneg i j
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h2 j)).mp h1 b (mem_univ _)
  simpa only [if_neg hba,sub_zero] using h3

theorem col_one [DecidableEq A] {Q : A → A → ℝ}
    (h : Balanced Q) (a i : A) (he : Q i a = 1) :
    ∀ j, Q j a = if i = j then 1 else 0 :=
  row_one (Q := fun a i => Q i a)
    ⟨fun a i => h.nonneg i a,h.col,h.row⟩ a i he

theorem balanced_equiv [DecidableEq A] {Q : A → A → ℝ} (h : Balanced Q)
    (hp : ∀ i a, 0 < Q i a → Q i a = 1) : ∃ e : Equiv.Perm A, Q = matrixOf e := by
  have hw (i : A) : ∃ a, 0 < Q i a := positive_member _ (h.row i)
  choose f hf using hw
  have hu (i : A) := hp i (f i) (hf i)
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hn
    have h1 := col_one h (f i) i (hu i) j
    rw [if_neg hn,hij,hu j] at h1
    norm_num at h1
  refine ⟨Equiv.ofBijective f hi.bijective_of_finite,?_⟩
  funext i a
  exact row_one h i (f i) (hu i) a

end Pure


section AllOptimal
variable [Fintype V] [LinearOrder V] {P : Cone V → Cone V → ℝ}

theorem supported_different_colors (G : Graph V) {L p : ℝ}
    (hL : 1 ≤ L) (hp : 0 < p) (h : Balanced P)
    (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    {i : Bool × V} {a b : Cone V} (ha : 0 < P (some i) a) (hb : 0 < P (some i) b)
    (hab : a ≠ b) : color a ≠ color b := by
  have ho := apex_fixed G hL hp.le h opt
  have hx := common_row G hL hp h opt ha hb hab
  rcases a with _|⟨s,x⟩
  · rw [apex_column_zero h ho] at ha
    exact False.elim (lt_irrefl _ ha)
  rcases b with _|⟨t,y⟩
  · rw [apex_column_zero h ho] at hb
    exact False.elim (lt_irrefl _ hb)
  cases s <;> cases t <;> simp [adj,color] at hx ⊢

theorem shared_edge_rigidity (G : Graph V) {L p : ℝ}
    (hL : 1 ≤ L) (hp : 0 < p) (h : Balanced P)
    (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    {i j : V} (s : Bool) (he : G.edge i j = true)
    {a b d : Cone V} (h1 : 0 < P (some (s,i)) a) (h2 : 0 < P (some (s,j)) a)
    (h3 : 0 < P (some (s,i)) b) (h4 : 0 < P (some (s,j)) d)
    (hab : a ≠ b) (had : a ≠ d) : False := by
  have hz' (v : V) : ∃ u, 0 < P (some (s,v)) u := positive_member _ (h.row _)
  choose z hz using hz'
  have hall (r t : Cone V) (hr : 0 < P (some (s,i)) r) (ht : 0 < P (some (s,j)) t) :
      ∑ x, ∑ y, fixedCost G z i j r t x y = 2 * (best G : ℝ) := by
    apply supported_uncut G hL hp h opt s (force z i j r t)
    intro v
    by_cases hv : v = i
    · subst v
      simpa [force] using hr
    by_cases hj : v = j
    · subst v
      simpa [force,hv] using ht
    simpa [force,hv,hj] using hz v
  have hmix := mixed_total G z he
    (supported_different_colors G hL hp h opt h1 h3 hab)
    (supported_different_colors G hL hp h opt h2 h4 had)
  rw [hall a a h1 h2,hall b d h3 h4,hall a d h1 h4,hall b a h3 h2] at hmix
  linarith only [hmix]

/-- Even at L=1 the optimum cannot split any row: all optimal plans are
permutation matrices, although there can be several optimal permutations. -/
theorem all_optimal_permutations (G : Graph V) {L p : ℝ}
    (hL : 1 ≤ L) (hp : 0 < p) (h : Balanced P)
    (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ)) :
    ∃ e : Equiv.Perm (Cone V), P = matrixOf e := by
  have ho := apex_fixed G hL hp.le h opt
  apply balanced_equiv h
  intro i a h1
  rcases i with _|⟨s,i⟩
  · rcases a with _|a
    · exact ho
    · rw [apex_row_zero h ho] at h1
      exact False.elim (lt_irrefl _ h1)
  by_contra hne
  have lt := lt_of_le_of_ne (unit_bound h _ _) hne
  obtain ⟨b,hab,h3⟩ := another_member _ (h.row (some (s,i))) (h.nonneg _) a lt
  obtain ⟨w,hiw,h2⟩ := another_member (fun w => P w a) (h.col a)
    (fun w => h.nonneg _ _) (some (s,i)) lt
  have hw : P w a < 1 := by
    refine lt_of_le_of_ne (unit_bound h _ _) fun he => ?_
    have h0 := col_one h a w he (some (s,i))
    rw [if_neg hiw.symm] at h0
    exact h1.ne' h0
  obtain ⟨d,had,h4⟩ := another_member _ (h.row w) (h.nonneg _) a hw
  have hey := common_column G hL hp h opt h1 h2 hiw
  rcases w with _|⟨t,j⟩
  · have h0 := row_one h none none ho a
    rcases a with _|a
    · exact hw.ne ho
    · rw [if_neg (by simp)] at h0
      exact h2.ne' h0
  have hs : s = t := by cases s <;> cases t <;> simp [adj] at hey ⊢
  subst t
  have he : G.edge i j = true := by cases s <;> simpa [adj] using hey
  exact shared_edge_rigidity G hL hp h opt s he h1 h2 h3 h4 hab had

end AllOptimal


section GraphDistance

/-- The actual simple unweighted graph on the core and its apex. -/
def coneGraph (G : Graph V) (cross : Bool) : SimpleGraph (Cone V) where
  Adj i j := adj G cross i j = true
  symm := ⟨fun i j h => (adj_symm G cross j i).trans h⟩
  loopless := ⟨fun i h => by simp at h⟩

theorem graph_two (G : Graph V) (cross : Bool) {i j : Cone V}
    (hne : i ≠ j) (hn : adj G cross i j = false) :
    (coneGraph G cross).edist i j = 2 := by
  apply SimpleGraph.edist_eq_two_iff.mpr
  refine ⟨hne, ?_, none,?_⟩
  · change ¬ adj G cross i j = true
    simp [hn]
  rw [SimpleGraph.mem_commonNeighbors]
  rcases i with _|u <;> rcases j with _|v
  · exact False.elim (hne rfl)
  · simp [adj] at hn
  · simp [adj] at hn
  · exact ⟨rfl,rfl⟩

theorem graph_dist [DecidableEq V] (G : Graph V) (cross : Bool) (i j : Cone V) :
    ((coneGraph G cross).dist i j : ℝ) = dist G cross 1 i j := by
  by_cases h : i = j
  · subst j
    simp
  cases he : adj G cross i j
  · rw [SimpleGraph.dist, graph_two G cross h he]
    norm_num [dist,he,h]
  · have H : (coneGraph G cross).Adj i j := he
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr H]
    simp [dist,he]

theorem graph_ediam [Nonempty V] (G : Graph V) (cross : Bool) :
    (coneGraph G cross).ediam = 2 := by
  classical
  apply le_antisymm
  · apply SimpleGraph.ediam_le_of_edist_le
    intro i j
    by_cases h : i = j
    · subst j
      simp
    cases he : adj G cross i j
    · exact le_of_eq (graph_two G cross h he)
    · have H : (coneGraph G cross).Adj i j := he
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr H]
      exact one_le_two
  · obtain ⟨v⟩ := ‹Nonempty V›
    have he := graph_two G cross (i := some (false,v)) (j := some (true,v))
      (by simp) (by simp [adj,G.loopless])
    rw [← he]
    exact SimpleGraph.edist_le_ediam

theorem graph_diam [Nonempty V] (G : Graph V) (cross : Bool) :
    (coneGraph G cross).diam = 2 := by
  rw [SimpleGraph.diam, graph_ediam]
  norm_num

theorem graph_connected [Nonempty V] (G : Graph V) (cross : Bool) :
    (coneGraph G cross).Connected := by
  apply SimpleGraph.connected_of_ediam_ne_top
  rw [graph_ediam]
  norm_num

end GraphDistance


section UniformOptimal
variable [Fintype V] [LinearOrder V]

/-- A minimizing probability coupling is supported on a bijection, with apex fixed. -/
theorem uniform_rigidity (G : Graph V) {Q : Cone V → Cone V → ℝ}
    {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (h : Uniform Q) (opt : gwObjective G L p Q = gw G L p) :
    ∃ e : Equiv.Perm (Cone V), e none = none ∧
      ∀ i a, Q i a = if e i = a then (Fintype.card (Cone V) : ℝ)⁻¹ else 0 := by
  let N := (Fintype.card (Cone V) : ℝ)
  let P := fun i a => N * Q i a
  have hN : 0 < N := by unfold N; positivity
  have hP : Balanced P := balanced_of_uniform h
  have hcost : 0 ≤ raw Q (discrepancy G L p) := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (h.nonneg i a) (h.nonneg j b))
          (Real.rpow_nonneg (abs_nonneg _) _)
  have he : raw P (discrepancy G L p) = 8 * (best G : ℝ) := by
    have hg := gw_power G hL hp
    rw [← opt, gwObjective, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_inv_rpow hcost hp.ne'] at hg
    unfold P
    rw [rescale_raw]
    exact hg
  obtain ⟨e,heq⟩ := all_optimal_permutations G hL hp hP he
  refine ⟨e,?_,?_⟩
  · have ha := apex_fixed G hL hp.le hP he
    rw [heq] at ha
    by_contra hn
    simp [matrixOf,hn] at ha
  intro i a
  calc
    Q i a = N⁻¹ * P i a := (inv_mul_cancel_left₀ hN.ne' (Q i a)).symm
    _ = _ := by rw [heq,matrixOf,mul_ite,mul_zero,mul_one]

/-- A minimizing plan supplies an optimal cut: read the target layer in
either copy of G. Here P denotes the plan scaled to row sums one. -/
theorem extract_minimizer (G : Graph V) {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    {P : Cone V → Cone V → ℝ} (h : Balanced P)
    (opt : raw P (discrepancy G L p) = 8 * (best G : ℝ))
    (s : Bool) (z : V → Cone V) (hz : ∀ i, 0 < P (some (s,i)) (z i)) :
    uncut G (fun v => color (z v)) = best G := by
  have he := supported_uncut G hL hp h opt s z hz
  rw [ordered_uncut] at he
  apply Nat.cast_injective (R := ℝ)
  linarith only [he]

end UniformOptimal


section Samples

/-- Every set of at most m original vertices admits a two-colouring
of its induced edges. The colouring may depend on the set. -/
def SmallCuts (G : Graph V) (m : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ m → ∃ c : V → Bool,
    ∀ i ∈ S, ∀ j ∈ S, G.edge i j = true → c i ≠ c j

def baseVertex : Cone V → Option V
  | none => none
  | some (_,v) => some v

@[simp] theorem base_twist (c : V → Bool) (x : Cone V) :
    baseVertex (twist c x) = baseVertex x := by
  rcases x with _|⟨s,i⟩ <;> rfl

def rootBit (c : V → Bool) : Cone V → Bool
  | none => false
  | some (_,v) => c v

theorem anchored (G : Graph V) {m : ℕ} (h : SmallCuts G m) (r : Cone V) (S : Finset V) :
    ∃ c : V → Bool, twist c r = r ∧
      (S.card ≤ m → ∀ i ∈ S, ∀ j ∈ S, G.edge i j = true → c i ≠ c j) := by
  by_cases hS : S.card ≤ m
  · obtain ⟨c,hc⟩ := h S hS
    refine ⟨fun v => c v ^^ rootBit c r, ?_, ?_⟩
    · rcases r with _|⟨s,i⟩
      · rfl
      simp [twist, rootBit]
    intro _ i hi j hj he
    have hne := hc i hi j hj he
    cases h1 : c i <;> cases h2 : c j <;> cases h3 : rootBit c r <;> simp_all
  · refine ⟨fun _ => false, ?_,fun hh => False.elim (hS hh)⟩
    rcases r with _|⟨s,i⟩
    · rfl
    simp [twist]

theorem twisted_edge (G : Graph V) (c : V → Bool) (S : Finset V)
    (hc : ∀ i ∈ S, ∀ j ∈ S, G.edge i j = true → c i ≠ c j)
    (x y : Cone V) (hx : ∀ i, baseVertex x = some i → i ∈ S)
    (hy : ∀ i, baseVertex y = some i → i ∈ S) :
    adj G false x y = adj G true (twist c x) (twist c y) := by
  rcases x with _|⟨s,i⟩ <;> rcases y with _|⟨t,j⟩
  · rfl
  · rfl
  · rfl
  by_cases he : G.edge i j = true
  · have hneq := hc i (hx i rfl) j (hy j rfl) he
    cases h1 : c i <;> cases h2 : c j <;> cases s <;> cases t <;>
      simp [h1,h2] at hneq <;> simp [adj, twist, he, h1,h2]
  simp [adj, twist, Bool.eq_false_iff.mpr he]

theorem twisted_dist [DecidableEq V] (G : Graph V) (c : V → Bool)
    (S : Finset V) (hc : ∀ i ∈ S, ∀ j ∈ S, G.edge i j = true → c i ≠ c j)
    (L : ℝ) (x y : Cone V) (hx : ∀ i, baseVertex x = some i → i ∈ S)
    (hy : ∀ i, baseVertex y = some i → i ∈ S) :
    dist G false L x y = dist G true L (twist c x) (twist c y) := by
  simp only [dist, twisted_edge G c S hc x y hx hy, (twist_twice c).injective.eq_iff]

variable {I : Type v} [Fintype I] [DecidableEq V]

def touched (x : I → Cone V) : Finset V :=
  ((Finset.univ.image fun i => baseVertex (x i))).eraseNone

theorem mem_touched (x : I → Cone V) (i : I) (v : V) (hv : baseVertex (x i) = some v) :
    v ∈ touched x := Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨i,mem_univ _,hv⟩)

theorem touched_small (x : I → Cone V) :
    (touched x).card ≤ Fintype.card I :=
  (Finset.card_eraseNone_le _).trans (Finset.card_image_le.trans (by simp))

/-- The same involution works for an arbitrary number of labelled samples, on
the subset of samples visiting at most m original vertices. -/
theorem sample_partial (G : Graph V) {m : ℕ} (h : SmallCuts G m)
    (r : Cone V) (L : ℝ) :
    ∃ e : Equiv.Perm (I → Cone V), Function.Involutive e ∧
      (∀ x, (touched x).card ≤ m → ∀ i j, dist G false L (x i) (x j) = dist G true L (e x i) (e x j)) ∧
      (∀ x i, e x i = r ↔ x i = r) ∧ (∀ x i j, e x i = e x j ↔ x i = x j) := by
  choose C hC using anchored G h r
  let f (x : I → Cone V) (i : I) := twist (C (touched x)) (x i)
  have ht (x : I → Cone V) : touched (f x) = touched x := by
    have e (i : I) : baseVertex (f x i) = baseVertex (x i) := base_twist _ _
    simp only [touched, e]
  have inv : Function.Involutive f := by
    intro x
    funext i
    change twist (C (touched (f x))) (twist (C (touched x)) (x i)) = _
    rw [ht]
    exact twist_twice _ _
  refine ⟨⟨f,f,inv,inv⟩,inv,?_,?_,?_⟩
  · intro x hsmall i j
    exact twisted_dist G _ (touched x) ((hC _).2 hsmall) L (x i) (x j)
      (mem_touched x i) (mem_touched x j)
  · intro x i
    have he := (twist_twice (C (touched x))).injective.eq_iff (a := x i) (b := r)
    rw [(hC _).1] at he
    exact he
  · intro x i j
    exact (twist_twice (C (touched x))).injective.eq_iff

/-- An involutive bijection of labelled samples preserves the entire distance
matrix and the equality pattern. Any fixed choice of root may also be kept. -/
theorem sample_equiv (G : Graph V) (h : SmallCuts G (Fintype.card I))
    (r : Cone V) (L : ℝ) :
    ∃ e : Equiv.Perm (I → Cone V), Function.Involutive e ∧
      (∀ x i j, dist G false L (x i) (x j) = dist G true L (e x i) (e x j)) ∧
      (∀ x i, e x i = r ↔ x i = r) ∧ (∀ x i j, e x i = e x j ↔ x i = x j) := by
  obtain ⟨e,h0,h1,h2,h3⟩ := sample_partial (I := I) G h r L
  exact ⟨e,h0,fun x => h1 x (touched_small x),h2,h3⟩

/-- Equality of all finite counts computed from the ordered distance matrix,
which entries equal the given root, and which pairs of samples coincide. -/
theorem sample_counts [Fintype V] [DecidableEq I]
    (G : Graph V) (h : SmallCuts G (Fintype.card I)) (r : Cone V) (L : ℝ)
    (f : (I → I → ℝ) → (I → Bool) → (I → I → Bool) → ℕ) :
    (∑ x : I → Cone V, f (fun i j => dist G false L (x i) (x j))
      (fun i => decide (x i = r)) (fun i j => decide (x i = x j))) =
    (∑ x : I → Cone V, f (fun i j => dist G true L (x i) (x j))
      (fun i => decide (x i = r)) (fun i j => decide (x i = x j))) := by
  obtain ⟨e,_,h1,h2,h3⟩ := sample_equiv G h r L
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [h1 x, h2 x, h3 x]

end Samples


section SampleConverse
variable [Fintype V] [DecidableEq V]

/-- Exact equality of unrooted ordered distance-matrix counts, with replacement,
up to order m. No root markers or layer labels enter this definition. -/
def SameCounts (G : Graph V) (L : ℝ) (m : ℕ) : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I], Fintype.card I ≤ m →
    ∀ f : (I → I → ℝ) → ℕ,
       (∑ x : I → Cone V, f (fun i j => dist G false L (x i) (x j))) =
       (∑ x : I → Cone V, f (fun i j => dist G true L (x i) (x j)))

theorem counts_of_small (G : Graph V) (L : ℝ) {m : ℕ} (h : SmallCuts G m) :
    SameCounts G L m := by
  intro I _ _ hI f
  have hi : SmallCuts G (Fintype.card I) := fun S hs => h S (hs.trans hI)
  exact sample_counts (I := I) G hi none L (fun M _ _ => f M)

omit [Fintype V] in
theorem touched_apex {I : Type v} [Fintype I] (x : I → Cone V) (i : I)
    (hi : x i = none) : (touched x).card < Fintype.card I := by
  have hi' : none ∈ (Finset.univ.image fun j => baseVertex (x j)) :=
    Finset.mem_image.mpr ⟨i,mem_univ _,by rw [hi]; rfl⟩
  have ha := Finset.card_image_le (s := Finset.univ) (f := fun j => baseVertex (x j))
  rw [Finset.card_univ] at ha
  have hb : 0 < #(Finset.univ.image fun j => baseVertex (x j)) :=
    Finset.card_pos.mpr ⟨_,hi'⟩
  rw [touched,Finset.card_eraseNone_of_mem hi']
  omega

omit [Fintype V] in
theorem edge_dist_iff (G : Graph V) (cross : Bool) {L : ℝ} (hL : 1 ≤ L)
    (a b : Cone V) : dist G cross L a b = L ↔ adj G cross a b = true := by
  unfold dist
  split_ifs <;> simp_all
  linarith

omit [Fintype V] in
theorem read_coloring (G : Graph V) {L : ℝ} (hL : 1 ≤ L) (S : Finset V)
    (y : S → Cone V) (hy : ∀ i, y i ≠ none)
    (ha : ∀ i j : S, G.edge i j = true → dist G true L (y i) (y j) = L) :
    ∃ c : V → Bool, ∀ i ∈ S, ∀ j ∈ S, G.edge i j = true → c i ≠ c j := by
  refine ⟨fun v => if h : v ∈ S then color (y ⟨v,h⟩) else false, ?_⟩
  intro i hi j hj he
  simp only [dif_pos hi,dif_pos hj]
  have hh := (edge_dist_iff G true hL _ _).mp (ha ⟨i,hi⟩ ⟨j,hj⟩ he)
  rcases hx : y ⟨i,hi⟩ with _|⟨s,a⟩
  · exact False.elim (hy _ hx)
  rcases hz : y ⟨j,hj⟩ with _|⟨t,b⟩
  · exact False.elim (hy _ hz)
  rw [hx,hz] at hh
  cases s <;> cases t <;> simp [adj,color] at hh ⊢

/-- A smallest non-two-colourable set separates even the ordinary, unrooted
distance-matrix counts. Contributions containing the apex cancel exactly. -/
theorem small_of_counts (G : Graph V) {L : ℝ} (hL : 1 ≤ L)
    (m : ℕ) (h : SameCounts G L m) : SmallCuts G m := by
  classical
  induction m with
  | zero =>
    intro S hs
    have hz : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact ⟨fun _ => false, by simp [hz]⟩
  | succ m ih =>
    have hm : SmallCuts G m :=
      ih (fun I _ _ hI f => h I (hI.trans (Nat.le_succ _)) f)
    intro S hS
    obtain ⟨e,_,he,hr,_⟩ := sample_partial (I := ↥S) G hm none L
    let f (M : S → S → ℝ) : ℕ := if ∀ i j : S, G.edge i j = true → M i j = L
      then 1 else 0
    let test (b : Bool) (x : S → Cone V) := f (fun i j => dist G b L (x i) (x j))
    let x0 : S → Cone V := fun i => some (false,i)
    have ht : test false x0 = 1 := by
      unfold test f
      rw [if_pos]
      intro i j hj
      rw [edge_dist_iff G false hL]
      simp [x0,adj,hj]
    have hs : (∑ x, test false x) = ∑ x, test true (e x) := by
      rw [Equiv.sum_comp e (test true)]
      exact h ↥S (by simpa using hS) f
    by_contra hbad
    have hno (x : S → Cone V) (hn : ∀ i, x i ≠ none) :
        test true (e x) = 0 := by
      unfold test f
      rw [if_neg]
      exact fun hhit => hbad (read_coloring G hL S (e x)
        (fun i hi => hn i ((hr x i).mp hi)) hhit)
    have hle (x : S → Cone V) : test true (e x) ≤ test false x := by
      by_cases ha : ∃ i, x i = none
      · obtain ⟨i,hi⟩ := ha
        have hsmall : (touched x).card ≤ m := by
          have h1 := touched_apex x i hi
          have h2 : Fintype.card (↥S) ≤ m+1 := by simpa using hS
          omega
        have hM := he x hsmall
        unfold test
        simp only [hM]
        exact le_rfl
      · rw [hno x (fun i hi => ha ⟨i,hi⟩)]
        exact Nat.zero_le _
    have hlt : test true (e x0) < test false x0 := by
      rw [ht,hno x0 (fun i => by simp [x0])]
      decide
    exact (ne_of_lt (sum_lt_sum (fun x _ => hle x) ⟨x0,mem_univ _,hlt⟩)) hs.symm

theorem counts_iff (G : Graph V) {L : ℝ} (hL : 1 ≤ L) (m : ℕ) :
    SameCounts G L m ↔ SmallCuts G m :=
  ⟨small_of_counts G hL m,counts_of_small G L⟩

end SampleConverse


section BinaryPoints
variable {A : Type u} [DecidableEq A]

/-- A Kronecker delta as a real number. -/
def delta (x i : A) : ℝ := if x = i then 1 else 0

/-- For each ordered vertex pair, send the two endpoints to a common
coordinate if adjacent, and to separate coordinates if nonadjacent. -/
def wire (G : Graph A) (x i j : A) (b : Bool) : ℝ :=
  if b then (if G.edge i j then 0 else delta x j)
  else delta x i + (if G.edge i j then delta x j else 0)

theorem wire_binary (G : Graph A) (x i j : A) (b : Bool) :
    wire G x i j b = 0 ∨ wire G x i j b = 1 := by
  by_cases hi : x = i
  · subst i
    by_cases hj : x = j
    · subst j
      cases b <;> simp [wire,delta,G.loopless]
    cases b <;> simp [wire,delta,hj]
  by_cases hj : x = j
  · subst j
    cases b <;> cases e : G.edge i x <;> simp [wire,delta,hi,e]
  cases b <;> simp [wire,delta,hi,hj]

theorem wire_inner (G : Graph A) (x y i j : A) :
    ∑ b, wire G x i j b * wire G y i j b =
      delta x i * delta y i + delta x j * delta y j +
      (mark (G.edge i j) * delta x i * delta y j + mark (G.edge i j) * delta y i * delta x j) := by
  cases h : G.edge i j <;> simp [wire,h] <;> ring

variable [Fintype A]

theorem delta_inner (x y : A) : ∑ i, delta x i * delta y i = delta x y := by
  simp [delta]

theorem delta_edge (G : Graph A) (x y : A) :
    ∑ i, ∑ j, mark (G.edge i j) * delta x i * delta y j = mark (G.edge x y) := by
  simp [delta,mul_ite]

theorem wire_total (G : Graph A) (x y : A) :
    ∑ i, ∑ j, ∑ b, wire G x i j b * wire G y i j b =
       2 * (Fintype.card A : ℝ) * delta x y + 2 * mark (G.edge x y) := by
  simp only [wire_inner, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, delta_inner, delta_edge,
    ← Finset.mul_sum, G.symmetric y x]
  ring

abbrev Coordinates (A : Type u) [Fintype A] :=
  ((A × A) × (Fin (16 * Fintype.card A + 1) × Bool)) ⊕
    (A × Fin (96 * Fintype.card A ^ 2 + 30 * Fintype.card A + 2))

theorem coordinates_card (A : Type u) [Fintype A] :
    Fintype.card (Coordinates A) =
      128 * Fintype.card A ^ 3 + 32 * Fintype.card A ^ 2 + 2 * Fintype.card A := by
  simp only [Coordinates, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

def bitPoint (G : Graph A) (x : A) : Coordinates A → ℝ
  | .inl ((i,j),(_,b)) => wire G x i j b
  | .inr (i,_) => delta x i

theorem point_binary (G : Graph A) (x : A) (i : Coordinates A) :
    bitPoint G x i = 0 ∨ bitPoint G x i = 1 := by
  rcases i with ⟨⟨a,b⟩,r,s⟩ | ⟨a,r⟩
  · exact wire_binary G x a b s
  · simp [bitPoint,delta]
    tauto

theorem bit_inner (G : Graph A) (x y : A) :
    ∑ i, bitPoint G x i * bitPoint G y i =
      2 * (8 * (Fintype.card A : ℝ) + 1)^2 * delta x y +
      2 * (16 * (Fintype.card A : ℝ) + 1) * mark (G.edge x y) := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, bitPoint, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [← Finset.mul_sum, wire_total,delta_inner]
  push_cast
  ring

/-- Rational coordinates in {0, 1/2}. -/
def point (G : Graph A) (x : A) (i : Coordinates A) := bitPoint G x i / 2

theorem point_values (G : Graph A) (x : A) (i : Coordinates A) :
    point G x i = 0 ∨ point G x i = 1 / 2 := by
  rcases point_binary G x i with h|h <;> simp [point,h]

theorem point_distance (G : Graph A) (x y : A) :
    ∑ i, (point G x i - point G y i)^2 =
    (if G.edge x y then 8 * (Fintype.card A : ℝ)
      else if x = y then 0 else 8 * (Fintype.card A : ℝ) + 1)^2 := by
  calc
    _ = ((∑ i, bitPoint G x i * bitPoint G x i) +
         (∑ i, bitPoint G y i * bitPoint G y i) -
         2 * (∑ i, bitPoint G x i * bitPoint G y i)) / 4 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          div_eq_mul_inv, Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold point
      ring
    _ = _ := by
      rw [bit_inner G x x,bit_inner G y y,bit_inner G x y,G.loopless,G.loopless]
      by_cases he : x = y
      · subst y
        simp [delta,G.loopless]
        ring
      cases h : G.edge x y <;> simp [he,delta] <;> ring

end BinaryPoints

/-- Boolean graph data for the coordinate realization of the two cones. -/
def asGraph (G : Graph V) (cross : Bool) : Graph (Cone V) :=
  ⟨adj G cross,adj_symm G cross,adj_diag G cross⟩

theorem cone_squared_dist [Fintype V] [DecidableEq V] (G : Graph V) (cross : Bool)
    (x y : Cone V) :
    ∑ i, (point (asGraph G cross) x i - point (asGraph G cross) y i)^2 =
      (dist G cross (8 * (Fintype.card (Cone V) : ℝ)) x y)^2 :=
  point_distance (asGraph G cross) x y


section RationalThreshold

/-- The exact decision rule for p=a/b, integer approximation factor M, and
a nonnegative rational estimate n/d. Only natural-number arithmetic occurs. -/
def accept (N a b M n d k : ℕ) : Prop :=
  N^(2*b) * (2*n)^a ≤ M^a * (8*k)^b * d^a

theorem score_accept (V : Type u) [Fintype V] (a b M n d k : ℕ) (hb : 0 < b) (hd : 0 < d) :
    score V ((a : ℝ) / b) ((n : ℝ)/d) ≤
      (M : ℝ)^((a : ℝ)/b) * (8 * (k : ℝ)) ↔
      accept (Fintype.card (Cone V)) a b M n d k := by
  have hpow (x : ℝ) (hx : 0 ≤ x) :
      (x ^ ((a : ℝ)/b))^b = x^a := by
    rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
  unfold score
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hb.ne']
  rw [mul_pow, hpow _ (by positivity), mul_pow ((M : ℝ)^((a : ℝ)/b)),
      hpow _ (by positivity), ← mul_div_assoc, div_pow, ← pow_mul, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
  unfold accept
  norm_cast

theorem rational_decision [Fintype V] [LinearOrder V] (G : Graph V)
    {a b M n d K k : ℕ} {L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hK : ((M : ℝ)^((a : ℝ)/b))^2 ≤ (K : ℝ))
    (lo : gw G L ((a : ℝ)/b) ≤ M*((n : ℝ)/d))
    (hi : (n : ℝ)/d ≤ M*gw G L ((a : ℝ)/b))
    (promise : best G ≤ k ∨ K*k < best G) :
    accept (Fintype.card (Cone V)) a b M n d k ↔ best G ≤ k := by
  rw [← score_accept V a b M n d k hb hd]
  exact gap_separation G hL (by positivity) (by exact_mod_cast hM) hK
    (by positivity) lo hi promise

end RationalThreshold


section InputBridge

/-- A fixed integer gap for fixed rational order a/b and integer factor M. -/
def factor (a M : ℕ) := M^(2*a) + 2

theorem factor_ge (a M : ℕ) : 2 ≤ factor a M := by
  unfold factor
  omega

theorem factor_bound {a b M : ℕ} (hb : 0 < b) (hM : 1 ≤ M) :
    ((M : ℝ)^((a : ℝ)/b))^2 ≤ (factor a M : ℝ) := by
  have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
  have h2 : (a : ℝ)/b ≤ a := div_le_self (by positivity) h1
  have h3 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM : (1 : ℝ) ≤ M) h2
  rw [Real.rpow_natCast] at h3
  calc
    _ ≤ ((M : ℝ)^a)^2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = (M : ℝ)^(2*a) := by rw [← pow_mul,Nat.mul_comm a 2]
    _ ≤ _ := by unfold factor; push_cast; linarith

/-- Direct input interface for the yes/no clauses of OAI.MinUncut.main.
This theorem uses the two inequalities as hypotheses; it does not build a
Turing machine or reprove the external hardness theorem. -/
theorem from_min_uncut [Fintype V] [LinearOrder V] (G : Graph V)
    (satisfiable : Prop) {a b M n d k : ℕ} {L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (yes : satisfiable → best G ≤ k)
    (no : ¬satisfiable → factor a M * k < best G)
    (lo : gw G L ((a : ℝ)/b) ≤ M*((n : ℝ)/d))
    (hi : (n : ℝ)/d ≤ M*gw G L ((a : ℝ)/b)) :
    accept (Fintype.card (Cone V)) a b M n d k ↔ satisfiable := by
  have promise : best G ≤ k ∨ factor a M * k < best G := by
    by_cases h : satisfiable
    · exact Or.inl (yes h)
    exact Or.inr (no h)
  rw [rational_decision G ha hb hd hM hL (factor_bound hb hM) lo hi promise]
  refine ⟨fun h => ?_,yes⟩
  by_contra hn
  have h1 := no hn
  have h2 : k ≤ factor a M * k :=
    le_mul_of_one_le_left (Nat.zero_le k) (le_trans (by decide) (factor_ge a M))
  exact (not_lt_of_ge (le_trans h h2)) h1

end InputBridge


section SameOptimal
variable [Fintype V] [LinearOrder V]

/-- A single bijection has the same cost for all p>0 and all off-diagonal
spacings L,L+1. Its price is twice the ordered count of lost edges. -/
theorem perm_cost_eq (G : Graph V) (e : Equiv.Perm (Cone V)) (L : ℝ) {p : ℝ} (hp : 0 < p) :
    raw (matrixOf e) (discrepancy G L p) = 2 * raw (matrixOf e) (loss G) := by
  have hh : raw (matrixOf e) (slack G L p) = 0 := by
    rw [matrix_raw]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [slack,discrepancy,loss,Real.zero_rpow hp.ne']
    have he : e i ≠ e j := e.injective.ne h
    have minus : L - (L+1) = -1 := by ring
    have plus : L+1 - L = 1 := by ring
    cases h1 : adj G false i j <;> cases h2 : adj G true (e i) (e j) <;>
      norm_num [slack,discrepancy,loss,nonadj,dist,h,he,h1,h2,minus,plus,Real.zero_rpow hp.ne']
  rw [raw_slack G (matrix_balanced e)] at hh
  exact sub_eq_zero.mp hh

theorem optimal_iff (G : Graph V) {P : Cone V → Cone V → ℝ} (h : Balanced P)
    {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) :
    raw P (discrepancy G L p) = 8 * (best G : ℝ) ↔
      (∃ e : Equiv.Perm (Cone V), P = matrixOf e) ∧
        raw P (loss G) = 4 * (best G : ℝ) := by
  constructor
  · intro he
    exact ⟨all_optimal_permutations G hL hp h he,(tight G hL hp h he).1⟩
  · rintro ⟨⟨e,rfl⟩,hl⟩
    rw [perm_cost_eq G e L hp, hl]
    ring

theorem same_optimal (G : Graph V) {P : Cone V → Cone V → ℝ} (h : Balanced P)
    {L p L' p' : ℝ} (hL : 1 ≤ L) (hp : 0 < p) (hL' : 1 ≤ L') (hp' : 0 < p') :
    raw P (discrepancy G L p) = 8 * (best G : ℝ) ↔
    raw P (discrepancy G L' p') = 8 * (best G : ℝ) := by
  rw [optimal_iff G h hL hp,optimal_iff G h hL' hp']

end SameOptimal

#print axioms TensorTDA.Transport.total_weight
#print axioms TensorTDA.Transport.independent_product
#print axioms TensorTDA.Transport.independent_pair
#print axioms TensorTDA.Transport.independent_sum
#print axioms TensorTDA.Transport.independent_tight
#print axioms TensorTDA.Transport.independent_lower
#print axioms TensorTDA.Transport.mark_true
#print axioms TensorTDA.Transport.mark_false
#print axioms TensorTDA.Transport.mark_nonneg
#print axioms TensorTDA.Transport.mark_le_one
#print axioms TensorTDA.Transport.adj_symm
#print axioms TensorTDA.Transport.adj_diag
#print axioms TensorTDA.Transport.best_le
#print axioms TensorTDA.Transport.best_witness
#print axioms TensorTDA.Transport.ordered_uncut
#print axioms TensorTDA.Transport.degree_eq
#print axioms TensorTDA.Transport.total_eq
#print axioms TensorTDA.Transport.nonneighbors
#print axioms TensorTDA.Transport.avg_add
#print axioms TensorTDA.Transport.avg_sub
#print axioms TensorTDA.Transport.avg_smul
#print axioms TensorTDA.Transport.avg_mono
#print axioms TensorTDA.Transport.avg_const
#print axioms TensorTDA.Transport.avg_left
#print axioms TensorTDA.Transport.avg_right
#print axioms TensorTDA.Transport.avg_swap
#print axioms TensorTDA.Transport.avg_col
#print axioms TensorTDA.Transport.avg_total
#print axioms TensorTDA.Transport.charged_self
#print axioms TensorTDA.Transport.vertex_charge
#print axioms TensorTDA.Transport.charged_total
#print axioms TensorTDA.Transport.coneHit_avg
#print axioms TensorTDA.Transport.charged_avg
#print axioms TensorTDA.Transport.deg_bound
#print axioms TensorTDA.Transport.charged_bound
#print axioms TensorTDA.Transport.layer_bound
#print axioms TensorTDA.Transport.leak_eq
#print axioms TensorTDA.Transport.leak_row
#print axioms TensorTDA.Transport.nonadj_nonneg
#print axioms TensorTDA.Transport.unit_bound
#print axioms TensorTDA.Transport.residual_nonneg
#print axioms TensorTDA.Transport.residual_core
#print axioms TensorTDA.Transport.star_eq
#print axioms TensorTDA.Transport.star_bound
#print axioms TensorTDA.Transport.loss_swap
#print axioms TensorTDA.Transport.loss_apex
#print axioms TensorTDA.Transport.loss_zero
#print axioms TensorTDA.Transport.total_loss
#print axioms TensorTDA.Transport.loss_bound
#print axioms TensorTDA.Transport.dist_self
#print axioms TensorTDA.Transport.dist_symm
#print axioms TensorTDA.Transport.dist_ge
#print axioms TensorTDA.Transport.dist_nonneg
#print axioms TensorTDA.Transport.dist_triangle
#print axioms TensorTDA.Transport.adj_other_gap
#print axioms TensorTDA.Transport.cost_charge
#print axioms TensorTDA.Transport.lower_bound
#print axioms TensorTDA.Transport.twist_twice
#print axioms TensorTDA.Transport.twist_pair
#print axioms TensorTDA.Transport.twist_apex_left
#print axioms TensorTDA.Transport.twist_apex_right
#print axioms TensorTDA.Transport.matrix_balanced
#print axioms TensorTDA.Transport.matrix_raw
#print axioms TensorTDA.Transport.twist_cost
#print axioms TensorTDA.Transport.exact_min
#print axioms TensorTDA.Transport.exact_permutation
#print axioms TensorTDA.Transport.apex_fixed
#print axioms TensorTDA.Transport.rescale_raw
#print axioms TensorTDA.Transport.uniform_of_balanced
#print axioms TensorTDA.Transport.balanced_of_uniform
#print axioms TensorTDA.Transport.normalized_min
#print axioms TensorTDA.Transport.gw_min
#print axioms TensorTDA.Transport.gw_eq
#print axioms TensorTDA.Transport.gw_power
#print axioms TensorTDA.Transport.gw_nonneg
#print axioms TensorTDA.Transport.gw_attained_by_twist
#print axioms TensorTDA.Transport.score_scale
#print axioms TensorTDA.Transport.gap_separation
#print axioms TensorTDA.Transport.raw_slack
#print axioms TensorTDA.Transport.raw_of_nonneg
#print axioms TensorTDA.Transport.raw_zero_support
#print axioms TensorTDA.Transport.tight
#print axioms TensorTDA.Transport.optimal_support
#print axioms TensorTDA.Transport.common_column
#print axioms TensorTDA.Transport.common_row
#print axioms TensorTDA.Transport.apex_column_zero
#print axioms TensorTDA.Transport.apex_row_zero
#print axioms TensorTDA.Transport.exact_layer
#print axioms TensorTDA.Transport.supported_uncut
#print axioms TensorTDA.Transport.mixed_term
#print axioms TensorTDA.Transport.mixed_total
#print axioms TensorTDA.Transport.positive_member
#print axioms TensorTDA.Transport.another_member
#print axioms TensorTDA.Transport.row_one
#print axioms TensorTDA.Transport.col_one
#print axioms TensorTDA.Transport.balanced_equiv
#print axioms TensorTDA.Transport.supported_different_colors
#print axioms TensorTDA.Transport.shared_edge_rigidity
#print axioms TensorTDA.Transport.all_optimal_permutations
#print axioms TensorTDA.Transport.graph_two
#print axioms TensorTDA.Transport.graph_dist
#print axioms TensorTDA.Transport.graph_ediam
#print axioms TensorTDA.Transport.graph_diam
#print axioms TensorTDA.Transport.graph_connected
#print axioms TensorTDA.Transport.uniform_rigidity
#print axioms TensorTDA.Transport.extract_minimizer
#print axioms TensorTDA.Transport.base_twist
#print axioms TensorTDA.Transport.anchored
#print axioms TensorTDA.Transport.twisted_edge
#print axioms TensorTDA.Transport.twisted_dist
#print axioms TensorTDA.Transport.mem_touched
#print axioms TensorTDA.Transport.touched_small
#print axioms TensorTDA.Transport.sample_partial
#print axioms TensorTDA.Transport.sample_equiv
#print axioms TensorTDA.Transport.sample_counts
#print axioms TensorTDA.Transport.counts_of_small
#print axioms TensorTDA.Transport.touched_apex
#print axioms TensorTDA.Transport.edge_dist_iff
#print axioms TensorTDA.Transport.read_coloring
#print axioms TensorTDA.Transport.small_of_counts
#print axioms TensorTDA.Transport.counts_iff
#print axioms TensorTDA.Transport.wire_binary
#print axioms TensorTDA.Transport.wire_inner
#print axioms TensorTDA.Transport.delta_inner
#print axioms TensorTDA.Transport.delta_edge
#print axioms TensorTDA.Transport.wire_total
#print axioms TensorTDA.Transport.coordinates_card
#print axioms TensorTDA.Transport.point_binary
#print axioms TensorTDA.Transport.bit_inner
#print axioms TensorTDA.Transport.point_values
#print axioms TensorTDA.Transport.point_distance
#print axioms TensorTDA.Transport.cone_squared_dist
#print axioms TensorTDA.Transport.score_accept
#print axioms TensorTDA.Transport.rational_decision
#print axioms TensorTDA.Transport.factor_ge
#print axioms TensorTDA.Transport.factor_bound
#print axioms TensorTDA.Transport.from_min_uncut
#print axioms TensorTDA.Transport.perm_cost_eq
#print axioms TensorTDA.Transport.optimal_iff
#print axioms TensorTDA.Transport.same_optimal
end TensorTDA.Transport

