import CoordLabels
import Mathlib.Data.Fin.VecNotation

/-!
# The two opposed masks on the same four coordinates

The table is implemented directly on all labelled slots.  We retain all
copies of the unrestricted outer point.  The lower test uses L and the
upper test uses L + 2R.  Then q = L + R and a final common translation
by R puts both sets of coordinates in [0,3R].
-/

namespace PTG.Coord

open PTG.Clause

abbrev Point := Fin 4 → ℤ

variable {n m : ℕ}

/-- Three successive positions per variable, with the positive sign on the left. -/
def middle (i : Fin n) := 3 * num i
def pos (u : Lit n) := if u.2 then middle u.1 - 1 else middle u.1 + 1
def first (u : Lit n) := if u.2 then middle u.1 - 1 else middle u.1
def last (u : Lit n) := first u + 1

theorem pos_range (u : Lit n) : 2 ≤ pos u ∧ pos u ≤ P n - 1 := by
  have := num_range u.1
  unfold pos middle P
  split <;> omega

theorem pair_range (u : Lit n) : 2 ≤ first u ∧ first u < last u ∧ last u ≤ P n - 1 := by
  have := num_range u.1
  unfold last first middle P
  split <;> omega

theorem lit_in_pair (u v : Lit n) : first u ≤ pos v ∧ pos v ≤ last u ↔ v = u := by
  obtain ⟨i, s⟩ := u
  obtain ⟨j, t⟩ := v
  cases s <;> cases t <;> simp [first, last, pos, middle, num] <;> omega

theorem mid_in_pair (u : Lit n) (i : Fin n) :
    first u ≤ middle i ∧ middle i ≤ last u ↔ i = u.1 := by
  unfold last first middle num
  split <;> omega

/-- Inner points in the order (u,v,z,w). -/
def p (F : Inc n m) [∀ c u, Decidable (F c u)] : Inner n m → Point
  | .e => ![1, D n m + 1, H m, 2]
  | .f => ![1, D n m + 1, 0, 3]
  | .d => ![D n m, D n m, 2, 2]
  | .lit u => ![pos u, P n + 1 - pos u, (label F u).1, (label F u).2]
  | .mid i => ![middle i, P n + 1 - middle i, 0, 0]
  | .pre i => ![P n + num i, D n m - num i, 0, 4 + (m : ℤ) - num i]
  | .post i => ![P n + num i, D n m - num i, 4 + num i, 0]

/-- The unshifted lower tests of the outer indices. -/
def L : Out n m → Point
  | .inl .zero => ![1 - 2 * R n m, 0, 2, 2]
  | .inl .star => ![0, D n m + 1, 0, 2 - 2 * R n m]
  | .inl (.sign u) => ![last u - 2 * R n m, P n + 1 - first u - 2 * R n m, 0, 0]
  | .inl (.clause c) =>
      ![P n + num c, D n m - num c, 3 + num c - 2 * R n m, 3 + (m : ℤ) - num c - 2 * R n m]
  | .inr _ => ![0, 0, 0, 0]

def q (y : Out n m) : Point := fun k => L y k + R n m

/-- Translate both lists. -/
def inner (F : Inc n m) [∀ c u, Decidable (F c u)] (x : Inner n m) : Point :=
  fun k => p F x k + R n m

def outer (y : Out n m) : Point := fun k => q y k + R n m

theorem all4 (f : Fin 4 → Prop) : (∀ k, f k) ↔ f 0 ∧ f 1 ∧ f 2 ∧ f 3 := by
  simp [Fin.forall_fin_succ]

theorem range4 (a b c d l r : ℤ) :
    (∀ k, l ≤ ![a,b,c,d] k ∧ ![a,b,c,d] k ≤ r) ↔
      (l ≤ a ∧ a ≤ r) ∧ (l ≤ b ∧ b ≤ r) ∧ (l ≤ c ∧ c ≤ r) ∧ (l ≤ d ∧ d ≤ r) := by
  rw [all4]
  rfl

variable (F : Inc n m) [∀ c u, Decidable (F c u)]

theorem p_range (x : Inner n m) : ∀ k, 0 ≤ p F x k ∧ p F x k ≤ R n m := by
  cases x with
  | lit u =>
    have hp := pos_range u
    have hl := label_range F u
    rw [p, range4]
    unfold H R N P at *
    omega
  | _ =>
    rw [p, range4]
    simp only [D, P, H, R, N, middle, num]
    omega

theorem lower_range (y : Out n m) : ∀ k, -(2 * R n m) ≤ L y k ∧ L y k ≤ R n m := by
  rcases y with (_ | _ | u | c) | t
  · rw [L, range4]
    unfold R N
    omega
  · rw [L, range4]
    unfold D P R N
    omega
  · have := pair_range u
    rw [L, range4]
    unfold R N P at *
    omega
  · rw [L, range4]
    unfold D P R N num
    omega
  · rw [L, range4]
    unfold R N
    omega

theorem q_range (y : Out n m) (k : Fin 4) : -R n m ≤ q y k ∧ q y k ≤ 2 * R n m := by
  have := lower_range y k
  unfold q
  omega

theorem inner_range (x : Inner n m) (k : Fin 4) :
    0 ≤ inner F x k ∧ inner F x k ≤ 3 * R n m := by
  have := p_range F x k
  unfold inner
  omega

theorem outer_range (y : Out n m) (k : Fin 4) :
    0 ≤ outer y k ∧ outer y k ≤ 3 * R n m := by
  have := q_range y k
  unfold outer
  omega

/-- The two tests for one cell, before the uniform translations. -/
def Cell (r : ℤ) (l v : Point) (a b : Prop) : Prop :=
  ((∀ k, l k ≤ v k) ↔ a) ∧ ((∀ k, v k ≤ l k + 2 * r) ↔ b)

theorem cell4 (r a b c d u v z w : ℤ) (A B : Prop) :
    Cell r ![a,b,c,d] ![u,v,z,w] A B ↔
      ((a ≤ u ∧ b ≤ v ∧ c ≤ z ∧ d ≤ w) ↔ A) ∧
      ((u ≤ a + 2*r ∧ v ≤ b + 2*r ∧ z ≤ c + 2*r ∧ w ≤ d + 2*r) ↔ B) := by
  rw [Cell, all4, all4]
  rfl

theorem zero_cells (x : Inner n m) :
    Cell (R n m) (L (.inl .zero : Out n m)) (p F x) (forward .zero x) (reverse (labelTest F) .zero x) := by
  cases x with
  | lit u =>
    have hp := pos_range u
    have hl := label_range F u
    rw [L, p, cell4]
    simp [forward, reverse]
    unfold H R N P at *
    omega
  | _ =>
    rw [L, p, cell4]
    simp [forward, reverse]
    simp only [D, P, H, R, N, middle, num]
    omega

theorem star_cells (x : Inner n m) :
    Cell (R n m) (L (.inl .star : Out n m)) (p F x) (forward .star x) (reverse (labelTest F) .star x) := by
  cases x with
  | lit u =>
    have hp := pos_range u
    have hl := label_range F u
    rw [L, p, cell4]
    simp [forward, reverse]
    unfold D H R N P at *
    omega
  | _ =>
    rw [L, p, cell4]
    simp [forward, reverse]
    simp only [D, P, H, R, N, middle, num]
    omega

theorem sign_cells (u : Lit n) (x : Inner n m) :
    Cell (R n m) (L (.inl (.sign u) : Out n m)) (p F x)
      (forward (.sign u) x) (reverse (labelTest F) (.sign u) x) := by
  have hu := pair_range u
  cases x with
  | lit v =>
    have hp := pos_range v
    have hl := label_range F v
    rw [L, p, cell4]
    simp [forward, reverse]
    rw [← lit_in_pair]
    unfold H R N P at *
    omega
  | mid i =>
    rw [L, p, cell4]
    simp [forward, reverse]
    rw [← mid_in_pair]
    unfold R N P middle num at *
    omega
  | _ =>
    rw [L, p, cell4]
    simp [forward, reverse]
    simp only [D, P, H, R, N, num] at *
    omega

/-- No contiguity assumption is needed for the forward clause test. -/
theorem clause_cells (c : Fin m) (x : Inner n m) :
    Cell (R n m) (L (.inl (.clause c) : Out n m)) (p F x)
      (forward (.clause c) x) (reverse (labelTest F) (.clause c) x) := by
  cases x with
  | lit u =>
    have hp := pos_range u
    have hl := label_range F u
    rw [L, p, cell4]
    simp [forward, reverse]
    rw [labelTest]
    unfold D H R N P num at *
    omega
  | _ =>
    rw [L, p, cell4]
    simp [forward, reverse]
    simp only [D, P, H, R, N, middle, num]
    omega

theorem extra_cells (t : Extra (Fin n) (Fin m)) (x : Inner n m) :
    Cell (R n m) (L (.inr t : Out n m)) (p F x) True True := by
  have hz : ∀ k, L (.inr t : Out n m) k = 0 := by rw [L, all4]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨iff_true_intro ?_, iff_true_intro ?_⟩
  · intro k
    rw [hz]
    exact (p_range F x k).1
  · intro k
    have := p_range F x k
    rw [hz]
    omega

/-- Both supports for the raw lower and upper tests, without any incidence hypothesis. -/
theorem raw_cells (y : Out n m) (x : Inner n m) :
    Cell (R n m) (L y) (p F x) (lower y x) (upper (labelTest F) y x) := by
  rcases y with (_ | _ | u | c) | t
  · exact zero_cells F x
  · exact star_cells F x
  · exact sign_cells F u x
  · exact clause_cells F c x
  · exact extra_cells F t x

/-- Without contiguity, only literal membership in the reverse clause columns changes. -/
theorem masks_hull (y : Out n m) (x : Inner n m) :
    ((∀ k, outer y k ≤ inner F x k + R n m) ↔ lower y x) ∧
    ((∀ k, inner F x k ≤ outer y k + R n m) ↔ upper (labelTest F) y x) := by
  have h := raw_cells F y x
  refine ⟨Iff.trans ?_ h.1, Iff.trans ?_ h.2⟩
  all_goals
    apply forall_congr'
    intro k
    unfold outer inner q
    omega

/-- The two directed support masks at every cell, including the padding. -/
theorem masks (hf : Contiguous F) (y : Out n m) (x : Inner n m) :
    ((∀ k, outer y k ≤ inner F x k + R n m) ↔ lower y x) ∧
    ((∀ k, inner F x k ≤ outer y k + R n m) ↔ upper F y x) := by
  have e : labelTest F = F := funext fun c => funext fun u => propext (label_exact F hf c u)
  simpa only [e] using masks_hull F y x

/-- The precise hypothesis needed by this table, with a converse. -/
theorem masks_iff_contiguous :
    (∀ (y : Out n m) (x : Inner n m),
      ((∀ k, outer y k ≤ inner F x k + R n m) ↔ lower y x) ∧
      ((∀ k, inner F x k ≤ outer y k + R n m) ↔ upper F y x)) ↔ Contiguous F := by
  refine ⟨?_, masks F⟩
  intro h
  apply (labels_iff_contiguous F).mp
  intro c u
  let y : Out n m := .inl (.clause c)
  let x : Inner n m := .lit u
  exact (masks_hull F y x).2.symm.trans (h y x).2

/-- A forbidden cell misses at least one inequality by one full unit. -/
theorem forbidden (hf : Contiguous F) (y : Out n m) (x : Inner n m) :
    (¬ lower y x ↔ ∃ k, inner F x k + R n m + 1 ≤ outer y k) ∧
    (¬ upper F y x ↔ ∃ k, outer y k + R n m + 1 ≤ inner F x k) := by
  rw [← (masks F hf y x).1, ← (masks F hf y x).2, not_forall, not_forall]
  constructor <;> apply exists_congr <;> intro k <;> omega

/-- Equality of the two constrained invertibility problems over an arbitrary field. -/
theorem coordinate_inverse_iff (K : Type*) [Field K] (hf : Contiguous F) :
    InversePair K (fun (y : Out n m) x => ∀ k, outer y k ≤ inner F x k + R n m)
      (fun y x => ∀ k, inner F x k ≤ outer y k + R n m) ↔
    InversePair K lower (upper F) := by
  have h₁ : (fun (y : Out n m) x => ∀ k, outer y k ≤ inner F x k + R n m) = lower :=
    funext fun y => funext fun x => propext (masks F hf y x).1
  have h₂ : (fun (y : Out n m) x => ∀ k, inner F x k ≤ outer y k + R n m) = upper F :=
    funext fun y => funext fun x => propext (masks F hf y x).2
  rw [h₁, h₂]

#print axioms lit_in_pair
#print axioms mid_in_pair
#print axioms p_range
#print axioms lower_range
#print axioms q_range
#print axioms inner_range
#print axioms outer_range
#print axioms zero_cells
#print axioms star_cells
#print axioms sign_cells
#print axioms clause_cells
#print axioms extra_cells
#print axioms raw_cells
#print axioms masks_hull
#print axioms masks
#print axioms masks_iff_contiguous
#print axioms forbidden
#print axioms coordinate_inverse_iff

end PTG.Coord
