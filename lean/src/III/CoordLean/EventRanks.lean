import FourCoordinates
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Encodable.Basic

/-!
# Finite ranks of coordinate events

Sort all points and tests of one axis together. Keys are integers. The
fixed encoding breaks any residual ties. All definitions in this file are
computable. Ranks start at zero.
-/

namespace PTG.Coord

namespace RankOrder

variable {E : Type} [Fintype E] [Encodable E] {d : ℕ}

def tag (f : E → ℤ) (x : E) : ℤ ×ₗ ℕ := toLex (f x, Encodable.encode x)

omit [Fintype E] in
theorem tag_injective (f : E → ℤ) : Function.Injective (tag f) := by
  intro i j e
  exact Encodable.encode_injective (congrArg (fun t => (ofLex t).2) e)

def index (f : E → ℤ) (hc : Fintype.card E = d) : E ≃ Fin d :=
  letI := LinearOrder.lift' (tag f) (tag_injective f)
  (monoEquivOfFin E hc).symm.toEquiv

def rank (f : E → ℤ) (hc : Fintype.card E = d) (x : E) : ℤ :=
  ((index f hc x).val : ℤ)

variable (f : E → ℤ) (hc : Fintype.card E = d)

theorem rank_range (x : E) : 0 ≤ rank f hc x ∧ rank f hc x < d := by
  unfold rank
  omega

theorem rank_injective : Function.Injective (rank f hc) := by
  intro x y h
  apply (index f hc).injective
  apply Fin.ext
  unfold rank at h
  omega

theorem rank_surj (j : ℤ) (hj : 0 ≤ j) (hd : j < d) : ∃ x, rank f hc x = j := by
  let i : Fin d := ⟨j.toNat, by omega⟩
  refine ⟨(index f hc).symm i, ?_⟩
  rw [rank, Equiv.apply_symm_apply]
  exact Int.toNat_of_nonneg hj

theorem rank_lt {x y : E} (h : f x < f y) : rank f hc x < rank f hc y := by
  letI := LinearOrder.lift' (tag f) (tag_injective f)
  have hxy : x < y := (Prod.Lex.toLex_lt_toLex (x := (f x, Encodable.encode x))
    (y := (f y, Encodable.encode y))).mpr (.inl h)
  have hi : index f hc x < index f hc y := (monoEquivOfFin E hc).symm.strictMono hxy
  unfold rank
  omega

theorem rank_adjacent {x y : E} (h : f x < f y)
    (hu : ∀ z, f x ≤ f z → f z ≤ f y → z = x ∨ z = y) :
    rank f hc y = rank f hc x + 1 := by
  have h₀ := rank_lt f hc h
  have h₁ := rank_range f hc x
  have h₂ := rank_range f hc y
  by_contra H
  obtain ⟨z, hz⟩ := rank_surj f hc (rank f hc x + 1) (by omega) (by omega)
  have hxz : f x ≤ f z := le_of_not_gt fun h' => by
    have := rank_lt f hc h'
    omega
  have hzy : f z ≤ f y := le_of_not_gt fun h' => by
    have := rank_lt f hc h'
    omega
  rcases hu z hxz hzy with rfl | rfl <;> omega

end RankOrder

namespace Ranked

open PTG.Clause

variable {n m : ℕ}

abbrev Event (n m : ℕ) := Inner n m ⊕ Out n m

local instance : Encodable (Inner n m) :=
  Encodable.ofEquiv _ (Slot.proxyTypeEquiv (Fin n) (Fin m)).symm
local instance : Encodable (Core n m) :=
  Encodable.ofEquiv _ (Row.proxyTypeEquiv (Fin n) (Fin m)).symm

theorem count (n m : ℕ) : Fintype.card (Event n m) = 2 * N n m := by
  rw [Fintype.card_sum, card_inner, card_outer]
  omega

/-- The star and clause partners go first in a tie. The special e goes last.
The priority of private negative literals is set independently of their keys. -/
def priority (cut : ℕ) : Inner n m → ℤ
  | .e => 4
  | .f | .pre _ => 1
  | .lit u => if cut ≤ u.1.val ∧ u.2 = false then 2 else 3
  | _ => 3

theorem priority_range (cut : ℕ) (x : Inner n m) :
    1 ≤ priority cut x ∧ priority cut x ≤ 4 := by
  cases x <;> simp [priority]
  split <;> omega

/-- The final digit encodes lower test (0), point (1 to 4), upper test (5). -/
def weight (cut : ℕ) (F : Inc n m) [∀ c u, Decidable (F c u)] (k : Fin 4) : Event n m → ℤ
  | .inl x => 6 * p F x k + priority cut x
  | .inr y => if L y k < 0 then 6 * (L y k + 2 * R n m) + 5 else 6 * L y k

variable (cut : ℕ) (F : Inc n m) [∀ c u, Decidable (F c u)] (k : Fin 4)

def rank := RankOrder.rank (weight cut F k) (count n m)

theorem rank_range (e : Event n m) :
    0 ≤ rank cut F k e ∧ rank cut F k e < 2 * (N n m : ℤ) := by
  have := RankOrder.rank_range (weight cut F k) (count n m) e
  unfold rank
  omega

theorem rank_injective : Function.Injective (rank cut F k) :=
  RankOrder.rank_injective (weight cut F k) (count n m)

theorem rank_surj (j : ℤ) (hj : 0 ≤ j) (hd : j < 2 * (N n m : ℤ)) :
    ∃ e, rank cut F k e = j :=
  RankOrder.rank_surj (weight cut F k) (count n m) j hj (by omega)

theorem rank_lt {x y : Event n m} (h : weight cut F k x < weight cut F k y) :
    rank cut F k x < rank cut F k y :=
  RankOrder.rank_lt (weight cut F k) (count n m) h

theorem adjacent {x y : Event n m} (h : weight cut F k x < weight cut F k y)
    (hu : ∀ z, weight cut F k x ≤ weight cut F k z → weight cut F k z ≤ weight cut F k y →
      z = x ∨ z = y) :
    rank cut F k y = rank cut F k x + 1 :=
  RankOrder.rank_adjacent (weight cut F k) (count n m) h hu

/-- Point coordinates are in the middle band. -/
def a (r : ℤ) (x : Inner n m) : Point := fun k => r + rank cut F k (.inl x)

/-- Lower test coordinates are above all points and upper test coordinates below all points. -/
def b (r : ℤ) (y : Out n m) : Point := fun k =>
  (if L y k < 0 then 0 else 2 * r) + rank cut F k (.inr y)

def value (r : ℤ) (e : Event n m) : Point := Sum.elim (a cut F r) (b cut F r) e

variable {r : ℤ}

theorem value_range (hr : 2 * (N n m : ℤ) ≤ r) (e : Event n m) :
    0 ≤ value cut F r e k ∧ value cut F r e k < 3 * r := by
  have := rank_range cut F k e
  cases e with
  | inl x =>
    change 0 ≤ r + rank cut F k (.inl x) ∧ r + rank cut F k (.inl x) < 3*r
    omega
  | inr y =>
    simp only [value, Sum.elim_inr, b]
    split <;> omega

theorem residue (hr : 2 * (N n m : ℤ) ≤ r) (e : Event n m) :
    value cut F r e k % r = rank cut F k e := by
  have h := rank_range cut F k e
  have hm : rank cut F k e % r = rank cut F k e := Int.emod_eq_of_lt h.1 (h.2.trans_le hr)
  cases e with
  | inl x =>
    change (r + rank cut F k (.inl x)) % r = _
    rw [add_comm, Int.add_emod_right, hm]
  | inr y =>
    simp only [value, Sum.elim_inr, b]
    split
    · simpa using hm
    · rw [add_comm, Int.add_mul_emod_self_right, hm]

theorem residue_injective (hr : 2 * (N n m : ℤ) ≤ r) :
    Function.Injective (fun e => value cut F r e k % r) := by
  intro e f h
  simp only [residue cut F k hr] at h
  exact rank_injective cut F k h

theorem distinct (hr : 2 * (N n m : ℤ) ≤ r) :
    Function.Injective (fun e => value cut F r e k) := by
  intro e f h
  exact residue_injective cut F k hr (congrArg (· % r) h)

theorem complete (hr : 2 * (N n m : ℤ) ≤ r) (j : ℤ) :
    (∃ e, value cut F r e k % r = j) ↔ 0 ≤ j ∧ j < 2 * (N n m : ℤ) := by
  simp only [residue cut F k hr]
  constructor
  · rintro ⟨e, rfl⟩
    exact rank_range cut F k e
  · exact fun h => rank_surj cut F k j h.1 h.2

#print axioms count
#print axioms rank_lt
#print axioms adjacent
#print axioms value_range
#print axioms residue_injective
#print axioms complete
#print axioms distinct

end Ranked
end PTG.Coord
