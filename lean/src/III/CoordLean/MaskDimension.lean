import CoordLabels
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Finset.Card

/-!
# A dimension obstruction intrinsic to the two masks

Two distinct clauses force changes of both signs on two axes each.
No matrix assumption and no satisfiability assumption are required.
In exactly four dimensions every clause coordinate is distinct on every
axis. The integer radius must therefore grow with the number of clauses.
-/

namespace PTG.Coord

open PTG.Clause

variable {n m : ℕ} {I A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]

/-- The same masks, now with no restriction on the coordinate range or number of axes. -/
def Realizes (F : Inc n m) (t : A) (u : Inner n m → I → A) (v : Out n m → I → A) : Prop :=
  ∀ y x, ((∀ i, v y i ≤ u x i + t) ↔ lower y x) ∧
    ((∀ i, u x i ≤ v y i + t) ↔ upper F y x)

theorem increases {t : A} {x d y z : I → A}
    (hy : ∀ k, y k ≤ x k + t) (hz : ∀ k, x k ≤ z k + t)
    (hy' : ¬ ∀ k, x k ≤ y k + t) (hz' : ¬ ∀ k, z k ≤ x k + t)
    (hdy : ∀ k, d k ≤ y k + t) (hdz : ∀ k, z k ≤ d k + t) :
    ∃ i j, i ≠ j ∧ y i < z i ∧ y j < z j := by
  obtain ⟨i, hi⟩ := not_forall.mp hz'
  obtain ⟨j, hj⟩ := not_forall.mp hy'
  refine ⟨i, j, ?_, (hy i).trans_lt (lt_of_not_ge hi),
    lt_of_add_lt_add_right ((lt_of_not_ge hj).trans_le (hz j))⟩
  rintro rfl
  have hxd : x i < d i := lt_of_add_lt_add_right ((lt_of_not_ge hi).trans_le (hdz i))
  exact hj (hxd.le.trans (hdy i))

variable {F : Inc n m} {t : A} {u : Inner n m → I → A} {v : Out n m → I → A}

def clausePoint (v : Out n m → I → A) (c : Fin m) := v (.inl (.clause c))

/-- For c < d the post slot at c and pre slot at d witness the opposite changes. -/
theorem forced_changes (h : Realizes F t u v) {c d : Fin m} (hcd : c < d) :
    (∃ i j, i ≠ j ∧ clausePoint v c i < clausePoint v d i ∧
      clausePoint v c j < clausePoint v d j) ∧
    (∃ i j, i ≠ j ∧ clausePoint v d i < clausePoint v c i ∧
      clausePoint v d j < clausePoint v c j) := by
  let C : Out n m := .inl (.clause c)
  let D : Out n m := .inl (.clause d)
  constructor
  · exact increases (x := u (.post c)) (d := u .d)
      ((h C (.post c)).1.mpr rfl) ((h D (.post c)).2.mpr hcd)
      (fun he => lt_irrefl c ((h C (.post c)).2.mp he))
      (fun he => hcd.ne ((h D (.post c)).1.mp he))
      ((h C .d).2.mpr trivial) ((h D .d).1.mpr trivial)
  · exact increases (x := u (.pre d)) (d := u .d)
      ((h D (.pre d)).1.mpr rfl) ((h C (.pre d)).2.mpr hcd)
      (fun he => lt_irrefl d ((h D (.pre d)).2.mp he))
      (fun he => hcd.ne' ((h C (.pre d)).1.mp he))
      ((h D .d).2.mpr trivial) ((h C .d).1.mpr trivial)

variable [Fintype I]

theorem change_count (h : Realizes F t u v) {c d : Fin m} (hcd : c < d) :
    4 ≤ Fintype.card I ∧
    (Fintype.card I = 4 → ∀ k, clausePoint v c k ≠ clausePoint v d k) := by
  classical
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, hkl, hk, hl⟩⟩ := forced_changes h hcd
  have hik : i ≠ k := by rintro rfl; exact hi.not_ge hk.le
  have hil : i ≠ l := by rintro rfl; exact hi.not_ge hl.le
  have hjk : j ≠ k := by rintro rfl; exact hj.not_ge hk.le
  have hjl : j ≠ l := by rintro rfl; exact hj.not_ge hl.le
  let s : Finset I := {i,j,k,l}
  have hs : s.card = 4 := by simp [s, hij, hik, hil, hjk, hjl, hkl]
  refine ⟨hs ▸ Finset.card_le_univ s, ?_⟩
  intro hc a
  have he : s = Finset.univ := Finset.eq_univ_of_card s (hs.trans hc.symm)
  have ha : a ∈ s := he.symm ▸ Finset.mem_univ a
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact hi.ne
  · exact hj.ne
  · exact hk.ne'
  · exact hl.ne'

theorem four_necessary (h : Realizes F t u v) (hm : 2 ≤ m) : 4 ≤ Fintype.card I :=
  (change_count h (c := ⟨0, by omega⟩) (d := ⟨1, by omega⟩) Nat.zero_lt_one).1

theorem clause_injective (h : Realizes F t u v) (hi : Fintype.card I = 4) (k : I) :
    Function.Injective (fun c => clausePoint v c k) := by
  intro c d hcd
  rcases lt_trichotomy c d with e | e | e
  · exact ((change_count h e).2 hi k hcd).elim
  · exact e
  · exact ((change_count h e).2 hi k hcd.symm).elim

/-- The common d confines every clause coordinate to an interval of 2t+1 integers. -/
theorem integer_radius {u : Inner n m → I → ℤ} {v : Out n m → I → ℤ} {t : ℤ}
    (h : Realizes F t u v) (hi : Fintype.card I = 4) : (m : ℤ) ≤ 2 * t + 1 := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have ht : 0 ≤ t := by
    have := (h (.inl .zero) .e).1.mpr trivial k
    have := (h (.inl .zero) .e).2.mpr trivial k
    omega
  have bounds (c : Fin m) :
      0 ≤ clausePoint v c k - u .d k + t ∧ clausePoint v c k - u .d k + t < 2*t+1 := by
    have := (h (.inl (.clause c)) .d).1.mpr trivial k
    have := (h (.inl (.clause c)) .d).2.mpr trivial k
    unfold clausePoint
    omega
  let f : Fin m → Fin (2*t+1).toNat := fun c =>
    ⟨(clausePoint v c k - u .d k + t).toNat, by have := bounds c; omega⟩
  have hf : Function.Injective f := by
    intro c d he
    apply clause_injective h hi k
    change clausePoint v c k = clausePoint v d k
    have hval := congrArg Fin.val he
    simp only [f] at hval
    have := bounds c
    have := bounds d
    omega
  have hm := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hm
  omega

#print axioms forced_changes
#print axioms change_count
#print axioms four_necessary
#print axioms clause_injective
#print axioms integer_radius

end PTG.Coord
