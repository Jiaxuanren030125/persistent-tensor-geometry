import FixedLayout
import EventRanks
import Mathlib.Order.WellFounded

/-!
# Transporting the sorted ranks under one permutation

All first-pair weights are fixed. In the last pair the only movable
weights have digit two, and each such weight is unique. This lets the
rank argument use any fixed tie order for the remaining events.
-/

namespace PTG.Coord

namespace RankOrder

variable {E : Type} [Fintype E] [Encodable E] {d : ℕ}

theorem order_iff (f : E → ℤ) (hc : Fintype.card E = d) (x y : E) :
    index f hc x < index f hc y ↔
      f x < f y ∨ f x = f y ∧ Encodable.encode x < Encodable.encode y := by
  letI := LinearOrder.lift' (tag f) (tag_injective f)
  exact (monoEquivOfFin E hc).symm.lt_iff_lt.trans
    (Prod.Lex.toLex_lt_toLex (x := (f x, Encodable.encode x)) (y := (f y, Encodable.encode y)))

/-- Relabelling retains the rank of every event if only untied events move. -/
theorem transport (f g : E → ℤ) (hc : Fintype.card E = d) (π : Equiv.Perm E)
    (hw : ∀ x, f x = g (π x))
    (ht : ∀ x y, f x = f y → x ≠ y → π x = x) (x : E) :
    rank f hc x = rank g hc (π x) := by
  let e := ((index f hc).symm.trans π).trans (index g hc)
  have me : StrictMono e := by
    intro i j hij
    obtain ⟨i, rfl⟩ := (index f hc).surjective i
    obtain ⟨j, rfl⟩ := (index f hc).surjective j
    have hn : i ≠ j := fun he => hij.ne (congrArg _ he)
    change index g hc (π ((index f hc).symm (index f hc i))) <
      index g hc (π ((index f hc).symm (index f hc j)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, order_iff, ← hw, ← hw]
    rcases (order_iff _ _ _ _).mp hij with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, by rw [ht i j h hn, ht j i h.symm hn.symm]; exact h'⟩
  have me' : StrictMono e.symm := by
    intro i j hij
    exact me.lt_iff_lt.mp (by simpa using hij)
  have eq : e (index f hc x) = index f hc x := by
    refine le_antisymm (me'.le_iff_le.mp ?_) me.le_apply
    rw [Equiv.symm_apply_apply]
    exact me'.le_apply
  have he : index g hc (π x) = index f hc x := by simpa [e] using eq
  unfold rank
  rw [he]

end RankOrder

namespace Fixed

open PTG.Clause
open Ranked

abbrev X (m : ℕ) := Inner (nVar m) (nCla m)
abbrev Y (m : ℕ) := Out (nVar m) (nCla m)
abbrev All (m : ℕ) := Event (nVar m) (nCla m)
abbrev template (m : ℕ) : Wire m := Equiv.refl _

variable {m : ℕ}

def moving (z : Position m) : X m := .lit (vr z, false)

theorem moving_inj : Function.Injective (moving (m := m)) := by
  intro i j he
  exact vr_inj (congrArg Prod.fst (Slot.lit.inj he))

/-- Move just the negative signs of private variables. -/
def move (σ : Wire m) : X m → X m
  | .lit (v,false) =>
      match (finSumFinEquiv (m := m*3) (n := m*3*3)).symm v with
      | .inl _ => .lit (v,false)
      | .inr j => moving (σ (finProdFinEquiv.symm j))
  | x => x

@[simp] theorem move_moving (σ : Wire m) (z : Position m) :
    move σ (moving z) = moving (σ z) := by
  unfold moving
  simp only [vr, move, finSumFinEquiv_symm_apply_natAdd, Equiv.symm_apply_apply]
  rfl

theorem move_cases (σ : Wire m) (x : X m) : move σ x = x ∨ ∃ z, x = moving z := by
  cases x with
  | lit u =>
    obtain ⟨v, s⟩ := u
    cases s
    · rcases eitherVar v with ⟨j, rfl⟩ | ⟨z, rfl⟩
      · left; simp [move, vl]
      · exact .inr ⟨z, rfl⟩
    · exact .inl rfl
  | _ => exact .inl rfl

theorem move_cancel (σ : Wire m) (x : X m) : move σ.symm (move σ x) = x := by
  rcases move_cases σ x with h | ⟨z, rfl⟩
  · rcases move_cases σ.symm x with h' | ⟨z, rfl⟩
    · rw [h, h']
    · simp
  · simp

def permutation (σ : Wire m) : Equiv.Perm (X m) where
  toFun := move σ
  invFun := move σ.symm
  left_inv := move_cancel σ
  right_inv := move_cancel σ.symm

def permAll (σ : Wire m) : Equiv.Perm (All m) :=
  Equiv.sumCongr (permutation σ) (Equiv.refl _)

theorem two_moving (z : Position m) : priority (m*3) (moving z) = 2 := by
  simp [priority, moving, vr]

theorem moving_two (x : X m) (h : priority (m*3) x = 2) : ∃ z, x = moving z := by
  cases x with
  | lit u =>
    obtain ⟨v, s⟩ := u
    rcases eitherVar v with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · have hlt : j.val < m*3 := j.isLt
      simp [priority, vl, hlt] at h
    · cases s
      · exact ⟨z, rfl⟩
      · simp [priority] at h
  | _ => simp [priority] at h

theorem priority_move (σ : Wire m) (x : X m) :
    priority (m*3) x = priority (m*3) (move σ x) := by
  rcases move_cases σ x with h | ⟨z, rfl⟩
  · rw [h]
  · rw [move_moving, two_moving, two_moving]

theorem label_private (σ : Wire m) (z : Position m) :
    label (layout σ) (vr z,false) =
      (3 + num (cr (σ z)), 3 + (nCla m : ℤ) - num (cr (σ z))) := by
  have h : hits (layout σ) (vr z,false) = {cr (σ z)} := by
    ext c
    simp [atPrivate]
  simp [label, h]

theorem label_copy (σ : Wire m) (j : Copy m) (s : Bool) :
    label (layout σ) (vl j,s) = label (layout (template m)) (vl j,s) := by
  have he : hits (layout σ) (vl j,s) = hits (layout (template m)) (vl j,s) := by
    ext c; simp
  simp only [label, he]

theorem label_pos (σ : Wire m) (z : Position m) :
    label (layout σ) (vr z,true) = label (layout (template m)) (vr z,true) := by
  have he : hits (layout σ) (vr z,true) = hits (layout (template m)) (vr z,true) := by
    ext c; simp [atPrivate]
  simp only [label, he]

theorem same_first {v c : ℕ} (f g : Inc v c)
    [∀ i u, Decidable (f i u)] [∀ i u, Decidable (g i u)] (cut : ℕ)
    (k : Fin 4) (hk : k < 2) (e : Event v c) :
    weight cut f k e = weight cut g k e := by
  cases e with
  | inr y => rw [weight, weight]
  | inl x =>
    have he : k = 0 ∨ k = 1 := by omega
    rw [weight, weight]
    rcases he with rfl | rfl <;> cases x <;> rw [p, p] <;> rfl

theorem first_keys (σ : Wire m) (k : Fin 4) (hk : k < 2) (e : All m) :
    weight (m*3) (layout σ) k e = weight (m*3) (layout (template m)) k e :=
  same_first _ _ _ _ hk e

theorem last_points (σ : Wire m) (k : Fin 4) (hk : 2 ≤ k) (x : X m) :
    p (layout σ) x k = p (layout (template m)) (move σ x) k := by
  cases x with
  | lit u =>
    obtain ⟨v, s⟩ := u
    have he : k = 2 ∨ k = 3 := by omega
    rcases eitherVar v with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · have h : move σ (.lit (vl j,s)) = .lit (vl j,s) := by cases s <;> simp [move, vl]
      rw [h, p, p, label_copy]
    · cases s
      · change p (layout σ) (moving z) k = _
        rw [show move σ (.lit (vr z,false)) = moving (σ z) from move_moving σ z]
        rcases he with rfl | rfl <;> simp [moving, p, label_private, template]
      · change p (layout σ) (.lit (vr z,true)) k = p (layout (template m)) (.lit (vr z,true)) k
        rw [p, p, label_pos]
  | _ => rfl

theorem last_keys (σ : Wire m) (k : Fin 4) (hk : 2 ≤ k) (e : All m) :
    weight (m*3) (layout σ) k e =
      weight (m*3) (layout (template m)) k (permAll σ e) := by
  cases e with
  | inl x =>
    change _ = weight (m*3) (layout (template m)) k (.inl (move σ x))
    rw [weight, weight, last_points σ k hk, priority_move σ x]
  | inr y => rfl

theorem moving_key_inj (σ : Wire m) (k : Fin 4) (hk : 2 ≤ k) :
    Function.Injective (fun z => p (layout σ) (moving z) k) := by
  intro z w h
  apply σ.injective
  apply cr_inj
  have he : num (cr (σ z)) = num (cr (σ w)) := by
    have hk' : k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl <;> simp [moving, p, label_private] at h <;> exact h
  apply Fin.ext
  unfold num at he
  omega

theorem untied (σ : Wire m) (k : Fin 4) (hk : 2 ≤ k) (z : Position m) (e : All m)
    (h : weight (m*3) (layout σ) k (.inl (moving z)) = weight (m*3) (layout σ) k e) :
    e = .inl (moving z) := by
  rw [weight, two_moving] at h
  cases e with
  | inl x =>
    rw [weight] at h
    have hp := priority_range (m*3) x
    obtain ⟨w, rfl⟩ := moving_two x (by omega)
    rw [two_moving] at h
    have hw : p (layout σ) (moving w) k = p (layout σ) (moving z) k := by omega
    rw [moving_key_inj σ k hk hw]
  | inr y =>
    rw [weight] at h
    split at h <;> omega

theorem tied_fixed (σ : Wire m) (k : Fin 4) (hk : 2 ≤ k) (e f : All m)
    (he : weight (m*3) (layout σ) k e = weight (m*3) (layout σ) k f)
    (hne : e ≠ f) : permAll σ e = e := by
  cases e with
  | inr y => rfl
  | inl x =>
    rcases move_cases σ x with h | ⟨z, rfl⟩
    · exact congrArg Sum.inl h
    · exact (hne (untied σ k hk z f he).symm).elim

local instance : Encodable (Inner (nVar m) (nCla m)) :=
  Encodable.ofEquiv _ (Slot.proxyTypeEquiv (V m) (C m)).symm
local instance : Encodable (Core (nVar m) (nCla m)) :=
  Encodable.ofEquiv _ (Row.proxyTypeEquiv (V m) (C m)).symm

theorem first_rank (σ : Wire m) (k : Fin 4) (hk : k < 2) (e : All m) :
    rank (m*3) (layout σ) k e = rank (m*3) (layout (template m)) k e := by
  unfold rank
  rw [funext (first_keys σ k hk)]

theorem last_rank (σ : Wire m) (k : Fin 4) (hk : 2 ≤ k) (e : All m) :
    rank (m*3) (layout σ) k e = rank (m*3) (layout (template m)) k (permAll σ e) :=
  RankOrder.transport _ _ (count (nVar m) (nCla m)) (permAll σ)
    (last_keys σ k hk) (tied_fixed σ k hk) e

#print axioms RankOrder.transport
#print axioms move_cancel
#print axioms label_private
#print axioms untied
#print axioms first_rank
#print axioms last_rank

end Fixed
end PTG.Coord
