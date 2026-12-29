import HookDescent.Core

/-!
# Finite maps supported on prescribed overlaps

Only the indicated weighted entries must be natural. The supports on
each side are separated at the return scale, so only diagonal entries
of the two matrix products are tested.
-/

noncomputable section
open scoped DirectSum
namespace HookDescent.Weighted

universe u
variable {D X Y : Type} {K : Type u} [Field K]
variable {U : X → Support D} {V : Y → Support D}
variable {T : Shift D} {p q : Grade D}

def Compatible (U : X → Support D) (V : Y → Support D) (T : Shift D)
    (w : X → Y → K) : Prop :=
  ∀ (p q : Grade D), p ≤ q → ∀ i j, w i j ≠ 0 → (U i).live p → (V j).live (T q) →
    (U i).live q ∧ (V j).live (T p)

def Returns (U : X → Support D) (V : Y → Support D) (T : Shift D)
    (w : X → Y → K) : Prop :=
  ∀ (p : Grade D) i k, (U i).live p → (U k).live (T (T p)) →
    i = k ∧ ∀ j, w i j ≠ 0 → (V j).live (T p)

variable [Fintype X] [Fintype Y]
variable {w : X → Y → K} {v : Y → X → K}

def total (U : X → Support D) (p : Grade D) (w : X → Y → K) (j : Y) :
    Fiber K U p →ₗ[K] K :=
  ∑ i, w i j • ((Slot K ((U i).live p)).subtype.comp
    (DirectSum.component K X (fun t => ↥(Slot K ((U t).live p))) i))

omit [Fintype Y] in
theorem total_apply (x : Fiber K U p) (j : Y) :
    total U p w j x = ∑ i, w i j * (x i).val := by
  unfold total
  rw [LinearMap.sum_apply]
  rfl

open Classical in
def applyAt (U : X → Support D) (V : Y → Support D) (T : Shift D)
    (w : X → Y → K) (p : Grade D) : Fiber K U p →ₗ[K] Fiber K V (T p) :=
  (DirectSum.linearEquivFunOnFintype K Y
    (fun j => ↥(Slot K ((V j).live (T p))))).symm.toLinearMap.comp <|
    LinearMap.pi fun j =>
      (keep K True ((V j).live (T p))).comp <|
        (slotEquiv (K := K) trivial).symm.toLinearMap.comp (total U p w j)

theorem entry (w : X → Y → K) (x : Fiber K U p) {j : Y} (hj : (V j).live (T p)) :
    (applyAt U V T w p x j).val = ∑ i, w i j * (x i).val :=
  (keep_live hj ((slotEquiv (K := K) trivial).symm (total U p w j x))).trans (total_apply x j)

def induce (h : Compatible U V T w) : Natural K U V T where
  app := applyAt U V T w
  natural {p q} hpq x := by
    apply DFinsupp.ext
    intro j
    by_cases hj : (V j).live (T q)
    · apply Subtype.ext
      rw [entry w _ hj, move_apply, keep_live hj]
      by_cases he : (V j).live (T p)
      · rw [entry w _ he]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hw : w i j = 0
        · rw [hw, zero_mul, zero_mul]
        rw [move_apply]
        by_cases hi : (U i).live p
        · rw [keep_live (h p q hpq i j hw hi hj).1]
        · rw [slot_dead hi (x i), map_zero]
          rfl
      · rw [(applyAt U V T w p x j).property he]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hw : w i j = 0
        · rw [hw, zero_mul]
        have hi : ¬ (U i).live p := fun e => he (h p q hpq i j hw e hj).2
        rw [move_apply, slot_dead hi (x i), map_zero]
        exact mul_zero _
    · exact (slot_dead hj _).trans (slot_dead hj _).symm

theorem entry_return (r : Returns U V T w) {k : X} (hk : (U k).live (T (T p)))
    (x : Fiber K U p) (j : Y) : (applyAt U V T w p x j).val = w k j * (x k).val := by
  by_cases hj : (V j).live (T p)
  · rw [entry w x hj]
    classical
    apply Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
    intro i _ hi
    rw [(x i).property (fun h => hi (r p i k h hk).1), mul_zero]
  · rw [(applyAt U V T w p x j).property hj]
    by_cases hi : (U k).live p
    · have z : w k j = 0 := by_contra fun hw => hj ((r p k k hi hk).2 j hw)
      rw [z, zero_mul]
    · rw [(x k).property hi, mul_zero]

theorem induce_return (h : Compatible U V T w) (g : Compatible V U T v)
    (r : Returns U V T w) (hT : T.Extensive)
    (hc : ∀ k, ∑ j, v j k * w k j = 1) :
    (induce g).comp (induce h) = Natural.eta K U (Shift.extensive_comp hT hT) := by
  apply Natural.ext
  intro p x
  change applyAt V U T v (T p) (applyAt U V T w p x) =
    move K U ((hT p).trans (hT (T p))) x
  apply DFinsupp.ext
  intro k
  by_cases hk : (U k).live (T (T p))
  · apply Subtype.ext
    rw [entry v _ hk, move_apply, keep_live hk]
    calc
      _ = ∑ j, (v j k * w k j) * (x k).val := by
        apply Finset.sum_congr rfl
        intro j _
        rw [entry_return r hk, mul_assoc]
      _ = (x k).val := by rw [← Finset.sum_mul, hc, one_mul]
  · exact (slot_dead hk _).trans (slot_dead hk _).symm

def witness (h : Compatible U V T w) (g : Compatible V U T v)
    (r : Returns U V T w) (s : Returns V U T v) (hT : T.Extensive)
    (hc : ∀ i, ∑ j, v j i * w i j = 1) (hd : ∀ j, ∑ i, w i j * v j i = 1) :
    Interleaving K U V T T where
  hT := hT
  hS := hT
  f := induce h
  g := induce g
  left := induce_return h g r hT hc
  right := induce_return g h s hT hd

end HookDescent.Weighted

end

/-!
# A two-coordinate rank obstruction

Two distinct summands which survive the return map cannot both pass through
a one-summand intermediate diagram. The proof only uses linearity and one
return equation.
-/

noncomputable section
open scoped DirectSum
namespace HookDescent

universe u
variable {D X Y : Type} {K : Type u} [Field K]
variable {U : X → Support D} {V : Unit → Support D}
variable {T S : Shift D} {p q : Grade D}

section Generator

variable [DecidableEq X]

def gen (K : Type u) [Field K] (U : X → Support D) (i : X)
    (h : (U i).live p) : Fiber K U p :=
  DirectSum.lof K X _ i ⟨1, fun hn => (hn h).elim⟩

theorem gen_self (K : Type u) [Field K] (i : X) (h : (U i).live p) :
    (gen K U i h i).val = 1 := by
  unfold gen
  rw [DirectSum.lof_apply]

theorem gen_other (K : Type u) [Field K] {i j : X} (h : (U i).live p) (hne : i ≠ j) :
    (gen K U i h j).val = 0 := by
  unfold gen
  rw [DirectSum.apply_eq_component K, DirectSum.component.of, dif_neg hne]
  rfl

theorem gen_survives (K : Type u) [Field K] (i : X)
    (hp : (U i).live p) (hq : (U i).live q) (h : p ≤ q) :
    (move K U h (gen K U i hp) i).val = 1 :=
  (keep_live hq _).trans (gen_self K i hp)

end Generator

theorem two_through_at_most_one {W : Y → Support D} (k : Y)
    (hk : ∀ t, (W t).live (T p) → t = k) (K : Type u) [Field K] (i j : X) (hne : i ≠ j)
    (hi : (U i).live p) (hj : (U j).live p)
    (hi' : (U i).live (S (T p))) (hj' : (U j).live (S (T p))) :
    ¬ Nonempty (Interleaving K U W T S) := by
  classical
  rintro ⟨w⟩
  let x := gen K U i hi
  let y := gen K U j hj
  let a := (w.f.app p x k).val
  let b := (w.f.app p y k).val
  have e : b • w.f.app p x = a • w.f.app p y := by
    apply DFinsupp.ext
    intro t
    by_cases ht : t = k
    · subst t
      apply Subtype.ext
      exact mul_comm b a
    · have dead : ¬ (W t).live (T p) := fun a => ht (hk t a)
      exact (slot_dead dead _).trans (slot_dead dead _).symm
  have l := (w.hT p).trans (w.hS (T p))
  have z := congrArg (w.g.app (T p)) e
  rw [map_smul, map_smul, w.return_left, w.return_left] at z
  have zi := congrArg (fun v : Fiber K U (S (T p)) => (v i).val) z
  change b * (move K U l x i).val = a * (move K U l y i).val at zi
  have hxi : (move K U l x i).val = 1 := gen_survives K i hi hi' l
  have hyi : (move K U l y i).val = 0 := (keep_live hi' _).trans (gen_other K hj hne.symm)
  rw [hxi, hyi, mul_one, mul_zero] at zi
  have hy : w.f.app p y = 0 := by
    apply DFinsupp.ext
    intro t
    by_cases ht : t = k
    · subst t
      exact Subtype.ext zi
    · exact slot_dead (fun a => ht (hk t a)) _
  have ret := w.return_left p y
  rw [hy, map_zero] at ret
  have hjy : (move K U l y j).val = 1 := gen_survives K j hj hj' l
  rw [← ret] at hjy
  exact zero_ne_one hjy

theorem two_through_one (K : Type u) [Field K] (i j : X) (hne : i ≠ j)
    (hi : (U i).live p) (hj : (U j).live p)
    (hi' : (U i).live (S (T p))) (hj' : (U j).live (S (T p))) :
    ¬ Nonempty (Interleaving K U V T S) :=
  two_through_at_most_one (W := V) () (fun t _ => Subsingleton.elim t ()) K i j hne hi hj hi' hj'

theorem through_dead {W : Y → Support D} (K : Type u) [Field K] (i : X)
    (hi : (U i).live p) (hi' : (U i).live (S (T p)))
    (dead : ∀ j, ¬ (W j).live (T p)) :
    ¬ Nonempty (Interleaving K U W T S) := by
  classical
  rintro ⟨w⟩
  have z : w.f.app p (gen K U i hi) = 0 :=
    DFinsupp.ext fun t => slot_dead (dead t) _
  have ret := w.return_left p (gen K U i hi)
  rw [z, map_zero] at ret
  have h := gen_survives K i hi hi' ((w.hT p).trans (w.hS (T p)))
  rw [← ret] at h
  exact zero_ne_one h

/-- The empty family is the zero diagram. -/
def empty (D : Type) : Empty → Support D := fun x => x.elim

theorem survives_zero (K : Type u) [Field K] (i : X)
    (hi : (U i).live p) (hi' : (U i).live (S (T p))) :
    ¬ Nonempty (Interleaving K U (empty D) T S) :=
  through_dead (W := empty D) K i hi hi' (fun j => j.elim)

end HookDescent

end
