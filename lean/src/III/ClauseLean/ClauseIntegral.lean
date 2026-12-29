import ClauseInverse
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A single integral square certificate

The special forward witness admits a particularly simple kernel basis.
This avoids a basis search over the field and gives two inverse integral
matrices that can be reduced to every ring. Conversely one may reduce
any solution over a nontrivial commutative ring modulo a maximal ideal.
-/

namespace PTG.Clause

open Matrix

variable {V C : Type}

section Kernel

/-- Coordinates left free after solving the constrained forward rows. -/
def freeSlot (t : V → Bool) : Extra V C → Slot V C
  | .inl _ => .d
  | .inr (.inl i) => .lit (i, t i)
  | .inr (.inr c) => .post c

variable (R : Type*) [Ring R] [DecidableEq V] [LinearOrder C]

/-- Read the free coordinates. -/
def extractFree (t : V → Bool) : Matrix (Extra V C) (Slot V C) R :=
  Matrix.of fun j x => if x = freeSlot t j then 1 else 0

/-- Extend those coordinates to a vector in the kernel of the old rows.
The distinguished free coordinate gives `d - e + f - ∑ pre`.
A variable gives `lit(i,t(i)) - e + f`. A clause gives `post - pre`. -/
def kernelColumns (t : V → Bool) : Matrix (Slot V C) (Extra V C) R :=
  Matrix.of fun x j => match j with
  | .inl _ => match x with
    | .d | .f => 1
    | .e | .pre _ => -1
    | _ => 0
  | .inr (.inl i) => match x with
    | .lit u => if u = (i, t i) then 1 else 0
    | .e => -1
    | .f => 1
    | _ => 0
  | .inr (.inr c) => match x with
    | .post i => if i = c then 1 else 0
    | .pre i => if i = c then -1 else 0
    | _ => 0

variable [Fintype V] [Fintype C]

theorem extract_mul {Y : Type} (t : V → Bool) (T : Matrix (Slot V C) Y R)
    (j : Extra V C) (y : Y) :
    (extractFree (C := C) R t * T) j y = T (freeSlot t j) y := by
  simp [Matrix.mul_apply, extractFree, ite_mul]

theorem kernel_read (t : V → Bool) :
    extractFree (C := C) R t * kernelColumns (C := C) R t = 1 := by
  ext j k
  rw [extract_mul]
  rcases j with ⟨⟩ | i | c <;> rcases k with ⟨⟩ | v | d <;>
    simp [freeSlot, kernelColumns, Matrix.one_apply]
  by_cases h : i = v <;> simp [h]

theorem kernel_zero (t : V → Bool) :
    encodeA (C := C) R t * kernelColumns (C := C) R t = 0 := by
  ext y j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  cases y with
  | zero =>
    rcases j with ⟨⟩ | i | c <;> simp [sum_slot, encodeA, kernelColumns, mul_ite]
  | star =>
    rcases j with ⟨⟩ | i | c <;> simp [sum_slot, encodeA, kernelColumns]
  | sign u =>
    change (∑ x, (if x = pivot t u then (1 : R) else 0) * kernelColumns R t x j) = 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hu : t u.1 = u.2
    · rcases j with ⟨⟩ | i | c <;> simp [pivot, hu, kernelColumns]
    · have hne (i : V) : u ≠ (i, t i) := by
        intro h
        subst u
        exact hu rfl
      rcases j with ⟨⟩ | i | c <;> simp [pivot, hu, kernelColumns, hne]
  | clause c =>
    rcases j with ⟨⟩ | i | d <;>
      simp only [sum_slot, encodeA, kernelColumns, Matrix.of_apply, ite_mul, one_mul, zero_mul] <;>
      simp
    split <;> simp

end Kernel

section Explicit

/-- A free-coordinate section and a right inverse determine both square matrices. -/
theorem complete_explicit {R : Type*} [CommRing R] {X Y J : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
    (A : Matrix Y X R) (B : Matrix X Y R) (E : Matrix J X R) (W : Matrix X J R)
    (hc : Fintype.card X = Fintype.card (Y ⊕ J))
    (hab : A * B = 1) (haw : A * W = 0) (hew : E * W = 1) :
    fromRows A (E - E * B * A) * fromCols B W = 1 ∧
    fromCols B W * fromRows A (E - E * B * A) = 1 := by
  have hb : (E - E * B * A) * B = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc _ A B, hab, Matrix.mul_one, sub_self]
  have hw : (E - E * B * A) * W = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc _ A W, haw, Matrix.mul_zero, sub_zero, hew]
  have hfull : fromRows A (E - E * B * A) * fromCols B W = 1 := by
    rw [fromRows_mul_fromCols, hab, haw, hb, hw, fromBlocks_one]
  exact ⟨hfull, (Matrix.mul_eq_one_comm_of_card_eq X (Y ⊕ J) R hc).mpr hfull⟩

variable [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]

/-- Candidate square solution, typed over a general semiring. -/
def Solves {R : Type*} [Semiring R] (F : C → V × Bool → Prop)
    (A : Matrix (Outer V C) (Slot V C) R) (B : Matrix (Slot V C) (Outer V C) R) : Prop :=
  A * B = 1 ∧ B * A = 1 ∧
    (∀ y x, A y x ≠ 0 → lower y x) ∧ (∀ y x, B x y ≠ 0 → upper F y x)

/-- Feasibility of the same two masks over a semiring. -/
def RingFeasible (R : Type*) [Semiring R] (F : C → V × Bool → Prop) : Prop :=
  ∃ A : Matrix (Outer V C) (Slot V C) R, ∃ B : Matrix (Slot V C) (Outer V C) R, Solves F A B

theorem field_specialization (K : Type*) [Field K] (F : C → V × Bool → Prop) :
    RingFeasible K F ↔ InversePair K lower (upper F) := Iff.rfl

/-- Padded forward matrix, computed without any field operation. -/
def squareA (R : Type*) [Ring R] (t : V → Bool) (pick : C → V × Bool) :
    Matrix (Outer V C) (Slot V C) R :=
  let a := encodeA (C := C) R t
  let b := encodeB R t pick
  let e := extractFree (C := C) R t
  fromRows a (e - e * b * a)

/-- Padded reverse matrix. -/
def squareB (R : Type*) [Ring R] (t : V → Bool) (pick : C → V × Bool) :
    Matrix (Slot V C) (Outer V C) R :=
  fromCols (encodeB R t pick) (kernelColumns R t)

/-- A concrete square certificate for every satisfying assignment and selection. -/
theorem square_solves (R : Type*) [CommRing R] (t : V → Bool) (pick : C → V × Bool)
    {F : C → V × Bool → Prop} (hin : ∀ c, F c (pick c)) (ht : ∀ c, t (pick c).1 = (pick c).2) :
    Solves F (squareA R t pick) (squareB R t pick) := by
  have h := complete_explicit _ _ _ _ (square_card V C)
    (encode_mul R t pick ht) (kernel_zero R t) (kernel_read R t)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rintro (y | j) x ha
    · exact encodeA_supported R t y x ha
    · trivial
  · rintro (y | j) x hb
    · exact encodeB_supported R t pick hin y x hb
    · trivial

/-- All identities and zero constraints are preserved by applying a ring homomorphism. -/
theorem Solves.map {R S : Type*} [Semiring R] [Semiring S] {F : C → V × Bool → Prop}
    {A : Matrix (Outer V C) (Slot V C) R} {B : Matrix (Slot V C) (Outer V C) R}
    (h : Solves F A B) (f : R →+* S) : Solves F (A.map f) (B.map f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.1, Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, h.2.1, Matrix.map_one f (map_zero f) (map_one f)]
  · intro y x hne
    exact h.2.2.1 y x (fun hz => hne (by simp [hz]))
  · intro y x hne
    exact h.2.2.2 y x (fun hz => hne (by simp [hz]))

/-- The same two integer matrices can be used over any unital ring. -/
theorem integral_specialize (R : Type*) [Ring R] (t : V → Bool) (pick : C → V × Bool)
    {F : C → V × Bool → Prop} (hin : ∀ c, F c (pick c)) (ht : ∀ c, t (pick c).1 = (pick c).2) :
    Solves F ((squareA ℤ t pick).map (Int.castRingHom R))
      ((squareB ℤ t pick).map (Int.castRingHom R)) :=
  (square_solves ℤ t pick hin ht).map (Int.castRingHom R)

theorem ring_witness (R : Type*) [Ring R] {F : C → V × Bool → Prop} (hs : Satisfiable F) :
    RingFeasible R F := by
  obtain ⟨t, ht⟩ := hs
  choose pick hin htrue using ht
  exact ⟨_, _, integral_specialize R t pick hin htrue⟩

/-- The converse over any nontrivial semiring with no zero divisors. -/
theorem domain_decode {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    {F : C → V × Bool → Prop} (h : RingFeasible R F) : Satisfiable F := by
  obtain ⟨A, B, hab, _, ha, hb⟩ := h
  have ho : A.toRows₁ * B.toCols₁ = 1 := by
    ext y z
    have e := congrArg (fun M : Matrix (Outer V C) (Outer V C) R => M (.inl y) (.inl z)) hab
    simpa [Matrix.mul_apply, Matrix.one_apply] using e
  exact ⟨_, decode (F := F) ho (fun y x => ha (.inl y) x) (fun y x => hb (.inl y) x)⟩

/-- Nontrivial commutative rings with zero divisors give exactly the same yes instances. -/
theorem commRing_iff (R : Type*) [CommRing R] [Nontrivial R] (F : C → V × Bool → Prop) :
    RingFeasible R F ↔ Satisfiable F := by
  refine ⟨?_, ring_witness R⟩
  rintro ⟨A, B, h⟩
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  haveI : I.IsPrime := hI.isPrime
  exact domain_decode (R := R ⧸ I) ⟨_, _, h.map (Ideal.Quotient.mk I)⟩

end Explicit

#print axioms extract_mul
#print axioms kernel_read
#print axioms kernel_zero
#print axioms complete_explicit
#print axioms field_specialization
#print axioms square_solves
#print axioms Solves.map
#print axioms integral_specialize
#print axioms ring_witness
#print axioms domain_decode
#print axioms commRing_iff

end PTG.Clause
