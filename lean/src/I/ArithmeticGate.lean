import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Ring-level gadgets for the arithmetic paper

This file verifies the normalized multiplicative gate and the equivalence
between partial product conditions and zero positions in a pair of inverses.
The set-theoretic incidence compiler, classification of its orbits and
undecidability arguments are separate mathematical arguments in the note.
-/

namespace TensorTDA.ArithmeticGate
open Matrix
universe u v w
variable {R : Type u} [Ring R]

/-- Normalization of the scalar in the triangular gate to one. -/
def gate (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, x, z; 0, 1, y; 0, 0, 1]

def gateReturn (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, -x, x*y-z; 0, 1, -y; 0, 0, 1]

theorem gate_inverses (x y z : R) :
    gate x y z * gateReturn x y z = 1 ∧
    gateReturn x y z * gate x y z = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, gate, gateReturn] <;>
    noncomm_ring

/-- One reverse zero condition is exactly the multiplication equation.
No integral-domain assumption and no division operation is needed. -/
theorem multiplication (x y z : R) :
    (∃ H : Matrix (Fin 3) (Fin 3) R, gate x y z * H = 1 ∧
      H * gate x y z = 1 ∧ H 0 2 = 0) ↔ x*y=z := by
  obtain ⟨hp,hq⟩ := gate_inverses x y z
  constructor
  · rintro ⟨H,h,_,h0⟩
    have e : H = gateReturn x y z := by
      calc
        H = (gateReturn x y z * gate x y z) * H := by rw [hq,Matrix.one_mul]
        _ = gateReturn x y z := by rw [Matrix.mul_assoc,h,Matrix.mul_one]
    rw [e] at h0
    exact sub_eq_zero.mp (show x*y-z=0 from h0)
  · intro h
    exact ⟨_,hp,hq,show x*y-z=0 from sub_eq_zero.mpr h⟩

variable {n : Type v} {m : Type w}
    [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]
    (A : Matrix n m R) (B : Matrix m n R)

def complete (A : Matrix n m R) (B : Matrix m n R) : Matrix (n ⊕ m) (m ⊕ n) R :=
  fromBlocks A 1 (1-B*A) (-B)

def completeReturn (A : Matrix n m R) (B : Matrix m n R) : Matrix (m ⊕ n) (n ⊕ m) R :=
  fromBlocks B 1 (1-A*B) (-A)

theorem complete_left : complete A B * completeReturn A B = 1 := by
  rw [complete,completeReturn,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one]
  apply Matrix.fromBlocks_inj.mpr
  simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]

theorem complete_right : completeReturn A B * complete A B = 1 := by
  exact complete_left B A

/-- The only additional upper-left-product condition is a zero in the lower
left corner of the inverse. Both identity blocks in the displayed canonical
solution may be allowed to be arbitrary diagonal matrices. -/
theorem partial_product (F : Set (n × n)) :
    (∀ i j, (i,j) ∈ F → (A*B) i j = (1 : Matrix n n R) i j) ↔
    ∃ (d : n → R) (k : m → R) (E : Matrix m m R) (D : Matrix m n R)
      (H : Matrix n n R) (L : Matrix n m R),
       fromBlocks A (diagonal d) E D * fromBlocks B (diagonal k) H L = 1 ∧
       fromBlocks B (diagonal k) H L * fromBlocks A (diagonal d) E D = 1 ∧
       (∀ i j, (i,j) ∈ F → H i j = 0) := by
  constructor
  · intro h
    refine ⟨fun _ => 1,fun _ => 1,1-B*A,-B,1-A*B,-A,?_,?_,?_⟩
    · exact complete_left A B
    · exact complete_right A B
    · intro i j hij
      rw [Matrix.sub_apply,h i j hij,sub_self]
  · rintro ⟨d,k,E,D,H,L,prodEq,_,hz⟩ i j hij
    rw [Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one] at prodEq
    have heq := (Matrix.fromBlocks_inj.mp prodEq).1
    have h := congrArg (fun M : Matrix n n R => M i j) heq
    simpa [Matrix.diagonal_mul,hz i j hij] using h

omit [DecidableEq n] [DecidableEq m] in
theorem no_permutation [Nontrivial R] (hsize : Fintype.card m < Fintype.card n)
    (hdiag : ∀ i, (A*B) i i = 1) :
    ¬ (∀ j x y, A x j ≠ 0 → A y j ≠ 0 → x=y) := by
  intro hp
  have full : ∀ i, ∃ j, A i j ≠ 0 := by
    intro i
    by_contra! h
    have e := hdiag i
    simp [Matrix.mul_apply, h] at e
  choose f hf using full
  have hi : Function.Injective f := by
    intro x y he
    exact hp (f y) x y (by rw [← he]; exact hf x) (hf y)
  exact (Nat.not_le.mpr hsize) (Fintype.card_le_of_injective f hi)

#print axioms TensorTDA.ArithmeticGate.multiplication
#print axioms TensorTDA.ArithmeticGate.complete_left
#print axioms TensorTDA.ArithmeticGate.complete_right
#print axioms TensorTDA.ArithmeticGate.partial_product
#print axioms TensorTDA.ArithmeticGate.no_permutation

end TensorTDA.ArithmeticGate
