import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.DeriveFintype

/-!
# Index sets and masks for the four-coordinate clause construction

An incidence relation records which signed literals occur. A positive literal
has sign `true`. The two masks share the order of arguments, outer then inner.
-/

namespace PTG.Clause

/-- The three special slots, the literal and middle slots, and the two corrections. -/
inductive Slot (V C : Type)
  | e
  | f
  | d
  | lit (u : V × Bool)
  | mid (i : V)
  | pre (c : C)
  | post (c : C)
  deriving DecidableEq, Fintype

/-- The constrained rows and their corresponding columns. -/
inductive Row (V C : Type)
  | zero
  | star
  | sign (u : V × Bool)
  | clause (c : C)
  deriving DecidableEq, Fintype

/-- The new rows and columns carry no constraints. -/
abbrev Extra (V C : Type) := Unit ⊕ V ⊕ C

/-- The complete outer list retains multiplicities. -/
abbrev Outer (V C : Type) := Row V C ⊕ Extra V C

variable {V C : Type}

/-- Some literal of each clause is true under a common Boolean assignment. -/
def Satisfiable (F : C → V × Bool → Prop) : Prop :=
  ∃ t : V → Bool, ∀ c, ∃ u, F c u ∧ t u.1 = u.2

/-- Allowed entries of a constrained row of the forward matrix. -/
def forward : Row V C → Slot V C → Prop
  | .zero, .e | .zero, .d | .zero, .lit _ => True
  | .star, .e | .star, .f => True
  | .sign _, _ => True
  | .clause _, .d => True
  | .clause c, .pre i | .clause c, .post i => i = c
  | _, _ => False

/-- Allowed entries of a constrained column of the reverse matrix. -/
def reverse [LinearOrder C] (F : C → V × Bool → Prop) : Row V C → Slot V C → Prop
  | .zero, .e | .zero, .f => True
  | .star, .e | .star, .d | .star, .mid _ | .star, .post _ => True
  | .sign u, .lit v => v = u
  | .sign u, .mid i => i = u.1
  | .clause _, .d | .clause _, .f | .clause _, .mid _ => True
  | .clause c, .lit u => F c u
  | .clause c, .pre i => c < i
  | .clause c, .post i => i < c
  | _, _ => False

/-- Full forward mask. -/
def lower : Outer V C → Slot V C → Prop
  | .inl y, x => forward y x
  | .inr _, _ => True

/-- Full reverse mask. -/
def upper [LinearOrder C] (F : C → V × Bool → Prop) : Outer V C → Slot V C → Prop
  | .inl y, x => reverse F y x
  | .inr _, _ => True

/-- Two genuine inverse matrices with the prescribed allowed entries. -/
def InversePair (K : Type*) [Field K] {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (L U : Y → X → Prop) : Prop :=
  ∃ A : Matrix Y X K, ∃ B : Matrix X Y K,
    A * B = 1 ∧ B * A = 1 ∧ (∀ y x, A y x ≠ 0 → L y x) ∧ (∀ y x, B x y ≠ 0 → U y x)

end PTG.Clause
