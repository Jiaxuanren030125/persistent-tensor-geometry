import Mathlib.Data.Matrix.Mul

/-! Directed walks with an exact number of edges and their bounded version. -/
namespace TDA

universe u v

/-- Endpoints need not be distinct and intermediate vertices may repeat. -/
inductive Steps {α : Type u} (R : α → α → Prop) : ℕ → α → α → Prop
  | nil (x : α) : Steps R 0 x x
  | cons {x y z : α} {n : ℕ} (edge : R x y) (tail : Steps R n y z) : Steps R (n + 1) x z

/-- A directed walk of length at most the budget. -/
def Reach {α : Type u} (R : α → α → Prop) (k : ℕ) (x y : α) : Prop :=
  ∃ n, n ≤ k ∧ Steps R n x y

variable {α : Type u} {R : α → α → Prop} {x y z : α} {m n : ℕ}

/-- An edge is a walk of length one. -/
theorem Steps.single (h : R x y) : Steps R 1 x y :=
  .cons h (.nil y)

/-- Concatenate two walks and add their exact lengths. -/
theorem Steps.append (p : Steps R m x y) (q : Steps R n y z) : Steps R (m + n) x z := by
  induction p with
  | nil => simpa only [Nat.zero_add] using q
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih q)

/-- Extend a walk by a single edge. -/
theorem Steps.snoc (p : Steps R m x y) (h : R y z) : Steps R (m + 1) x z :=
  p.append (.single h)

/-- An exact walk witnesses any budget at least as large as its length. -/
theorem Steps.bound (p : Steps R m x y) (h : m ≤ n) : Reach R n x y :=
  ⟨m, h, p⟩

/-- The empty walk fits within any budget. -/
theorem Reach.refl (x : α) : Reach R n x x :=
  ⟨0, Nat.zero_le _, .nil x⟩

/-- A single arc suffices for reachability within one step. -/
theorem Reach.single (h : R x y) : Reach R 1 x y :=
  ⟨1, le_rfl, .single h⟩

/-- Increasing the budget preserves reachability. -/
theorem Reach.mono (p : Reach R m x y) (h : m ≤ n) : Reach R n x y := by
  obtain ⟨k, hk, w⟩ := p
  exact ⟨k, hk.trans h, w⟩

/-- Concatenate bounded walks using the sum of their budgets. -/
theorem Reach.append (p : Reach R m x y) (q : Reach R n y z) : Reach R (m + n) x z := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a + b, Nat.add_le_add ha hb, p.append q⟩

/-- Column gives the source in either direction. There are no within-side arcs. -/
def support {X V : Type} {𝕜 : Type v} [Zero 𝕜] (F : Matrix V X 𝕜) (G : Matrix X V 𝕜) :
    X ⊕ V → X ⊕ V → Prop
  | .inl x, .inr y => F y x ≠ 0
  | .inr y, .inl x => G x y ≠ 0
  | _, _ => False

/-- Both directions use the identical pair of physical vertices. -/
def Mutual {X V : Type} (R : X ⊕ V → X ⊕ V → Prop) (c : ℕ) (x : X) (y : V) : Prop :=
  Reach R c (.inl x) (.inr y) ∧ Reach R c (.inr y) (.inl x)

end TDA
