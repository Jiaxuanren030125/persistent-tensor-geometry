import TDA.CI.Profile

/-! # Zero patterns, feasibility and simple solutions

For each direction a true predicate is a star. Stars may be assigned zero.
A solution is required to satisfy AB = I exactly as in Definition 1.
-/
namespace TDA
universe u

variable {𝕜 : Type u} [Field 𝕜] {I : Type} [DecidableEq I]

/-- The unique one in column i lies in row e(i). -/
def permutation (𝕜 : Type u) [Field 𝕜] (e : Equiv.Perm I) : Matrix I I 𝕜 :=
  Matrix.of fun j i => if j = e i then 1 else 0

/-- The permutation matrix for the inverse bijection is a right inverse. -/
theorem permutation_inverse [Fintype I] (𝕜 : Type u) [Field 𝕜] (e : Equiv.Perm I) :
    permutation 𝕜 e * permutation 𝕜 e.symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, permutation, mul_ite, Matrix.one_apply]

/-- Predicates indexed by destination, then source. -/
structure CI (n : ℕ) where
  /-- Allowed entries of the first matrix, indexed by right row and left column. -/
  leftToRight : Fin n → Fin n → Prop
  /-- Allowed entries of the second matrix, indexed by left row and right column. -/
  rightToLeft : Fin n → Fin n → Prop

namespace CI
variable {n : ℕ} (P : CI n)

/-- Directed bipartite graph with an arc for each star, even if its assigned value is zero. -/
def graph : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl i, .inr j => P.leftToRight j i
  | .inr j, .inl i => P.rightToLeft i j
  | _, _ => False

/-- The product is the identity and every nonzero entry occupies an allowed slot. -/
def Solves (A B : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  A * B = 1 ∧ (∀ i j, A j i ≠ 0 → P.leftToRight j i) ∧
    (∀ j i, B i j ≠ 0 → P.rightToLeft i j)

/-- Existence of an assignment to both patterns over the specified field. -/
def Feasible (𝕜 : Type u) [Field 𝕜] (P : CI n) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin n) 𝕜, P.Solves A B

/-- Existence of a solution whose first matrix is a permutation matrix. -/
def Simple (𝕜 : Type u) [Field 𝕜] (P : CI n) : Prop :=
  ∃ (e : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) 𝕜),
    P.Solves (permutation 𝕜 e) B

/-- Allow each directed slot reachable within c arcs in the original pattern graph. -/
def weaken (c : ℕ) : CI n where
  leftToRight j i := Reach P.graph c (.inl i) (.inr j)
  rightToLeft i j := Reach P.graph c (.inr j) (.inl i)

/-- A simple solution of the weakening is equivalent to a bijection of mutual partners. -/
theorem simple_iff (𝕜 : Type u) [Field 𝕜] (c : ℕ) :
    Simple 𝕜 (P.weaken c) ↔ ∃ e : Equiv.Perm (Fin n), ∀ i, Mutual P.graph c i (e i) := by
  constructor
  · rintro ⟨e, B, hab, ha, hb⟩
    have hinv : B = permutation 𝕜 e.symm := by
      calc
        B = (permutation 𝕜 e.symm * permutation 𝕜 e) * B := by
          have hi : permutation 𝕜 e.symm * permutation 𝕜 e = 1 := permutation_inverse 𝕜 e.symm
          rw [hi, Matrix.one_mul]
        _ = permutation 𝕜 e.symm := by rw [Matrix.mul_assoc, hab, Matrix.mul_one]
    subst B
    exact ⟨e, fun i => ⟨ha i (e i) (by simp [permutation]),
      hb (e i) i (by simp [permutation])⟩⟩
  · rintro ⟨e, he⟩
    refine ⟨e, permutation 𝕜 e.symm, permutation_inverse 𝕜 e, ?_, ?_⟩
    · intro i j h
      have hji : j = e i := by simpa [permutation] using h
      subst j
      exact (he i).1
    · intro j i h
      have hij : i = e.symm j := by simpa [permutation] using h
      rw [e.eq_symm_apply] at hij
      subst j
      exact (he i).2

/-- Place stars at precisely the nonzero entries of a proposed pair. -/
def ofMatrices (A B : Matrix (Fin n) (Fin n) 𝕜) : CI n :=
  ⟨fun j i => A j i ≠ 0, fun i j => B i j ≠ 0⟩

/-- Taking exactly the nonzero entries as stars recovers the directed support. -/
theorem ofMatrices_graph (A B : Matrix (Fin n) (Fin n) 𝕜) :
    (ofMatrices A B).graph = support A B := by
  funext x y
  cases x <;> cases y <;> rfl

end CI

/-- Conjecture 6.10 with the coefficient field fixed before choosing the radius. -/
def UniformWeakening (𝕜 : Type u) [Field 𝕜] : Prop :=
  ∃ c : ℕ, 0 < c ∧ Odd c ∧ ∀ (n : ℕ), 0 < n → ∀ P : CI n,
    CI.Feasible 𝕜 P → CI.Simple 𝕜 (P.weaken c)

end TDA
