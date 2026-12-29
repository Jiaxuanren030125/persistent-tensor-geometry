import TDA.Path
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-! # Hall data and transport to the standard matrix indexing -/
namespace TDA
universe u

variable {X Y : Type} {𝕜 : Type u} [Field 𝕜]

/-- One and the same vertex of S must witness both directed paths. -/
def neighbors (R : X ⊕ Y → X ⊕ Y → Prop) (c : ℕ) (S : Set X) : Set Y :=
  {y | ∃ x ∈ S, Mutual R c x y}

/-- Concrete n by n inverse matrices and exact sizes, with all nonzeros allowed. -/
def HallProfile (𝕜 : Type u) [Field 𝕜] (c n m q : ℕ) : Prop :=
  ∃ (A B : Matrix (Fin n) (Fin n) 𝕜) (S : Set (Fin n)),
    A * B = 1 ∧ B * A = 1 ∧ S.ncard = m ∧ (neighbors (support A B) c S).ncard = q

/-- An edge-preserving map sends walks to walks of the same length. -/
theorem Steps.map {R : X → X → Prop} {P : Y → Y → Prop} {n : ℕ} {x y : X}
    (p : Steps R n x y) (f : X → Y) (hf : ∀ a b, R a b → P (f a) (f b)) :
    Steps P n (f x) (f y) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (hf _ _ e) ih

/-- An edge-preserving map preserves each reachability budget. -/
theorem Reach.map {R : X → X → Prop} {P : Y → Y → Prop} {n : ℕ} {x y : X}
    (p : Reach R n x y) (f : X → Y) (hf : ∀ a b, R a b → P (f a) (f b)) :
    Reach P n (f x) (f y) := by
  obtain ⟨d, h, w⟩ := p
  exact ⟨d, h, w.map f hf⟩

/-- A common relabeling of both matrices transports the entire neighborhood. -/
theorem transport_neighbors (A B : Matrix X X 𝕜) (e : Y ≃ X) (c : ℕ) (S : Set X) :
    neighbors (support (A.submatrix e e) (B.submatrix e e)) c (e.symm '' S) =
      e.symm '' neighbors (support A B) c S := by
  let f := Equiv.sumCongr e e
  have forward : ∀ a b, support (A.submatrix e e) (B.submatrix e e) a b →
      support A B (f a) (f b) := by rintro (a|a) (b|b) <;> exact id
  have back : ∀ a b, support A B a b →
      support (A.submatrix e e) (B.submatrix e e) (f.symm a) (f.symm b) := by
    rintro (a|a) (b|b) <;> simp [support, f]
  ext y
  constructor
  · rintro ⟨x, ⟨w, hw, rfl⟩, p, q⟩
    refine ⟨e y, ⟨w, hw, ?_, ?_⟩, e.symm_apply_apply y⟩
    · simpa [f] using p.map f forward
    · simpa [f] using q.map f forward
  · rintro ⟨v, ⟨w, hw, p, q⟩, rfl⟩
    exact ⟨e.symm w, ⟨w, hw, rfl⟩, p.map f.symm back, q.map f.symm back⟩

/-- Transport a finite labeled example to standard indices with both counts intact. -/
theorem profile_of_matrices [Fintype X] [DecidableEq X] (A B : Matrix X X 𝕜)
    (hAB : A * B = 1) (hBA : B * A = 1) (S : Set X) {c n m q : ℕ}
    (hn : Fintype.card X = n) (hm : S.ncard = m) (hq : (neighbors (support A B) c S).ncard = q) :
    HallProfile 𝕜 c n m q := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨A.submatrix e e, B.submatrix e e, e.symm '' S, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hAB, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, hBA, Matrix.submatrix_one_equiv]
  · rw [Set.ncard_image_of_injective _ e.symm.injective, hm]
  · rw [transport_neighbors, Set.ncard_image_of_injective _ e.symm.injective, hq]

/-- Only the necessary direction of Hall's theorem is needed. -/
theorem hall_necessary [Finite Y] {R : X ⊕ Y → X ⊕ Y → Prop} {c : ℕ} (S : Set X)
    (e : X ≃ Y) (he : ∀ x, Mutual R c x (e x)) :
    S.ncard ≤ (neighbors R c S).ncard :=
  Set.ncard_le_ncard_of_injOn e (fun x hx => ⟨x, hx, he x⟩) e.injective.injOn

end TDA
