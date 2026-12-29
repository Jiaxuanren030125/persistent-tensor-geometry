import ThinOrbits

/-!
# Thin quiver data with identity edges

A vertex carries either zero or a one-dimensional space with a chosen basis.
Arrow entries are zero when either endpoint is absent. Including the
vertex identities forces the two diagonal scalings to be reciprocal on
every occupied vertex. Thus one scalar per vertex intertwines all arrows.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical

variable {P E I J K : Type*} [Field K]

/-- Rows are targets and columns are sources. Each vertex also has an
identity edge. -/
def Pattern.doubled (G : Pattern P P E) : Pattern P P (P ⊕ E) where
  row := Sum.elim id G.row
  col := Sum.elim id G.col

structure QuiverData (G : Pattern P P E) (K : Type*) [Field K] where
  occupied : Set P
  arrow : E → K
  supported : ∀ e, arrow e ≠ 0 → G.row e ∈ occupied ∧ G.col e ∈ occupied

namespace QuiverData

variable {G : Pattern P P E} (A B : QuiverData G K)

def entries : P ⊕ E → K :=
  Sum.elim (fun p => if p ∈ A.occupied then 1 else 0) A.arrow

def Connected : Prop :=
  (G.doubled.subpattern (active A.entries)).Connected

/-- Equality of vertex dimensions and an invertible intertwiner on each
occupied one-dimensional space. Values on absent vertices are harmless. -/
def Isomorphic : Prop :=
  A.occupied = B.occupied ∧ ∃ u : P → K, (∀ p, u p ≠ 0) ∧
    ∀ e, u (G.row e) * A.arrow e = B.arrow e * u (G.col e)

theorem scales_iff_iso :
    G.doubled.Scales A.entries B.entries ↔ A.Isomorphic B := by
  constructor
  · rintro ⟨u, x, hu, hx, hf⟩
    have he (p : P) : (if p ∈ B.occupied then (1 : K) else 0) =
        u p * (if p ∈ A.occupied then 1 else 0) * x p := hf (.inl p)
    have hocc (p : P) : p ∈ A.occupied ↔ p ∈ B.occupied := by
      have h := he p
      by_cases ha : p ∈ A.occupied <;> by_cases hb : p ∈ B.occupied <;>
        simp [ha, hb, hu, hx] at h ⊢
    have hinv (p : P) (hp : p ∈ A.occupied) : u p * x p = 1 := by
      simpa only [if_pos hp, if_pos ((hocc p).mp hp), mul_one] using (he p).symm
    refine ⟨Set.ext hocc, u, hu, ?_⟩
    intro e
    have har : B.arrow e = u (G.row e) * A.arrow e * x (G.col e) := hf (.inr e)
    rw [har]
    by_cases ha : A.arrow e = 0
    · simp [ha]
    · rw [mul_assoc (u _ * A.arrow e), mul_comm (x _), hinv _ (A.supported e ha).2,
        mul_one]
  · rintro ⟨hocc, u, hu, hf⟩
    refine ⟨u, fun p => (u p)⁻¹, hu, fun p => inv_ne_zero (hu p), ?_⟩
    intro e
    cases e with
    | inl p =>
      change (if p ∈ B.occupied then (1 : K) else 0) =
        u p * (if p ∈ A.occupied then 1 else 0) * (u p)⁻¹
      rw [hocc]
      split
      · rw [mul_one, mul_inv_cancel₀ (hu _)]
      · rw [mul_zero, zero_mul]
    | inr e =>
      change B.arrow e = u (G.row e) * A.arrow e * (u (G.col e))⁻¹
      rw [hf, mul_assoc, mul_inv_cancel₀ (hu _), mul_one]

variable [Fintype P] [Fintype E]

/-- Integer rank of the identity-and-arrow test on a sum, using zero
padding for absent vertex coordinates. -/
def observation (a : I → QuiverData G K) (Y : P ⊕ E → K) : ℤ :=
  G.doubled.blockRank (fun i => (a i).entries) Y

theorem recovery [Fintype K] [Fintype I] [Fintype J] (hq : 2 < Fintype.card K)
    (a : I → QuiverData G K) (b : J → QuiverData G K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, observation a Y = observation b Y) ↔
      ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  simp only [← scales_iff_iso]
  exact G.doubled.block_iff hq (fun i => (a i).entries) (fun j => (b j).entries) ha hb

end QuiverData

end

#print axioms QuiverData.scales_iff_iso
#print axioms QuiverData.recovery

end TensorTDA.Thin

