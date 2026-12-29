import ThinQuiver

/-!
# Width-one tests on the actual vertex spaces

The space at p has one coordinate per summand occupied at p. Assemble
these spaces once on each side. Removing absent coordinates and changing
the order of indices preserves the rank of every shared probe.
-/

namespace TensorTDA.Thin.QuiverData

noncomputable section

open scoped Classical
open Module

variable {P E I J K : Type*} [Field K] {G : Pattern P P E}

theorem entries_supported (A : QuiverData G K) (e : P ⊕ E) (h : A.entries e ≠ 0) :
    G.doubled.row e ∈ A.occupied ∧ G.doubled.col e ∈ A.occupied := by
  cases e with
  | inr e => exact A.supported e h
  | inl p =>
    have hp : p ∈ A.occupied := by
      by_contra hn
      exact h (if_neg hn)
    exact ⟨hp, hp⟩

variable (a : I → QuiverData G K)

/-- The basis labels for the sum at a vertex. -/
def labels (p : P) : Set I := {i | p ∈ (a i).occupied}

/-- One copy of the space at each vertex. -/
abbrev VertexSpaces := ∀ p : P, labels a p → K

def compress : (I → P → K) →ₗ[K] VertexSpaces a :=
  LinearMap.pi fun p => LinearMap.pi fun i : labels a p =>
    (LinearMap.proj p : (P → K) →ₗ[K] K).comp
      (LinearMap.proj i.val : (I → P → K) →ₗ[K] (P → K))

def expand : VertexSpaces a →ₗ[K] (I → P → K) :=
  LinearMap.pi fun i => LinearMap.pi fun p =>
    (LinearMap.proj i).comp ((pad (labels a p)).comp (LinearMap.proj p))

theorem compress_apply (x : I → P → K) (p : P) (i : labels a p) :
    compress a x p i = x i p := rfl

theorem expand_apply (x : VertexSpaces a) (i : I) (p : P) :
    expand a x i p = if h : i ∈ labels a p then x p ⟨i, h⟩ else 0 :=
  pad_apply _ _ _

theorem compress_expand (x : VertexSpaces a) : compress a (expand a x) = x := by
  funext p i
  rw [compress_apply, expand_apply, dif_pos i.property]

theorem expand_compress (x : I → P → K) (i : I) (p : P) (h : p ∈ (a i).occupied) :
    expand a (compress a x) i p = x i p := by
  rw [expand_apply, dif_pos (show i ∈ labels a p from h)]
  rfl

variable [Fintype P] [Fintype E]

def vertexTest (Y : P ⊕ E → K) : VertexSpaces a →ₗ[K] VertexSpaces a :=
  (compress a).comp ((G.doubled.blockTest (fun i => (a i).entries) Y).comp (expand a))

/-- Each active target coordinate receives just the terms ending there,
with the shared scalar on the corresponding identity or arrow. -/
theorem vertex_apply (Y : P ⊕ E → K) (x : VertexSpaces a) (p : P) (i : labels a p) :
    vertexTest a Y x p i =
      ∑ e, if G.doubled.row e = p then
        (a i).entries e * Y e * expand a x i (G.doubled.col e) else 0 :=
  G.doubled.block_apply (fun j => (a j).entries) Y (expand a x) i.val p

theorem block_factor (Y : P ⊕ E → K) :
    G.doubled.blockTest (fun i => (a i).entries) Y =
      (expand a).comp ((vertexTest a Y).comp (compress a)) := by
  apply LinearMap.ext
  intro x
  funext i p
  rw [G.doubled.block_apply, LinearMap.comp_apply, LinearMap.comp_apply, expand_apply]
  split
  · rw [vertex_apply]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : (a i).entries e = 0
    · simp [he]
    · rw [expand_compress a x i _ ((a i).entries_supported e he).2]
  · rename_i hp
    apply Finset.sum_eq_zero
    intro e _
    by_cases hrow : G.doubled.row e = p
    · have he : (a i).entries e = 0 := by
        by_contra hn
        exact hp (hrow ▸ ((a i).entries_supported e hn).1)
      rw [if_pos hrow, he, zero_mul, zero_mul]
    · exact if_neg hrow

theorem vertex_rank (Y : P ⊕ E → K) :
    finrank K (LinearMap.range (vertexTest a Y)) = observation a Y := by
  have hi := Function.LeftInverse.injective (compress_expand a)
  have hs := Function.RightInverse.surjective (compress_expand a)
  rw [observation, Pattern.blockRank, block_factor, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs),
    ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]

/-- Equality of the unpadded width-one ranks is equivalent to a bijective
matching of the connected summands by vertexwise isomorphisms. -/
theorem vertex_recovery [Fintype K] [Fintype I] [Fintype J]
    (hq : 2 < Fintype.card K) (b : J → QuiverData G K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, finrank K (LinearMap.range (vertexTest a Y)) =
      finrank K (LinearMap.range (vertexTest b Y))) ↔
    ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  rw [← recovery hq a b ha hb]
  simp only [← vertex_rank, Nat.cast_inj]

end

#print axioms entries_supported
#print axioms compress_apply
#print axioms expand_apply
#print axioms compress_expand
#print axioms expand_compress
#print axioms vertex_apply
#print axioms block_factor
#print axioms vertex_rank
#print axioms vertex_recovery

end TensorTDA.Thin.QuiverData

