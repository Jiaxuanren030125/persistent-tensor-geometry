import TDA.CI.Profile
import TDA.CI.Inverse
import TDA.CI.Projection
import TDA.CI.Returns
import TDA.CI.Tensor
import TDA.CI.Binary
import TDA.CI.DyadicFenwick
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # The exact neighborhood formula in Theorem 1 -/
namespace TDA
universe u
variable {𝕜 : Type u} [Field 𝕜]

/-- The coefficients of the three return copies sum to one over any field. -/
theorem triple_inverse {X V : Type} [Fintype V] [DecidableEq X]
    (F : Matrix V X 𝕜) (G : Matrix X V 𝕜) (h : G * F = 1) :
    tripleG G * tripleF F = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [tripleG, tripleF, Matrix.of_apply, sign, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, if_false, if_true, one_mul, neg_mul,
    Finset.sum_neg_distrib, ← Matrix.mul_apply, h]
  exact add_neg_cancel_right _ _

namespace Rect

variable {l h : ℕ} {T : Type} [Fintype T] [DecidableEq T]

/-- One side of the completed graph, including all ordinary layers and the boundary block. -/
abbrev Full (l h : ℕ) (T : Type) :=
  Layer l (Word (4*l+1) h) (Fin 3 × (Word (4*l+1) h ⊕ T))

/-- Initial word embedding. -/
def start (x : Word (4*l+1) h) : Full l h T := .inl x

/-- An ordinary layer, copy number, and auxiliary word give a distinct right vertex. -/
def target (a : Fin (l+1) × Fin 3 × T) : Full l h T := .inr (a.1, a.2.1, .inr a.2.2)

omit [Fintype T] [DecidableEq T] in
/-- A target vertex retains its layer, copy and auxiliary word. -/
theorem target_injective : Function.Injective (target (l := l) (h := h) (T := T)) := by
  rintro ⟨i, ρ, a⟩ ⟨j, σ, b⟩ he
  simpa [target] using he

variable (s : Rect 𝕜 (4*l+1) h T)

/-- Forward square matrix for the three copies of the rectangular system. -/
def A : Matrix (Full l h T) (Full l h T) 𝕜 := sqA l (tripleF s.F) (tripleG s.G)
/-- Return matrix for the same layers and physical copies. -/
def B : Matrix (Full l h T) (Full l h T) 𝕜 := sqB l (tripleF s.F) (tripleG s.G)

/-- The forward and return matrices of the completion are mutual inverses. -/
theorem full_inverse : s.A * s.B = 1 ∧ s.B * s.A = 1 :=
  sq_inverse l (tripleF s.F) (tripleG s.G) (triple_inverse s.F s.G s.inverse)

/-- Equality of sets before cardinalities, including every copy and ordinary layer. -/
theorem exact_neighbors :
    neighbors (support s.A s.B) (2*l+1) (Set.range start) = Set.range target := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hxy⟩
    obtain ⟨j, ρ, w | a, hy, hw⟩ := project_mutual l s.F s.G x y hxy
    · exact (s.no_short_W (by omega) x w hw).elim
    · exact ⟨(j, ρ, a), hy.symm⟩
  · rintro ⟨⟨j, ρ, a⟩, rfl⟩
    obtain ⟨x, hx, hx'⟩ := s.direct a
    refine ⟨start x, ⟨x, rfl⟩, lift_mutual l s.F s.G x (.inr a) hx hx' ?_ j ρ⟩
    intro hl
    obtain ⟨a', ha, ha'⟩ := s.cross (by omega) a
    exact ⟨.inr a', ha, ha'⟩

include s in
/-- Count both sides and the exact neighborhood using the rectangular word labels. -/
theorem profile :
    HallProfile 𝕜 (2*l+1)
      ((1 + 3*(l+1)) * (2^(4*l+1))^h + 3*(l+1) * Fintype.card T)
      ((2^(4*l+1))^h) (3*(l+1) * Fintype.card T) := by
  have hw : Fintype.card (Word (4*l+1) h) = (2^(4*l+1))^h := by
    unfold Word
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine profile_of_matrices s.A s.B s.full_inverse.1 s.full_inverse.2
    (Set.range start) ?_ ?_ ?_
  · unfold Full Layer
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hw]
    ring
  · have hinj : Function.Injective (start (l := l) (h := h) (T := T)) := Sum.inl_injective
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, hw]
  · rw [s.exact_neighbors, Set.ncard_range_of_injective target_injective,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring

end Rect

/-- Number of ordinary layers, alphabet size and matrix order in Theorem 1. -/
def layers (c : ℕ) := (c + 1) / 2
/-- Number of cyclic sites for the projected walk budget 2c − 1. -/
def alphabet (c : ℕ) := 2 ^ (2*c-1)
/-- Order of the square matrices at radius c and word length h, including all copies. -/
def orderAt (c h : ℕ) :=
  (1 + 3 * layers c) * alphabet c ^ h + 3 * layers c * (alphabet c - 1) ^ h

/-- Theorem 1, exact part. The same proof includes the empty-word tensor power. -/
theorem exact_counts (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) (h : ℕ) :
    HallProfile 𝕜 c (orderAt c h) (alphabet c ^ h) (3 * layers c * (alphabet c - 1) ^ h) := by
  obtain ⟨l, rfl⟩ := hc
  have hs := ((Dyadic.fenwickSeed 𝕜 (4*l+1)).tensor (by omega) h).profile
  rw [Fintype.card_fun, Dyadic.aux_card, Fintype.card_fin] at hs
  unfold orderAt layers alphabet
  rw [show (2*l+1+1)/2 = l+1 by omega, show 2*(2*l+1)-1 = 4*l+1 by omega]
  exact hs

end TDA
