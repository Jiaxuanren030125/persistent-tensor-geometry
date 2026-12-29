import TDA.CI.Seed
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Tensor amplification of a dyadic seed

The entries of a tensor power are products indexed by the coordinates of a word.
Distributing a product of sums proves compatibility with composition. This gives
both the support of the W block and the T-to-T submatrix needed in the return paths.
-/

namespace TDA.Seed

noncomputable section

universe u

variable {𝕜 : Type u} [Field 𝕜] {X Y Z : Type}

/-- Coordinate tensor power in the word basis. -/
def tensorPower (h : ℕ) (A : Matrix X Y 𝕜) : Matrix (Fin h → X) (Fin h → Y) 𝕜 :=
  Matrix.of fun i j => ∏ d, A (i d) (j d)

/-- Taking the same tensor power of both matrices preserves their product. -/
theorem tensorPower_mul [Fintype Y] (h : ℕ) (A : Matrix X Y 𝕜) (B : Matrix Y Z 𝕜) :
    tensorPower h A * tensorPower h B = tensorPower h (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, tensorPower, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin h => Y)
    (fun d y => A (i d) y * B y (j d))).symm

/-- A tensor entry is nonzero exactly when every coordinate entry is nonzero. -/
theorem tensorPower_ne_zero {h : ℕ} {A : Matrix X Y 𝕜} {i : Fin h → X} {j : Fin h → Y} :
    tensorPower h A i j ≠ 0 ↔ ∀ d, A (i d) (j d) ≠ 0 := by
  simp only [tensorPower, Matrix.of_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const]

variable {k h : ℕ} {I : Type} [Fintype I] (s : Seed 𝕜 k I)

private theorem site_ne_succ (hk : 0 < k) (z : Site k) : z ≠ z + 1 := by
  letI : Fact (1 < 2 ^ k) := ⟨Nat.one_lt_two_pow hk.ne'⟩
  intro e
  exact one_ne_zero (add_left_cancel (e.symm.trans (add_zero z).symm))

private theorem factor_diag (hk : 0 < k) (z : Site k) : (s.C * s.H) z z = 1 := by
  rw [s.factor, if_pos rfl, if_neg (site_ne_succ hk z), sub_zero]

private theorem factor_support (hk : 0 < k) (z w : Site k) :
    (s.C * s.H) w z ≠ 0 ↔ w = z ∨ w = z + 1 := by
  by_cases hw : w = z
  · subst w
    simp [s.factor_diag hk]
  · rw [s.factor, if_neg hw]
    by_cases hs : w = z + 1 <;> simp [hs, hw]

/-- With labels in the order W, T, this is the first block of the backward map. -/
def remainder (h : ℕ) : Matrix (Word k h) (Word k h) 𝕜 :=
  1 - tensorPower h s.C * tensorPower h s.H

/-- The W block increments precisely a nonempty set of coordinates by one.
In particular its claimed nonzero entries survive in every characteristic. -/
theorem remainder_support (hk : 0 < k) (x y : Word k h) :
    s.remainder h y x ≠ 0 ↔
      (∀ d, y d = x d ∨ y d = x d + 1) ∧ ∃ d, y d = x d + 1 := by
  rw [remainder, Matrix.sub_apply, tensorPower_mul]
  by_cases hyx : y = x
  · subst y
    have diag : tensorPower h (s.C * s.H) x x = 1 := by
      simp [tensorPower, s.factor_diag hk]
    simp [diag, site_ne_succ hk]
  · rw [Matrix.one_apply_ne hyx, zero_sub, neg_ne_zero, tensorPower_ne_zero]
    simp only [s.factor_support hk]
    refine ⟨fun hstep => ⟨hstep, ?_⟩, And.left⟩
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hyx
    exact ⟨d, (hstep d).resolve_left hd⟩

private theorem word_identity {x w : Word k h}
    (hw : (1 : Matrix (Word k h) (Word k h) 𝕜) w x ≠ 0) : w = x := by
  by_contra hne
  exact hw (Matrix.one_apply_ne hne)

/-- The rectangular pair of Section 2. Right labels are words W on the full
alphabet and words T on the auxiliary alphabet. -/
def tensor (hk : 0 < k) (h : ℕ) : Rect 𝕜 k h (Fin h → I) where
  F := Matrix.fromRows 1 (tensorPower h s.H)
  G := Matrix.fromCols (s.remainder h) (tensorPower h s.C)
  inverse := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, remainder, sub_add_cancel]
  jump := by
    rintro x y (w | a) hf hg d
    · have e : w = x := word_identity hf
      subst w
      rcases ((s.remainder_support hk x y).mp hg).1 d with stay | step
      · exact Or.inl stay
      · exact Or.inr ⟨0, by simpa only [pow_zero] using step⟩
    · rw [Matrix.fromRows_apply_inr, tensorPower_ne_zero] at hf
      rw [Matrix.fromCols_apply_inr, tensorPower_ne_zero] at hg
      exact s.jump _ _ (a d) (hf d) (hg d)
  advance := by
    intro x y w hf hg
    have e : w = x := word_identity hf
    subst w
    exact ((s.remainder_support hk x y).mp hg).2
  direct := by
    intro a
    obtain ⟨x, hx⟩ := Classical.skolem.mp (fun d => s.direct (a d))
    refine ⟨x, ?_, ?_⟩
    · rw [Matrix.fromRows_apply_inr, tensorPower_ne_zero]
      exact fun d => (hx d).1
    · rw [Matrix.fromCols_apply_inr, tensorPower_ne_zero]
      exact fun d => (hx d).2
  cross := by
    intro hk₂ a
    obtain ⟨b, hb⟩ := Classical.skolem.mp (fun d => s.cross hk₂ (a d))
    refine ⟨b, ?_⟩
    simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_apply₂₂, tensorPower_mul,
      tensorPower_ne_zero]
    exact ⟨fun d => (hb d).1, fun d => (hb d).2⟩

/-- The entry between two T labels in the unduplicated product. In Section 4
the subsequent triplication multiplies this entry by the source copy's sign. -/
theorem tensor_TT (hk : 0 < k) (a b : Fin h → I) :
    ((s.tensor hk h).F * (s.tensor hk h).G) (.inr a) (.inr b) =
      ∏ d, (s.H * s.C) (a d) (b d) := by
  simp only [tensor, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_apply₂₂, tensorPower_mul]
  rfl

/-- The exact two-step support through a prescribed W label. -/
theorem tensor_W_iff (hk : 0 < k) (x y w : Word k h) :
    ((s.tensor hk h).F (.inl w) x ≠ 0 ∧ (s.tensor hk h).G y (.inl w) ≠ 0) ↔
      w = x ∧ (∀ d, y d = x d ∨ y d = x d + 1) ∧ ∃ d, y d = x d + 1 := by
  constructor
  · rintro ⟨hf, hg⟩
    have e : w = x := word_identity hf
    subst w
    exact ⟨rfl, (s.remainder_support hk x y).mp hg⟩
  · rintro ⟨rfl, hstep⟩
    exact ⟨by simp [tensor], (s.remainder_support hk _ _).mpr hstep⟩

end

end TDA.Seed
