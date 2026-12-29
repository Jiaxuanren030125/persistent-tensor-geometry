import TDA.CI.Square
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Data.Fintype.BigOperators

/-! The two layered matrices of Section 3 are inverses over every field.
We compute BA block by block, then use direct finiteness for AB. -/

namespace TDA

universe u

variable {𝕜 : Type u} [Field 𝕜] {X V : Type} [Fintype X] [Fintype V]

/-- In the product BA, a fixed intermediate right layer contributes only
to the diagonal block. The two nonzero cases use complementary projectors. -/
private theorem layerProduct {l : ℕ} (D P : Matrix V V 𝕜)
    (dd : D * D = D) (pp : P * P = P) (dp : D * P = 0) (pd : P * D = 0)
    (i j t : Fin (l + 1)) (u v : V) :
    (∑ w, (if t.val = i.val then D u w else if t.val = i.val + 1 then P u w else 0) *
          (if t.val = j.val then D w v else if t.val = j.val + 1 then P w v else 0)) =
    if i = j then
      (if t = i then D u v else 0) + (if t.val = i.val + 1 then P u v else 0)
    else 0 := by
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
    ← Matrix.mul_apply, dd, pp, dp, pd, Matrix.zero_apply, Finset.sum_const_zero]
  split_ifs <;> first | omega | simp

/-- The next ordinary right layer is missing only at the last index. -/
private theorem nextLayer {l : ℕ} (i : Fin (l + 1)) (a : 𝕜) :
    (∑ t : Fin (l + 1), if t.val = i.val + 1 then a else 0) =
      if i.val = l then 0 else a := by
  by_cases hi : i.val = l
  · rw [if_pos hi]
    have hn : ∀ t : Fin (l + 1), t.val ≠ i.val + 1 := by intro t; omega
    simp [hn]
  · let t₀ : Fin (l + 1) := ⟨i.val + 1, by omega⟩
    have he : ∀ t : Fin (l + 1), t.val = i.val + 1 ↔ t = t₀ := fun t =>
      (Fin.ext_iff (a := t) (b := t₀)).symm
    simp [he, hi]

variable [DecidableEq X] [DecidableEq V]

/-- Square completion for an arbitrary split injection, with `l + 1` layers. -/
theorem sq_inverse (l : ℕ) (F : Matrix V X 𝕜) (G : Matrix X V 𝕜) (hGF : G * F = 1) :
    sqA l F G * sqB l F G = 1 ∧ sqB l F G * sqA l F G = 1 := by
  let P := F * G
  let D := 1 - P
  -- The block identities are independent of the number of layers.
  have pp : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, Matrix.mul_assoc F G F, hGF, Matrix.mul_one]
  have dp : D * P = 0 := by rw [show D = 1 - P from rfl, sub_mul, one_mul, pp, sub_self]
  have pd : P * D = 0 := by rw [show D = 1 - P from rfl, mul_sub, mul_one, pp, sub_self]
  have dd : D * D = D := by
    change D * (1 - P) = D
    rw [mul_sub, mul_one, dp, sub_zero]
  have gd : G * D = 0 := by
    unfold D P
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hGF, Matrix.one_mul, sub_self]
  have df : D * F = 0 := by
    unfold D P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hGF, Matrix.mul_one, sub_self]
  -- Both products are square on the same finite index set.
  suffices h : sqB l F G * sqA l F G = 1 from ⟨mul_eq_one_comm.mp h, h⟩
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases a with x | ⟨i, u⟩ <;> rcases b with y | ⟨j, v⟩
  · -- The initial left block passes through the first right layer by GF.
    simp only [sqA, sqB, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add,
      ite_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, ← Matrix.mul_apply]
    simp [hGF, Matrix.one_apply]
  · simp only [sqA, sqB, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add,
      ite_mul, Finset.sum_ite_irrel]
    simp [-Matrix.sub_apply]
    intro _
    exact congrArg (fun A : Matrix X V 𝕜 => A x v) gd
  · simp only [sqA, sqB, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add,
      mul_ite, Finset.sum_ite_irrel]
    simp [-Matrix.sub_apply]
    intro _
    exact congrArg (fun A : Matrix V X 𝕜 => A u y) df
  · -- The terminal block z supplies FG exactly where the next layer is absent.
    simp only [sqA, sqB, Matrix.of_apply]
    simp only [layerProduct (1 - F * G) (F * G) dd pp dp pd, Finset.sum_ite_irrel,
      Finset.sum_add_distrib,
      Finset.sum_const_zero, nextLayer, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val = l <;>
        simp [hi, ← Matrix.mul_apply, Matrix.one_apply, add_comm]
    · have hn : i.val = l → j.val ≠ l := by omega
      by_cases hi : i.val = l
      · simp [hi, hn hi, hij]
      · simp [hi, hij]

end TDA
