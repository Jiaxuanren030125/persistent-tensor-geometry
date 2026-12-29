import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.GeomSum

/-!
# A finite-field hyperplane difference

A translated pair of slices cancels on a subspace unless the defining
linear form vanishes there. Double counting gives an exact transform of
kernel sizes. A geometric sum then passes from counts to dimensions.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical
open Module

variable {K X Y Z : Type*} [Field K]
  [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

/-- Integer weights, including when the field has characteristic two. -/
def weight (t : K) : ℤ :=
  (if t = 0 then 1 else 0) - (if t = 1 then 1 else 0)

theorem weight_zero : weight (0 : K) = 1 := by
  simp [weight]

/-- Translation by a vector mapping to one pairs the two fibres. -/
theorem sum_weight_zero [Fintype Y] (H : Y →ₗ[K] K) (z : Y) (hz : H z ≠ 0) :
    ∑ y, weight (H y) = 0 := by
  let v := (H z)⁻¹ • z
  have hv : H v = 1 := by
    simp [v, hz]
  simp only [weight, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro y
  change (if H y = 0 then (1 : ℤ) else 0) = (if H (y + v) = 1 then 1 else 0)
  simp [hv]

theorem sum_on_kernel [Fintype Y] (B : Y →ₗ[K] Z) (f : Y → ℤ) :
    (∑ y, if B y = 0 then f y else 0) = ∑ y : LinearMap.ker B, f y := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun y => by simp [LinearMap.mem_ker]) f

variable [Fintype K]

theorem sum_on_kernel_one [Fintype Y] (B : Y →ₗ[K] Z) :
    (∑ y, if B y = 0 then (1 : ℤ) else 0) =
      (Fintype.card K : ℤ) ^ finrank K (LinearMap.ker B) := by
  rw [sum_on_kernel B (fun _ => 1), Finset.sum_const, Finset.card_univ,
    Module.card_eq_pow_finrank (K := K)]
  simp

theorem slice_kernel [Fintype Y] (H : Y →ₗ[K] K) (B : Y →ₗ[K] Z) :
    (∑ y, if B y = 0 then weight (H y) else 0) =
      if LinearMap.ker B ≤ LinearMap.ker H then
        (Fintype.card K : ℤ) ^ finrank K (LinearMap.ker B)
      else 0 := by
  rw [sum_on_kernel B (fun y => weight (H y))]
  split
  · rename_i h
    have hz (y : LinearMap.ker B) : H y = 0 := LinearMap.mem_ker.mp (h y.property)
    simp only [hz, weight_zero]
    rw [← sum_on_kernel B (fun _ => 1), sum_on_kernel_one]
  · rename_i h
    have hw : ∃ y : LinearMap.ker B, H y ≠ 0 := by
      by_contra! hc
      exact h fun y hy => LinearMap.mem_ker.mpr (hc ⟨y, hy⟩)
    obtain ⟨z, hz⟩ := hw
    exact sum_weight_zero (H.domRestrict (LinearMap.ker B)) z hz

/-- Count pairs in both orders. The two families represent the same
bilinear evaluation, with a different argument held fixed. -/
theorem kernel_transform [Fintype X] [Fintype Y]
    (H : Y →ₗ[K] K) (A : Y → X →ₗ[K] Z) (B : X → Y →ₗ[K] Z)
    (hev : ∀ y x, A y x = B x y) :
    (∑ y, weight (H y) * (Fintype.card K : ℤ) ^ finrank K (LinearMap.ker (A y))) =
    ∑ x, if LinearMap.ker (B x) ≤ LinearMap.ker H then
      (Fintype.card K : ℤ) ^ finrank K (LinearMap.ker (B x))
    else 0 := by
  simp_rw [← slice_kernel H, ← sum_on_kernel_one, Finset.mul_sum, mul_ite,
    mul_one, mul_zero, hev]
  exact Finset.sum_comm

/-- The integer geometric sum attached to a vector space of dimension d. -/
def projectiveCount (q : ℤ) (d : ℕ) : ℤ := ∑ i ∈ Finset.range d, q ^ i

theorem projectiveCount_mul (q : ℤ) (d : ℕ) :
    projectiveCount q d * (q - 1) = q ^ d - 1 := geom_sum_mul q d

theorem pow_mod (q : ℤ) (d : ℕ) : q ^ d ≡ 1 [ZMOD q - 1] := by
  simpa using (Int.modEq_sub q 1).pow d

theorem projectiveCount_mod (q : ℤ) (d : ℕ) :
    (d : ℤ) ≡ projectiveCount q d [ZMOD q - 1] := by
  induction d with
  | zero => simp [projectiveCount]
  | succ d ih =>
    unfold projectiveCount at *
    rw [Finset.sum_range_succ, Nat.cast_succ]
    exact ih.add (pow_mod q d).symm

theorem weighted_dim_mod {ι : Type*} [Fintype ι] (q : ℤ) (w : ι → ℤ) (d : ι → ℕ) :
    (∑ i, w i * d i) ≡ ∑ i, w i * projectiveCount q (d i) [ZMOD q - 1] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => Int.modEq_iff_dvd.mp
    ((projectiveCount_mod q (d i)).mul_left (w i))

/-- Divide the exact transform by q − 1 over the integers before reducing. -/
theorem projective_transform {ι : Type*} [Fintype ι] (q : ℤ) (hq : q ≠ 1)
    (w : ι → ℤ) (d : ι → ℕ) (t : ℤ) (hw : ∑ i, w i = 0)
    (h : ∑ i, w i * q ^ d i = t * (q - 1)) :
    ∑ i, w i * projectiveCount q (d i) = t := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hq)
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, projectiveCount_mul, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, hw, sub_zero, h, mul_sub, mul_one]

end

#print axioms weight_zero
#print axioms sum_weight_zero
#print axioms sum_on_kernel
#print axioms sum_on_kernel_one
#print axioms slice_kernel
#print axioms kernel_transform
#print axioms projectiveCount_mul
#print axioms pow_mod
#print axioms projectiveCount_mod
#print axioms weighted_dim_mod
#print axioms projective_transform

end TensorTDA.Thin

