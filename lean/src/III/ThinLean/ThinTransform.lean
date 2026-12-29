import ThinLinear

/-!
# Exact and modular transforms of weighted incidence tests

The target has no zero edge. The tested array can vanish arbitrarily.
All counts, dimensions and congruences are viewed in the integers.
-/

namespace TensorTDA.Thin.Pattern

noncomputable section

open scoped Classical
open Module

variable {R C E K : Type*} [Field K] (G : Pattern R C E) [Fintype E]

def rank (a Y : E → K) : ℤ := finrank K (LinearMap.range (G.test a Y))

theorem rank_nullity [Fintype C] (a Y : E → K) :
    (finrank K (LinearMap.ker (G.test a Y)) : ℤ) = Fintype.card C - G.rank a Y := by
  have he := (G.test a Y).finrank_range_add_finrank_ker
  rw [finrank_pi] at he
  unfold rank
  omega

variable [Fintype K] {h : E → K}

theorem constant_vanish (hc : G.Connected) (hh : ∀ e, h e ≠ 0) :
    ∑ Y, weight (pairing h Y) = 0 := by
  obtain ⟨e⟩ := hc.edge
  apply sum_weight_zero (pairing h) (Pi.single e 1)
  rw [pairing_single, mul_one]
  exact hh e

variable [Fintype R] [Fintype C]

/-- Exact signed count of all kernel vectors. The zero vector terms cancel. -/
theorem kernel_count (hc : G.Connected) (hh : ∀ e, h e ≠ 0) (a : E → K) :
    (∑ Y, weight (pairing h Y) * (Fintype.card K : ℤ) ^
      finrank K (LinearMap.ker (G.test a Y))) =
    (if G.Scales a h then (Fintype.card K : ℤ) ^ (Fintype.card E - Fintype.card R)
      else 0) * (Fintype.card K - 1) := by
  rw [kernel_transform (pairing h) (G.test a) (G.fibre a) (G.test_fibre a)]
  simp_rw [G.kernel_iff_fits]
  rw [← Finset.sum_filter]
  by_cases hs : G.Scales a h
  · rw [if_pos hs]
    calc
      _ = ∑ _x ∈ Finset.univ.filter (G.Fits a h),
          (Fintype.card K : ℤ) ^ (Fintype.card E - Fintype.card R) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [G.fibre_nullity hc hh (Finset.mem_filter.mp hx).2]
      _ = _ := by
        rw [Finset.sum_const, G.fits_card hc hh hs, nsmul_eq_mul,
          Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one, mul_comm]
  · have hnone : ∀ x, ¬ G.Fits a h x :=
      fun x hx => hs ((G.scales_iff hc hh).mpr ⟨x, hx⟩)
    simp [hnone, hs]

/-- Exact projective count, before the reduction to nullity. -/
theorem projective_count (hc : G.Connected) (hh : ∀ e, h e ≠ 0) (a : E → K) :
    (∑ Y, weight (pairing h Y) * projectiveCount (Fintype.card K)
      (finrank K (LinearMap.ker (G.test a Y)))) =
    if G.Scales a h then (Fintype.card K : ℤ) ^ (Fintype.card E - Fintype.card R)
      else 0 := by
  have hq : (Fintype.card K : ℤ) ≠ 1 := by
    exact_mod_cast (Fintype.one_lt_card (α := K)).ne'
  exact projective_transform _ hq (fun Y => weight (pairing h Y))
    (fun Y => finrank K (LinearMap.ker (G.test a Y))) _
    (G.constant_vanish hc hh) (G.kernel_count hc hh a)

/-- The nullity identity as a congruence of signed integer sums. -/
theorem nullity_transform (hc : G.Connected) (hh : ∀ e, h e ≠ 0) (a : E → K) :
    (∑ Y, weight (pairing h Y) * (finrank K (LinearMap.ker (G.test a Y)) : ℤ))
      ≡ (if G.Scales a h then 1 else 0) [ZMOD (Fintype.card K : ℤ) - 1] := by
  refine (weighted_dim_mod (Fintype.card K) (fun Y => weight (pairing h Y))
    (fun Y => finrank K (LinearMap.ker (G.test a Y)))).trans ?_
  rw [G.projective_count hc hh a]
  split
  · exact pow_mod _ _
  · exact Int.ModEq.refl _

/-- The formula with the number of columns minus the observed rank. -/
theorem rank_defect_transform (hc : G.Connected) (hh : ∀ e, h e ≠ 0) (a : E → K) :
    (∑ Y, weight (pairing h Y) * (Fintype.card C - G.rank a Y))
      ≡ (if G.Scales a h then 1 else 0) [ZMOD (Fintype.card K : ℤ) - 1] := by
  simpa only [G.rank_nullity] using G.nullity_transform hc hh a

/-- Negate the rank to absorb the sign after the constant term cancels. -/
theorem rank_transform (hc : G.Connected) (hh : ∀ e, h e ≠ 0) (a : E → K) :
    (∑ Y, -weight (pairing h Y) * G.rank a Y)
      ≡ (if G.Scales a h then 1 else 0) [ZMOD (Fintype.card K : ℤ) - 1] := by
  have ht := G.rank_defect_transform hc hh a
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    G.constant_vanish hc hh, zero_mul, zero_sub] at ht
  simpa only [neg_mul, Finset.sum_neg_distrib] using ht

end

#print axioms rank_nullity
#print axioms constant_vanish
#print axioms kernel_count
#print axioms projective_count
#print axioms nullity_transform
#print axioms rank_defect_transform
#print axioms rank_transform

end TensorTDA.Thin.Pattern

