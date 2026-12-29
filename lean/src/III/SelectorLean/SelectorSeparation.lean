import SelectorRank

/-!
# Arbitrary connected supports in one ambient graph

A target-dependent functional restricts the coefficient array to the
active graph of that target. This isolates a summand of maximal active size
in every proposed finite linear dependence.
-/

namespace TensorTDA.Thin.Pattern

noncomputable section

open scoped Classical

variable {K E R C I : Type*} [Field K] [Infinite K] [Fintype E] (G : Pattern R C E)

/-- A functional of ambient ranks using probes supported on the target. -/
def ambientSelector (h : E → K) : ((E → K) → ℚ) →ₗ[ℚ] ℚ :=
  ((G.subpattern (active h)).rankSelector (trim (active h) h)).comp
    (LinearMap.funLeft ℚ ℚ (pad (active h)))

theorem ambientSelector_apply {h : E → K} (hc : (G.subpattern (active h)).Connected)
    (a : E → K) :
    G.ambientSelector h (fun Y => (G.rank a Y : ℚ)) = if G.Matches a h then 1 else 0 := by
  change (G.subpattern (active h)).rankSelector (trim (active h) h)
    (fun y => (G.rank a (pad (active h) y) : ℚ)) = _
  simp_rw [G.rank_padded]
  exact (G.subpattern (active h)).rankSelector_apply hc
    (fun e => e.property) (trim (active h) a)

/-- The index type itself may be infinite. Each relation has finite support. -/
theorem rank_independent_infinite (a : I → E → K)
    (hc : ∀ i, (G.subpattern (active (a i))).Connected)
    (hd : ∀ i j, G.Scales (a i) (a j) → i = j) :
    LinearIndependent ℚ (fun i Y => (G.rank (a i) Y : ℚ)) := by
  refine linearIndependent_iff'.mpr ?_
  intro s c hrel k hk
  by_contra hn
  let t := s.filter fun i => c i ≠ 0
  have ht : t.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hn⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image t
    (fun j => (active (a j)).toFinset.card) ht
  obtain ⟨his, hci⟩ := Finset.mem_filter.mp hi
  have he := congrArg (G.ambientSelector (a i)) hrel
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i his] at he
  · rw [map_smul, G.ambientSelector_apply (hc i), if_pos (G.matches_self _),
      smul_eq_mul, mul_one] at he
    exact hci he
  · intro j hj hne
    rw [map_smul, G.ambientSelector_apply (hc i)]
    by_cases hj' : c j = 0
    · rw [hj', zero_smul]
    · have hle := hmax j (Finset.mem_filter.mpr ⟨hj, hj'⟩)
      have hnm : ¬ G.Matches (a j) (a i) :=
        fun hm => hne (hd j i (G.matches_scales_of_size hm hle))
      rw [if_neg hnm, smul_zero]

variable [Fintype I]

theorem multiplicities_infinite (a : I → E → K)
    (hc : ∀ i, (G.subpattern (active (a i))).Connected)
    (hd : ∀ i j, G.Scales (a i) (a j) → i = j)
    (m n : I → ℕ)
    (hr : ∀ Y, ∑ i, (m i : ℤ) * G.rank (a i) Y = ∑ i, (n i : ℤ) * G.rank (a i) Y) :
    m = n := by
  have he := Fintype.linearIndependent_iff.mp (G.rank_independent_infinite a hc hd)
    (fun i => (m i : ℚ) - n i) (by
      funext Y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply, sub_eq_zero]
      exact_mod_cast hr Y)
  funext i
  exact_mod_cast sub_eq_zero.mp (he i)

end

#print axioms ambientSelector_apply
#print axioms rank_independent_infinite
#print axioms multiplicities_infinite

end TensorTDA.Thin.Pattern
