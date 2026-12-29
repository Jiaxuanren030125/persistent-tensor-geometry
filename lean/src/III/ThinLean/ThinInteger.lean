import ThinSlice

/-!
# From triangular residues to integer independence

An integer matrix that is triangular with diagonal entries one modulo
m > 1 has no nontrivial integer relation among its columns. We choose
a maximal size among the coefficients not divisible by m. No primality
assumption on m enters the proof.
-/

namespace TensorTDA.Thin

open scoped Classical

variable {I : Type*} [Fintype I]

/-- A relation in a single row isolates the maximal surviving coefficient. -/
theorem triangular_divides (m : ℤ) (size : I → ℕ) (D : I → I → ℤ)
    (hd : ∀ i j, size j ≤ size i → D i j ≡ (if j = i then 1 else 0) [ZMOD m])
    (c : I → ℤ) (hc : ∀ i, ∑ j, c j * D i j = 0) :
    ∀ i, m ∣ c i := by
  let s := Finset.univ.filter (fun i => ¬m ∣ c i)
  by_contra! hn
  obtain ⟨k, hk⟩ := hn
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s size hs
  have hmod (j : I) : c j * D i j ≡ c j * (if j = i then 1 else 0) [ZMOD m] := by
    by_cases hj : m ∣ c j
    · rw [Int.modEq_iff_dvd, ← mul_sub]
      exact dvd_mul_of_dvd_left hj _
    · have hj' : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact (hd i j (hmax j hj')).mul_left _
  have hdvd : m ∣ ∑ j, (c j * (if j = i then 1 else 0) - c j * D i j) :=
    Finset.dvd_sum fun j _ => Int.modEq_iff_dvd.mp (hmod j)
  rw [Finset.sum_sub_distrib, hc, sub_zero] at hdvd
  apply (Finset.mem_filter.mp hi).2
  simpa [mul_ite] using hdvd

/-- Repeated division forces every coefficient to vanish. -/
theorem triangular_independent (m : ℤ) (hm : 1 < m) (size : I → ℕ) (D : I → I → ℤ)
    (hd : ∀ i j, size j ≤ size i → D i j ≡ (if j = i then 1 else 0) [ZMOD m])
    (c : I → ℤ) (hc : ∀ i, ∑ j, c j * D i j = 0) :
    ∀ i, c i = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hp (n : ℕ) : ∀ i, m ^ n ∣ c i := by
    induction n with
    | zero => simp
    | succ n ih =>
      choose d hd' using ih
      have hr (i : I) : ∑ j, d j * D i j = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero n hm0)
        rw [mul_zero, Finset.mul_sum]
        simp_rw [← mul_assoc, ← hd']
        exact hc i
      intro i
      rw [hd' i, pow_succ]
      exact mul_dvd_mul_left _ (triangular_divides m size D hd d hr i)
  intro i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hp (c i).natAbs i)
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by omega)

#print axioms triangular_divides
#print axioms triangular_independent

end TensorTDA.Thin

