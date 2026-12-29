import SignedMatching

/-!
# Moving odd occurrences before matching

The estimation step is independent of how the parity labels and count
inequalities arise. The displacement is one-sided and common to both
families, so restoring a matched pair costs at most one shift.
-/

namespace TensorTDA.Signed

noncomputable section

variable {D I J : Type*}

/-- An odd occurrence moves down by `s` in all coordinates. -/
def oddShift (A : I → D → ℝ) (odd : I → Bool) (s : ℝ) : I → D → ℝ :=
  fun i k => A i k - if odd i then s else 0

theorem odd_displacement (A : I → D → ℝ) (odd : I → Bool) {s : ℝ}
    (hs : 0 ≤ s) (i : I) (k : D) :
    A i k - s ≤ oddShift A odd s i k ∧ oddShift A odd s i k ≤ A i k := by
  unfold oddShift
  split <;> constructor <;> linarith

variable [Fintype D] {s h : ℝ}

/-- Undoing the shifts costs at most `s`, even if only one label is odd. -/
theorem restore_pair (A : I → D → ℝ) (B : J → D → ℝ) (a : I → Bool) (b : J → Bool)
    (hs : 0 ≤ s) {i : I} {j : J} (hij : dist (oddShift A a s i) (oddShift B b s j) ≤ h) :
    dist (A i) (B j) ≤ h + s := by
  have hh := dist_nonneg.trans hij
  apply (dist_pi_le_iff (add_nonneg hh hs)).mpr
  intro k
  have hk := (dist_pi_le_iff hh).mp hij k
  rw [Real.dist_eq, abs_le] at hk ⊢
  obtain ⟨ha, ha'⟩ := odd_displacement A a hs i k
  obtain ⟨hb, hb'⟩ := odd_displacement B b hs j k
  constructor <;> linarith only [hk.1, hk.2, ha, ha', hb, hb']

variable [Fintype I] [Fintype J]

/-- The size of the shift and the tolerance in the count tests can differ. -/
theorem match_of_oddShift (A : I → D → ℝ) (B : J → D → ℝ) (a : I → Bool) (b : J → Bool)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hc : CountShift (oddShift A a s) (oddShift B b s) h) :
    ∃ σ : I ≃ J, ∀ i,
      dist (A i) (B (σ i)) ≤ (2 * (Fintype.card I : ℝ) - 1) * h + s := by
  obtain ⟨σ, hσ⟩ := match_of_countShift _ _ hh hc
  exact ⟨σ, fun i => restore_pair A B a b hs (hσ i)⟩

/-- When the shift equals the tolerance, the bound is exactly `2K * h`. -/
theorem signed_count_bound (A : I → D → ℝ) (B : J → D → ℝ) (a : I → Bool) (b : J → Bool)
    (hh : 0 ≤ h) (hc : CountShift (oddShift A a h) (oddShift B b h) h) :
    ∃ σ : I ≃ J, ∀ i, dist (A i) (B (σ i)) ≤ 2 * (Fintype.card I : ℝ) * h := by
  obtain ⟨σ, hσ⟩ := match_of_oddShift A B a b hh hh hc
  exact ⟨σ, fun i => by linarith only [hσ i]⟩

/-- Equal-length lists of points in `ℝᵈ` are functions on `Fin K`. -/
theorem list_bound {d K : ℕ} (A B : Fin K → Fin d → ℝ) (hh : 0 ≤ h)
    (hab : ∀ p, lowerCount A p ≤ lowerCount B (fun k => p k + h))
    (hba : ∀ p, lowerCount B p ≤ lowerCount A (fun k => p k + h)) :
    ∃ σ : Equiv.Perm (Fin K), ∀ i, dist (A i) (B (σ i)) ≤ (2 * (K : ℝ) - 1) * h := by
  simpa only [Fintype.card_fin] using match_of_countShift A B hh ⟨hab, hba⟩

end

#print axioms odd_displacement
#print axioms restore_pair
#print axioms match_of_oddShift
#print axioms signed_count_bound
#print axioms list_bound

end TensorTDA.Signed

