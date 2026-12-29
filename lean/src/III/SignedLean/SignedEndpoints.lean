import SignedLines

/-!
# Diagonal endpoint data imply the signed bound

On a fixed diagonal, pairs of the same parity represent matched births
or matched finite deaths. An opposite-parity pair consists of a birth
and its own death with length at most `h + s`. Equal spare entries fit
the latter case with length zero.

This file assumes these pairings of projected occurrences exist. It does
not identify the Betti lists or compute the barcode of a module.
-/

namespace TensorTDA.Signed

noncomputable section

variable {D I J : Type*} [Fintype D] [Nonempty D] {s h : ℝ}

/-- Allowed pairs of projected occurrences, with the two directions of
deletion distinguished by their parity. -/
inductive EndpointPair (h s : ℝ) : Bool → Bool → ℝ → ℝ → Prop
  | matched {x y : ℝ} {a : Bool} (near : |x - y| ≤ h) : EndpointPair h s a a x y
  | left {x y : ℝ} (order : x ≤ y) (short : y - x ≤ h + s) :
      EndpointPair h s false true x y
  | right {x y : ℝ} (order : y ≤ x) (short : x - y ≤ h + s) :
      EndpointPair h s true false x y

theorem EndpointPair.move {a b : Bool} {x y : ℝ} (hp : EndpointPair h s a b x y)
    (hsh : s ≤ h) :
    |(x - if a then s else 0) - (y - if b then s else 0)| ≤ h := by
  cases hp with
  | matched near => simpa only [sub_sub_sub_cancel_right] using near
  | left order short =>
    simp only [Bool.false_eq_true, if_false, if_true, sub_zero, abs_le]
    constructor <;> linarith only [hsh, order, short]
  | right order short =>
    simp only [Bool.false_eq_true, if_false, if_true, sub_zero, abs_le]
    constructor <;> linarith only [hsh, order, short]

theorem entry_oddShift (A : I → D → ℝ) (a : I → Bool) (p : D → ℝ) (s : ℝ) (i : I) :
    entry p 1 (oddShift A a s i) = entry p 1 (A i) - if a i then s else 0 := by
  apply eq_of_forall_ge_iff
  intro u
  rw [diagonal_entry_le_iff, sub_le_iff_le_add, diagonal_entry_le_iff, Pi.le_def, Pi.le_def]
  refine forall_congr' fun k => ?_
  unfold shift oddShift
  constructor <;> intro h <;> linarith only [h]

/-- Projected endpoints can be paired separately on each diagonal. The
choice of bijection is allowed to vary with the base point. -/
def DiagonalPairs (A : I → D → ℝ) (B : J → D → ℝ) (a : I → Bool) (b : J → Bool)
    (h s : ℝ) : Prop :=
  ∀ p, ∃ σ : I ≃ J, ∀ i,
    EndpointPair h s (a i) (b (σ i)) (entry p 1 (A i)) (entry p 1 (B (σ i)))

variable {A : I → D → ℝ} {B : J → D → ℝ} {a : I → Bool} {b : J → Bool}

theorem DiagonalPairs.lineMatch (hp : DiagonalPairs A B a b h s) (hsh : s ≤ h)
    (p : D → ℝ) : LineMatch (oddShift A a s) (oddShift B b s) p 1 h := by
  obtain ⟨σ, hσ⟩ := hp p
  refine ⟨σ, fun i => ?_⟩
  rw [entry_oddShift, entry_oddShift]
  exact (hσ i).move hsh

/-- In one coordinate the single origin-based diagonal already gives
a matching. There is no dependence on the number of occurrences. -/
theorem DiagonalPairs.one_parameter [Subsingleton D] (hp : DiagonalPairs A B a b h s)
    (hs : 0 ≤ s) (hsh : s ≤ h) :
    ∃ σ : I ≃ J, ∀ i, dist (A i) (B (σ i)) ≤ h + s := by
  have hent (x : D → ℝ) (k : D) : entry 0 1 x = x k := by
    apply eq_of_forall_ge_iff
    intro u
    rw [diagonal_entry_le_iff, Pi.le_def]
    simp only [shift, Pi.zero_apply, zero_add]
    exact ⟨fun hv => hv k, fun hk j => (Subsingleton.elim k j) ▸ hk⟩
  obtain ⟨σ, hσ⟩ := hp.lineMatch hsh 0
  refine ⟨σ, fun i => restore_pair A B a b hs ?_⟩
  apply (dist_pi_le_iff (hs.trans hsh)).mpr
  intro k
  have hi := hσ i
  rw [hent _ k, hent _ k] at hi
  exact (Real.dist_eq _ _).trans_le hi

variable [Fintype I] [Fintype J]

theorem DiagonalPairs.countShift (hp : DiagonalPairs A B a b h s)
    (hsh : s ≤ h) :
    CountShift (oddShift A a s) (oddShift B b s) h :=
  countShift_of_diagonal (hp.lineMatch hsh)

/-- The interpolated bound for deletions of length at most `h + s`. -/
theorem DiagonalPairs.matching (hp : DiagonalPairs A B a b h s)
    (hs : 0 ≤ s) (hsh : s ≤ h) :
    ∃ σ : I ≃ J, ∀ i,
      dist (A i) (B (σ i)) ≤ (2 * (Fintype.card I : ℝ) - 1) * h + s :=
  match_of_oddShift A B a b hs (hs.trans hsh) (hp.countShift hsh)

/-- Standard half-length deletion gives the factor `2K`. -/
theorem DiagonalPairs.signed_bound (hp : DiagonalPairs A B a b h h) (hh : 0 ≤ h) :
    ∃ σ : I ≃ J, ∀ i, dist (A i) (B (σ i)) ≤ 2 * (Fintype.card I : ℝ) * h :=
  signed_count_bound A B a b hh (hp.countShift le_rfl)

end

#print axioms EndpointPair.move
#print axioms entry_oddShift
#print axioms DiagonalPairs.lineMatch
#print axioms DiagonalPairs.one_parameter
#print axioms DiagonalPairs.countShift
#print axioms DiagonalPairs.matching
#print axioms DiagonalPairs.signed_bound

end TensorTDA.Signed

