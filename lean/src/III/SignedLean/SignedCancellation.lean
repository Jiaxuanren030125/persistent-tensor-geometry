import SignedEndpoints
import Mathlib.Data.Fintype.Sum

/-!
# Removing paired occurrences while retaining the original size bound

The `inl` labels are retained and the common `inr` labels are discarded.
The discarded points need only agree up to one step after shifting.
The old coordinate supports are kept throughout the argument.
-/

namespace TensorTDA.Signed

noncomputable section

open Finset
open scoped Classical

variable {D I J L P : Type*} [Fintype I] [Fintype J] [Fintype L]

theorem lowerCount_sum [LE P] (A : I ⊕ L → P) (p : P) :
    lowerCount A p = lowerCount (A ∘ Sum.inl) p + lowerCount (A ∘ Sum.inr) p := by
  unfold lowerCount
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp

variable {A : I ⊕ L → D → ℝ} {B : J ⊕ L → D → ℝ} {h s : ℝ}

/-- Paired discarded labels contribute equally at every old run vector. -/
theorem retained_eq_at_ends (hh : 0 ≤ h) (hc : CountShift A B h)
    (hclose : ∀ l k, |A (.inr l) k - B (.inr l) k| ≤ h)
    {p : D → ℝ} (hp : Ends (coords A B) h p) :
    lowerCount (A ∘ Sum.inl) p = lowerCount (B ∘ Sum.inl) p := by
  have he : lowerCount (A ∘ Sum.inr) p = lowerCount (B ∘ Sum.inr) p := by
    unfold lowerCount
    refine congrArg Finset.card (filter_congr fun l _ => ?_)
    constructor
    · intro ha k
      apply (hp k).2 _ (mem_coords_right A B (.inr l) k)
      have hak : A (.inr l) k ≤ p k := ha k
      linarith only [hak, (abs_le.mp (hclose l k)).1]
    · intro hb k
      apply (hp k).2 _ (mem_coords_left A B (.inr l) k)
      have hbk : B (.inr l) k ≤ p k := hb k
      linarith only [hbk, (abs_le.mp (hclose l k)).2]
  have ht := hc.eq_at_ends hh hp
  rw [lowerCount_sum A, lowerCount_sum B, he] at ht
  exact Nat.add_right_cancel ht

variable [Fintype D]

/-- Even discarding unequal points is allowed when each discarded pair
is at sup distance at most the tolerance. -/
theorem retained_match (hh : 0 ≤ h) (hc : CountShift A B h)
    (hclose : ∀ l k, |A (.inr l) k - B (.inr l) k| ≤ h) :
    ∃ σ : I ≃ J, ∀ i, dist (A (.inl i)) (B (.inl (σ i))) ≤
      (2 * (Fintype.card (I ⊕ L) : ℝ) - 1) * h := by
  let f : I → D → ℝ := A ∘ Sum.inl
  let g : J → D → ℝ := B ∘ Sum.inl
  have hf : ∀ i k, f i k ∈ coords A B k := fun i => mem_coords_left A B (.inl i)
  have hg : ∀ j k, g j k ∈ coords A B k := fun j => mem_coords_right A B (.inl j)
  obtain ⟨σ, hσ⟩ := match_runs_coord f g hh hf hg fun _ hp =>
    retained_eq_at_ends hh hc hclose (ends_of_mem_occupied hh hf hg hp)
  have hcard : Fintype.card (I ⊕ L) = Fintype.card (J ⊕ L) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_congr σ]
  refine ⟨σ, fun i => ?_⟩
  have hpos : (1 : ℝ) ≤ Fintype.card (I ⊕ L) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Sum.inl i⟩ : 0 < Fintype.card (I ⊕ L))
  apply (dist_pi_le_iff (mul_nonneg (by linarith only [hpos]) hh)).mpr
  intro k
  rw [Real.dist_eq]
  have hsize := card_coords_le A B k
  rw [← hcard] at hsize
  have hsize' : ((coords A B k).card : ℝ) ≤
      ((Fintype.card (I ⊕ L) + Fintype.card (I ⊕ L) : ℕ) : ℝ) := Nat.cast_le.mpr hsize
  rw [Nat.cast_add] at hsize'
  exact (hσ i k).trans (mul_le_mul_of_nonneg_right (by linarith only [hsize']) hh)

/-- Equal original grades can be cancelled regardless of the parity of
their two labels. The coefficient refers to the size before cancellation. -/
theorem cancel_equal (a : I ⊕ L → Bool) (b : J ⊕ L → Bool)
    (hs : 0 ≤ s) (hsh : s ≤ h)
    (hc : CountShift (oddShift A a s) (oddShift B b s) h)
    (heq : ∀ l, A (.inr l) = B (.inr l)) :
    ∃ σ : I ≃ J, ∀ i, dist (A (.inl i)) (B (.inl (σ i))) ≤
      (2 * (Fintype.card (I ⊕ L) : ℝ) - 1) * h + s := by
  have hclose (l : L) (k : D) :
      |oddShift A a s (.inr l) k - oddShift B b s (.inr l) k| ≤ h := by
    obtain ⟨ha, ha'⟩ := odd_displacement A a hs (.inr l) k
    obtain ⟨hb, hb'⟩ := odd_displacement B b hs (.inr l) k
    rw [abs_le]
    constructor <;> linarith only [hsh, ha, ha', hb, hb', congrFun (heq l) k]
  obtain ⟨σ, hσ⟩ := retained_match (hs.trans hsh) hc hclose
  exact ⟨σ, fun i => restore_pair A B a b hs (hσ i)⟩

theorem cancel_equal_signed (a : I ⊕ L → Bool) (b : J ⊕ L → Bool)
    (hh : 0 ≤ h) (hc : CountShift (oddShift A a h) (oddShift B b h) h)
    (heq : ∀ l, A (.inr l) = B (.inr l)) :
    ∃ σ : I ≃ J, ∀ i, dist (A (.inl i)) (B (.inl (σ i))) ≤
      2 * (Fintype.card (I ⊕ L) : ℝ) * h := by
  obtain ⟨σ, hσ⟩ := cancel_equal a b hh le_rfl hc heq
  exact ⟨σ, fun i => by linarith only [hσ i]⟩

end

#print axioms lowerCount_sum
#print axioms retained_eq_at_ends
#print axioms retained_match
#print axioms cancel_equal
#print axioms cancel_equal_signed

end TensorTDA.Signed

