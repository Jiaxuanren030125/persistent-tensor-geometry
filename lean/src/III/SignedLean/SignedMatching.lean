import SignedCounts
import SignedRuns
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Matching from shifted lower-orthant counts

In each coordinate, send every occurrence to the end of its run.
A lower orthant at a vector of run ends contains exactly the same
labels before and after this operation. Recovering the multiplicities
at the occupied vectors then gives an actual simultaneous matching.
-/

namespace TensorTDA.Signed

noncomputable section

open Finset
open scoped Classical

variable {D I J : Type*} [Fintype I] [Fintype J]

/-- Diagonal translation by `t` in every coordinate. -/
def shift (p : D → ℝ) (t : ℝ) : D → ℝ := fun k => p k + t

/-- Mutual inequalities for closed lower orthants after a diagonal shift. -/
def CountShift (A : I → D → ℝ) (B : J → D → ℝ) (t : ℝ) : Prop :=
  (∀ p, lowerCount A p ≤ lowerCount B (shift p t)) ∧
  (∀ p, lowerCount B p ≤ lowerCount A (shift p t))

/-- The finite support of both lists in a given coordinate. -/
def coords (A : I → D → ℝ) (B : J → D → ℝ) (k : D) : Finset ℝ :=
  (univ.image fun i => A i k) ∪ (univ.image fun j => B j k)

theorem mem_coords_left (A : I → D → ℝ) (B : J → D → ℝ) (i : I) (k : D) :
    A i k ∈ coords A B k :=
  mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i)))

theorem mem_coords_right (A : I → D → ℝ) (B : J → D → ℝ) (j : J) (k : D) :
    B j k ∈ coords A B k :=
  mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ j)))

theorem card_coords_le (A : I → D → ℝ) (B : J → D → ℝ) (k : D) :
    (coords A B k).card ≤ Fintype.card I + Fintype.card J := by
  unfold coords
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans_eq card_univ
  · exact card_image_le.trans_eq card_univ

/-- The vector of run maxima corresponding to a point. -/
def rounded (s : D → Finset ℝ) (t : ℝ) (x : D → ℝ) : D → ℝ :=
  fun k => runTop (s k) t (x k)

def Ends (s : D → Finset ℝ) (t : ℝ) (p : D → ℝ) : Prop :=
  ∀ k, RunEnd (s k) t (p k)

variable {s : D → Finset ℝ} {t : ℝ} {p : D → ℝ}

theorem ends_rounded (ht : 0 ≤ t) {x : D → ℝ} (hx : ∀ k, x k ∈ s k) :
    Ends s t (rounded s t x) :=
  fun k => (runTop_spec ht (hx k)).isEnd

theorem lowerCount_rounded (A : I → D → ℝ) (ht : 0 ≤ t)
    (hA : ∀ i k, A i k ∈ s k) (hp : Ends s t p) :
    lowerCount (rounded s t ∘ A) p = lowerCount A p := by
  unfold lowerCount
  refine congrArg Finset.card (filter_congr fun i _ => ?_)
  exact forall_congr' fun k => runTop_le_iff ht (hA i k) (hp k)

theorem lowerCount_shift_ends (A : I → D → ℝ) (ht : 0 ≤ t)
    (hA : ∀ i k, A i k ∈ s k) (hp : Ends s t p) :
    lowerCount A (shift p t) = lowerCount A p := by
  unfold lowerCount
  refine congrArg Finset.card (filter_congr fun i _ => ?_)
  exact ⟨fun h k => (hp k).2 _ (hA i k) (h k),
    fun h k => (h k).trans (le_add_of_nonneg_right ht)⟩

/-- Only run vectors actually attained by a label on either side. -/
def occupied (A : I → D → ℝ) (B : J → D → ℝ) (s : D → Finset ℝ) (t : ℝ) :
    Finset (D → ℝ) :=
  (univ.image (rounded s t ∘ A)) ∪ (univ.image (rounded s t ∘ B))

theorem ends_of_mem_occupied {A : I → D → ℝ} {B : J → D → ℝ} (ht : 0 ≤ t)
    (hA : ∀ i k, A i k ∈ s k) (hB : ∀ j k, B j k ∈ s k)
    (hp : p ∈ occupied A B s t) : Ends s t p := by
  rcases mem_union.mp hp with hl | hr
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    exact ends_rounded ht (hA i)
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hr
    exact ends_rounded ht (hB j)

/-- It suffices to test the occupied vectors of run maxima. -/
theorem match_rounded (A : I → D → ℝ) (B : J → D → ℝ) (ht : 0 ≤ t)
    (hA : ∀ i k, A i k ∈ s k) (hB : ∀ j k, B j k ∈ s k)
    (h : ∀ p ∈ occupied A B s t, lowerCount A p = lowerCount B p) :
    ∃ σ : I ≃ J, ∀ i, rounded s t (A i) = rounded s t (B (σ i)) := by
  refine match_of_lowerCount_eq (rounded s t ∘ A) (rounded s t ∘ B)
    ((univ.image (rounded s t ∘ A)) ∪ (univ.image (rounded s t ∘ B)))
    (fun i => mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i))))
    (fun j => mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ j)))) ?_
  intro q hq
  have he := ends_of_mem_occupied ht hA hB hq
  rw [lowerCount_rounded A ht hA he, lowerCount_rounded B ht hB he, h q hq]

/-- Equal counts at occupied vectors of run maxima give a matching whose error in
each coordinate is controlled by the number of distinct values there. -/
theorem match_runs_coord (A : I → D → ℝ) (B : J → D → ℝ) (ht : 0 ≤ t)
    (hA : ∀ i k, A i k ∈ s k) (hB : ∀ j k, B j k ∈ s k)
    (h : ∀ q ∈ occupied A B s t, lowerCount A q = lowerCount B q) :
    ∃ σ : I ≃ J, ∀ i k, |A i k - B (σ i) k| ≤ (((s k).card : ℝ) - 1) * t := by
  obtain ⟨σ, hσ⟩ := match_rounded A B ht hA hB h
  refine ⟨σ, fun i k => ?_⟩
  have he : runTop (s k) t (A i k) = runTop (s k) t (B (σ i) k) := congrFun (hσ i) k
  have h₁ := (runTop_spec ht (hA i k)).lower
  have h₂ := (runTop_spec ht (hB (σ i) k)).lower
  have b₁ := runTop_bound ht (hA i k)
  have b₂ := runTop_bound ht (hB (σ i) k)
  rw [abs_le]
  constructor <;> linarith only [he, h₁, h₂, b₁, b₂]

theorem CountShift.eq_at_ends {A : I → D → ℝ} {B : J → D → ℝ}
    (h : CountShift A B t) (ht : 0 ≤ t) (hp : Ends (coords A B) t p) :
    lowerCount A p = lowerCount B p := by
  have hab := h.1 p
  have hba := h.2 p
  rw [lowerCount_shift_ends B ht (mem_coords_right A B) hp] at hab
  rw [lowerCount_shift_ends A ht (mem_coords_left A B) hp] at hba
  exact le_antisymm hab hba

variable [Fintype D]

/-- The coordinate-run lemma for the sup metric on finite products of reals.
The hypotheses also force the two finite index types to have equal size. -/
theorem match_runs (A : I → D → ℝ) (B : J → D → ℝ) (ht : 0 ≤ t)
    (h : ∀ q, Ends (coords A B) t q → lowerCount A q = lowerCount B q) :
    ∃ σ : I ≃ J, ∀ i, dist (A i) (B (σ i)) ≤ (2 * (Fintype.card I : ℝ) - 1) * t := by
  obtain ⟨σ, hσ⟩ := match_runs_coord A B ht (mem_coords_left A B) (mem_coords_right A B)
    fun q hq => h q (ends_of_mem_occupied ht (mem_coords_left A B) (mem_coords_right A B) hq)
  refine ⟨σ, fun i => ?_⟩
  have hpos : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩ : 0 < Fintype.card I)
  apply (dist_pi_le_iff (mul_nonneg (by linarith only [hpos]) ht)).mpr
  intro k
  rw [Real.dist_eq]
  have hsize := card_coords_le A B k
  rw [← Fintype.card_congr σ] at hsize
  have hc : ((coords A B k).card : ℝ) ≤ ((Fintype.card I + Fintype.card I : ℕ) : ℝ) :=
    Nat.cast_le.mpr hsize
  rw [Nat.cast_add] at hc
  exact (hσ i k).trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) ht)

/-- Mutual count inequalities imply a simultaneous bijection at cost
`(2K - 1) * t`. Every occurrence is matched, even at a repeated point. -/
theorem match_of_countShift (A : I → D → ℝ) (B : J → D → ℝ)
    (ht : 0 ≤ t) (h : CountShift A B t) :
    ∃ σ : I ≃ J, ∀ i, dist (A i) (B (σ i)) ≤ (2 * (Fintype.card I : ℝ) - 1) * t :=
  match_runs A B ht fun _ hp => h.eq_at_ends ht hp

end

#print axioms mem_coords_left
#print axioms mem_coords_right
#print axioms card_coords_le
#print axioms ends_rounded
#print axioms lowerCount_rounded
#print axioms lowerCount_shift_ends
#print axioms ends_of_mem_occupied
#print axioms match_rounded
#print axioms match_runs_coord
#print axioms CountShift.eq_at_ends
#print axioms match_runs
#print axioms match_of_countShift

end TensorTDA.Signed

