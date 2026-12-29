import SignedParity
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Birth times and the count test for finite lists

We compare times on positive lines with velocity normalized to have
minimum coordinate one. Matching on each such line is equivalent to
testing all lower-orthant counts. Diagonal lines alone suffice.
-/

namespace TensorTDA.Signed

noncomputable section

open Finset
open scoped Classical

variable {I J D P Q : Type*} [Fintype I] [Fintype J]

theorem lowerCount_transport [LE P] [LE Q] (A : I → P) (B : J → Q)
    {p : P} {q : Q} (f : I → J) (hf : Function.Injective f)
    (h : ∀ i, A i ≤ p → B (f i) ≤ q) : lowerCount A p ≤ lowerCount B q := by
  unfold lowerCount
  refine card_le_card_of_injOn f ?_ hf.injOn
  exact fun i hi => mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩

theorem lowerCount_reindex [LE P] (A : I → P) (e : J ≃ I) (p : P) :
    lowerCount (A ∘ e) p = lowerCount A p := by
  unfold lowerCount
  exact card_equiv e fun _ => by simp

theorem exists_increasing {n : ℕ} (A : I → ℝ) (h : Fintype.card I = n) :
    ∃ e : Fin n ≃ I, Monotone (A ∘ e) := by
  let e := (Fintype.equivFinOfCardEq h).symm
  exact ⟨(Tuple.sort (A ∘ e)).trans e, Tuple.monotone_sort (A ∘ e)⟩

theorem rank_le_iff {n : ℕ} (A : I → ℝ) (e : Fin n ≃ I)
    (he : Monotone (A ∘ e)) (i : Fin n) (x : ℝ) :
    i.val < lowerCount A x ↔ A (e i) ≤ x := by
  rw [← lowerCount_reindex A e x]
  apply Tuple.lt_card_le_iff_apply_le_of_monotone he

/-- Pair equal order statistics, respecting repetitions. -/
theorem real_match (A : I → ℝ) (B : J → ℝ) {h : ℝ} (hcard : Fintype.card I = Fintype.card J)
    (hab : ∀ x, lowerCount A x ≤ lowerCount B (x + h))
    (hba : ∀ x, lowerCount B x ≤ lowerCount A (x + h)) :
    ∃ σ : I ≃ J, ∀ i, |A i - B (σ i)| ≤ h := by
  obtain ⟨e, he⟩ := exists_increasing A rfl
  obtain ⟨f, hf⟩ := exists_increasing B hcard.symm
  refine ⟨e.symm.trans f, ?_⟩
  intro i
  obtain ⟨k, rfl⟩ := e.surjective i
  have h₁ := (rank_le_iff B f hf k _).mp
    (lt_of_lt_of_le ((rank_le_iff A e he k _).mpr le_rfl) (hab (A (e k))))
  have h₂ := (rank_le_iff A e he k _).mp
    (lt_of_lt_of_le ((rank_le_iff B f hf k _).mpr le_rfl) (hba (B (f k))))
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, abs_le]
  constructor <;> linarith only [h₁, h₂]

/-- Every coordinate velocity is at least one and at least one equals one. -/
def Normalized (v : D → ℝ) : Prop :=
  (∀ k, 1 ≤ v k) ∧ ∃ k, v k = 1

def lineAt (p v : D → ℝ) (u : ℝ) : D → ℝ := fun k => p k + u * v k

variable [Fintype D] [Nonempty D]

/-- The first time the positive line reaches or dominates the grade `x`. -/
def entry (p v x : D → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun k => (x k - p k) / v k

/-- An unconstrained bijection of projected times on one line. -/
def LineMatch (A : I → D → ℝ) (B : J → D → ℝ) (p v : D → ℝ) (h : ℝ) : Prop :=
  ∃ σ : I ≃ J, ∀ i, |entry p v (A i) - entry p v (B (σ i))| ≤ h

theorem entry_le_iff (p v x : D → ℝ) (hv : ∀ k, 1 ≤ v k) (u : ℝ) :
    entry p v x ≤ u ↔ x ≤ lineAt p v u := by
  unfold entry
  rw [sup'_le_iff, Pi.le_def]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun k => ?_
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hv k))]
  unfold lineAt
  constructor <;> intro h <;> linarith only [h]

theorem diagonal_entry_le_iff (p x : D → ℝ) (u : ℝ) :
    entry p 1 x ≤ u ↔ x ≤ shift p u := by
  rw [entry_le_iff p 1 x (fun _ => le_rfl)]
  simp only [Pi.le_def, lineAt, Pi.one_apply, mul_one, shift]

theorem line_lowerCount (A : I → D → ℝ) (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) (u : ℝ) :
    lowerCount (entry p v ∘ A) u = lowerCount A (lineAt p v u) := by
  unfold lowerCount
  exact congrArg Finset.card (filter_congr fun i _ => entry_le_iff p v (A i) hv u)

variable {A : I → D → ℝ} {B : J → D → ℝ} {h : ℝ}

/-- A diagonal matching may depend on the line's base point. -/
theorem countShift_of_diagonal (hm : ∀ p, LineMatch A B p 1 h) : CountShift A B h := by
  have hzero (p x : D → ℝ) : entry p 1 x ≤ 0 ↔ x ≤ p := by
    simpa only [Pi.le_def, shift, add_zero] using diagonal_entry_le_iff p x 0
  constructor
  · intro p
    obtain ⟨σ, hσ⟩ := hm p
    refine lowerCount_transport A B σ σ.injective ?_
    intro i hi
    apply (diagonal_entry_le_iff p _ h).mp
    linarith only [(hzero p _).mpr hi, (abs_le.mp (hσ i)).1]
  · intro p
    obtain ⟨σ, hσ⟩ := hm p
    refine lowerCount_transport B A σ.symm σ.symm.injective ?_
    intro j hj
    apply (diagonal_entry_le_iff p _ h).mp
    have he := (abs_le.mp (hσ (σ.symm j))).2
    rw [Equiv.apply_symm_apply] at he
    linarith only [(hzero p _).mpr hj, he]

theorem line_count_le (hh : 0 ≤ h) (hab : ∀ p, lowerCount A p ≤ lowerCount B (shift p h))
    (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) (u : ℝ) :
    lowerCount (entry p v ∘ A) u ≤ lowerCount (entry p v ∘ B) (u + h) := by
  rw [line_lowerCount A p v hv, line_lowerCount B p v hv]
  refine (hab _).trans (lowerCount_transport B B id Function.injective_id ?_)
  intro j hj k
  refine (hj k).trans ?_
  unfold shift lineAt
  linarith only [mul_le_mul_of_nonneg_left (hv k) hh]

theorem CountShift.lineMatch (hc : CountShift A B h) (hh : 0 ≤ h)
    (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) : LineMatch A B p v h := by
  obtain ⟨e, _⟩ := match_of_countShift A B hh hc
  exact real_match (entry p v ∘ A) (entry p v ∘ B) (Fintype.card_congr e)
    (line_count_le hh hc.1 p v hv) (line_count_le hh hc.2 p v hv)

/-- The finite-list version of the free comparison test, at every tolerance. -/
theorem countShift_iff_lines (hh : 0 ≤ h) :
    CountShift A B h ↔ ∀ p v, Normalized v → LineMatch A B p v h := by
  refine ⟨fun hc p v hv => hc.lineMatch hh p v hv.1, fun hl => ?_⟩
  exact countShift_of_diagonal fun p =>
    hl p 1 ⟨fun _ => le_rfl, ⟨Classical.arbitrary D, rfl⟩⟩

theorem countShift_iff_diagonals (hh : 0 ≤ h) :
    CountShift A B h ↔ ∀ p, LineMatch A B p 1 h :=
  ⟨fun hc p => hc.lineMatch hh p _ fun _ => le_rfl, countShift_of_diagonal⟩

end

#print axioms lowerCount_transport
#print axioms lowerCount_reindex
#print axioms exists_increasing
#print axioms rank_le_iff
#print axioms real_match
#print axioms entry_le_iff
#print axioms diagonal_entry_le_iff
#print axioms line_lowerCount
#print axioms countShift_of_diagonal
#print axioms line_count_le
#print axioms CountShift.lineMatch
#print axioms countShift_iff_lines
#print axioms countShift_iff_diagonals

end TensorTDA.Signed

