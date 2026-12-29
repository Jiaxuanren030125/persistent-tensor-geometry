import Rectangles
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Finite endpoint candidates and the role of the common region

The two support masks change at face differences. Return equations can be
dropped at half differences between a birth and an upper face on the same
side. The finite candidate set works over every field at once.
-/

noncomputable section
open scoped ENNReal
namespace RectCI

universe u

section Candidates

variable {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y]

open Classical in
/-- All cross-list changes in the lower and finite upper comparisons. -/
def crossings (U : X → Box D) (V : Y → Box D) : Finset ℝ :=
  (Finset.univ.image (fun a : X × Y × D =>
    (V a.2.1).lo a.2.2 - (U a.1).lo a.2.2)) ∪
  ((Finset.univ.filter (fun a : X × Y × D =>
     (U a.1).bounded a.2.2 ∧ (V a.2.1).bounded a.2.2)).image
    (fun a => (V a.2.1).hi a.2.2 - (U a.1).hi a.2.2))

open Classical in
/-- Same-list changes in the return mask. -/
def deaths (U : X → Box D) : Finset ℝ :=
  (Finset.univ.filter (fun a : X × X × D => (U a.1).bounded a.2.2)).image
    (fun a => ((U a.1).hi a.2.2 - (U a.2.1).lo a.2.2) / 2)

/-- Candidate delays. Negative values can be ignored since zero is included. -/
def candidates (U : X → Box D) (V : Y → Box D) : Finset ℝ :=
  insert 0 ((crossings U V ∪ crossings V U) ∪ (deaths U ∪ deaths V))

theorem crossings_card (U : X → Box D) (V : Y → Box D) :
    (crossings U V).card ≤
      2 * (Fintype.card X * (Fintype.card Y * Fintype.card D)) := by
  classical
  unfold crossings
  rw [two_mul]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_image_le.trans (by simp [Fintype.card_prod])
  · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      (by simp [Fintype.card_prod]))

theorem deaths_card (U : X → Box D) :
    (deaths U).card ≤ Fintype.card X * (Fintype.card X * Fintype.card D) := by
  classical
  unfold deaths
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
    (by simp [Fintype.card_prod]))

/-- Quadratically many endpoint candidates for fixed dimension. -/
theorem candidates_card (U : X → Box D) (V : Y → Box D) :
    (candidates U V).card ≤
      (Fintype.card X ^ 2 + 4 * Fintype.card X * Fintype.card Y + Fintype.card Y ^ 2)
        * Fintype.card D + 1 := by
  let a := Fintype.card X
  let b := Fintype.card Y
  let d := Fintype.card D
  have he : (a ^ 2 + 4 * a * b + b ^ 2) * d =
      (2 * (a * (b * d)) + 2 * (b * (a * d))) + (a * (a * d) + b * (b * d)) := by ring
  change (candidates U V).card ≤ (a ^ 2 + 4 * a * b + b ^ 2) * d + 1
  rw [he]
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (crossings_card U V) (crossings_card V U)))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (deaths_card U) (deaths_card V))))

private theorem pull_arrow {U : X → Box D} {V : Y → Box D} {s t : ℝ}
    (h : ∀ r ∈ crossings U V, r ≤ t → r ≤ s)
    {i : X} {j : Y} (a : (U i).Arrow (V j) t) : (U i).Arrow (V j) s := by
  classical
  constructor
  · intro d
    have hm : (V j).lo d - (U i).lo d ∈ crossings U V := by
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(i, j, d), Finset.mem_univ _, rfl⟩)
    have ht : (V j).lo d ≤ (U i).lo d + t := a.1 d
    change (V j).lo d ≤ (U i).lo d + s
    linarith [h _ hm (by linarith)]
  · intro d hd
    obtain ⟨hb, ht⟩ := a.2 d hd
    have hm : (V j).hi d - (U i).hi d ∈ crossings U V := by
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hb⟩, rfl⟩)
    exact ⟨hb, by linarith [h _ hm (by linarith)]⟩

private theorem pull_return {K : Type u} [Field K] [DecidableEq X]
    {U : X → Box D} {s t : ℝ} {M : Matrix X X K}
    (h : ∀ r ∈ deaths U, r ≤ t → r ≤ s) (e : ReturnTest U t M) : ReturnTest U s M := by
  classical
  intro i k live
  apply e i k
  intro d hd
  have hm : ((U i).hi d - (U k).lo d) / 2 ∈ deaths U := Finset.mem_image.mpr
    ⟨(i, k, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩
  by_contra! bad
  linarith [live d hd, h _ hm (by linarith)]

variable [DecidableEq X] [DecidableEq Y]

/-- A threshold can be rounded down to the last candidate. The same matrices
certify feasibility before and after rounding. -/
theorem interleaved_at_candidate (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h : ∀ r ∈ candidates U V, r ≤ t → r ≤ s) :
    Interleaved K U V t ↔ Interleaved K U V s := by
  refine ⟨fun e => ?_, fun e => interleaved_mono e hst⟩
  obtain ⟨A, B, hA, hB, hAB, hBA⟩ := (interleaved_iff_test K U V (hs.trans hst)).mp e
  refine (interleaved_iff_test K U V hs).mpr ⟨A, B, ?_, ?_, ?_, ?_⟩
  · exact fun j i hji => pull_arrow (fun r hr => h r (by simp [candidates, hr])) (hA j i hji)
  · exact fun i j hij => pull_arrow (fun r hr => h r (by simp [candidates, hr])) (hB i j hij)
  · exact pull_return (fun r hr => h r (by simp [candidates, hr])) hAB
  · exact pull_return (fun r hr => h r (by simp [candidates, hr])) hBA

theorem distance_candidate (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D)
    {t : ℝ} (ht : 0 ≤ t) (he : dI K U V = ENNReal.ofReal t) : t ∈ candidates U V := by
  let S := (candidates U V).filter (· ≤ t)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ht⟩
  have hn : S.Nonempty := ⟨0, h0⟩
  let s := S.max' hn
  have hs : 0 ≤ s := Finset.le_max' S _ h0
  obtain ⟨hsC, hst⟩ := Finset.mem_filter.mp (S.max'_mem hn)
  have h : ∀ r ∈ candidates U V, r ≤ t → r ≤ s := fun r hr hrt =>
    Finset.le_max' S r (Finset.mem_filter.mpr ⟨hr, hrt⟩)
  have e := (interleaved_at_candidate K U V hs hst h).mp ((dI_le_iff K U V ht).mp he.le)
  have hts : t ≤ s := (ENNReal.ofReal_le_ofReal_iff hs).mp (he.ge.trans e.dI_le)
  exact (le_antisymm hst hts) ▸ hsC

/-- The extended distance is infinite or attained at a nonnegative candidate. -/
theorem distance_cases (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D) :
    dI K U V = ⊤ ∨
    ∃ t ∈ candidates U V, 0 ≤ t ∧ dI K U V = ENNReal.ofReal t ∧ Interleaved K U V t := by
  by_cases h : dI K U V = ⊤
  · exact Or.inl h
  · have e := (ENNReal.ofReal_toReal h).symm
    have ht := ENNReal.toReal_nonneg (a := dI K U V)
    exact Or.inr ⟨_, distance_candidate K U V ht e, ht, e, (dI_le_iff K U V ht).mp e.le⟩

end Candidates


section IntegerEndpoints

variable {D X Y : Type}

/-- All and only the actual finite faces must be integral. -/
def IntegralFaces (U : X → Box D) : Prop :=
  (∀ i d, ∃ a : ℤ, (U i).lo d = (a : ℝ)) ∧
  (∀ i d, (U i).bounded d → ∃ b : ℤ, (U i).hi d = (b : ℝ))

variable [Fintype D] [Fintype X] [Fintype Y] {U : X → Box D} {V : Y → Box D} {t : ℝ}

private theorem integer_crossing (hU : IntegralFaces U) (hV : IntegralFaces V)
    (h : t ∈ crossings U V) : ∃ a : ℤ, 2 * t = (a : ℝ) := by
  classical
  rcases Finset.mem_union.mp h with hl | hu
  · obtain ⟨⟨i, j, d⟩, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨a, ha⟩ := hU.1 i d
    obtain ⟨b, hb⟩ := hV.1 j d
    exact ⟨2 * (b - a), by simp [ha, hb]⟩
  · obtain ⟨⟨i, j, d⟩, hmem, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hmem
    obtain ⟨a, ha⟩ := hU.2 i d hi
    obtain ⟨b, hb⟩ := hV.2 j d hj
    exact ⟨2 * (b - a), by simp [ha, hb]⟩

private theorem integer_death (hU : IntegralFaces U) (h : t ∈ deaths U) :
    ∃ a : ℤ, 2 * t = (a : ℝ) := by
  classical
  obtain ⟨⟨i, j, d⟩, hmem, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b, hb⟩ := hU.2 i d (Finset.mem_filter.mp hmem).2
  obtain ⟨a, ha⟩ := hU.1 j d
  refine ⟨b - a, ?_⟩
  simp only [ha, hb, Int.cast_sub]
  ring

theorem integer_candidates (hU : IntegralFaces U) (hV : IntegralFaces V)
    (h : t ∈ candidates U V) : ∃ a : ℤ, 2 * t = (a : ℝ) := by
  simp only [candidates, Finset.mem_insert, Finset.mem_union] at h
  rcases h with rfl | ((h | h) | (h | h))
  · exact ⟨0, by simp⟩
  · exact integer_crossing hU hV h
  · exact integer_crossing hV hU h
  · exact integer_death hU h
  · exact integer_death hV h

/-- Integer endpoints give a half-integer finite distance, even for mixed
families containing both unbounded and bounded axes. -/
theorem integer_distance (K : Type u) [Field K] [DecidableEq X] [DecidableEq Y]
    (hU : IntegralFaces U) (hV : IntegralFaces V) :
    dI K U V = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ dI K U V = ENNReal.ofReal ((a : ℝ) / 2) := by
  rcases distance_cases K U V with h | ⟨t, hm, ht, he, _⟩
  · exact Or.inl h
  obtain ⟨a, ha⟩ := integer_candidates hU hV hm
  have hn : 0 ≤ (a : ℝ) := by linarith
  exact Or.inr ⟨a, by exact_mod_cast hn, he.trans (congrArg ENNReal.ofReal (by linarith))⟩

end IntegerEndpoints

section Boundary

/-- A one-element list of planar unit squares. -/
def squareAt (a : ℝ) (_ : Unit) : Box (Fin 2) :=
  Box.rect (fun _ => a) (fun _ => a + 1)

private theorem square_zero {K : Type u} [Field K] {A : Matrix Unit Unit K} {t : ℝ}
    (ht : t < 3) (hA : Supported (squareAt 0) (squareAt 3) t A) : A = 0 := by
  ext i j
  change A i j = 0
  by_contra h
  have h' := (hA i j h).1 0
  change (3 : ℝ) ≤ 0 + t at h'
  linarith

/-- The two unit squares die exactly at double shift one. At that shift
ordinary inverse matrices would give the wrong answer. -/
theorem separated_squares (K : Type u) [Field K] :
    dI K (squareAt 0) (squareAt 3) = ENNReal.ofReal (1 / 2 : ℝ) ∧
    ¬ InversePair K
      (fun y x => (squareAt 0 x).Arrow (squareAt 3 y) (1 / 2))
      (fun y x => (squareAt 3 y).Arrow (squareAt 0 x) (1 / 2)) := by
  constructor
  · apply le_antisymm
    · apply (distance_iff_test K _ _ (show 0 ≤ (1 / 2 : ℝ) by norm_num)).mpr
      refine ⟨0, 0, fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim, ?_, ?_⟩
      · intro i k h
        have h' := h 0 trivial
        change (3 : ℝ) + 1 / 2 + 1 / 2 < 3 + 1 at h'
        norm_num at h'
      · intro i k h
        have h' := h 0 trivial
        change (0 : ℝ) + 1 / 2 + 1 / 2 < 0 + 1 at h'
        norm_num at h'
    · apply lower_dI
      intro t e
      by_contra! h
      obtain ⟨A, B, hA, _, _, e'⟩ := (interleaved_iff_test K _ _ e.choose).mp e
      have eq := e' () () (by
        intro d _
        change (0 : ℝ) + t + t < 0 + 1
        linarith)
      rw [square_zero (by linarith) hA, Matrix.mul_zero, Matrix.zero_apply,
        Matrix.one_apply_eq] at eq
      exact zero_ne_one eq
  · rintro ⟨A, B, hAB, _, hA, _⟩
    have hz : A = 0 := square_zero (by norm_num : (1 / 2 : ℝ) < 3) hA
    have e := congrArg (fun M : Matrix Unit Unit K => M () ()) hAB
    change (A * B) () () = (1 : Matrix Unit Unit K) () () at e
    rw [hz, Matrix.zero_mul, Matrix.zero_apply, Matrix.one_apply_eq] at e
    exact zero_ne_one e

end Boundary

#print axioms crossings_card
#print axioms deaths_card
#print axioms candidates_card
#print axioms interleaved_at_candidate
#print axioms distance_candidate
#print axioms distance_cases
#print axioms integer_candidates
#print axioms integer_distance
#print axioms separated_squares

end RectCI
end

