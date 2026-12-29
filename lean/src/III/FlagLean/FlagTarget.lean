import FlagCost
import FlagGrid
import Mathlib.Data.Prod.Lex

/-!
# Breaking ties on a coordinate flag

Labels can have equal grades. A lexicographic order gives distinct ranks.
Each coarse step is bounded by its constituent refined steps, including
empty steps, by induction on the number of selected labels.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap
open scoped Classical

variable {K I A : Type*} [Field K] [Fintype I] [LinearOrder A]

def gradeStep (K : Type*) [Field K] (g : I → A) (a : A) : Step K (I → K) :=
  (coordSpace K (Finset.univ.filter fun i => g i < a),
    coordSpace K (Finset.univ.filter fun i => g i ≤ a))

def RefinesOrder (g : I → A) (x : I → ℕ) : Prop :=
  Function.Injective x ∧ ∀ ⦃i j⦄, g i < g j → x i < x j

theorem break_ties (g : I → A) : ∃ x : I → ℕ, RefinesOrder g x := by
  let e := Fintype.equivFin I
  let l : I → A ×ₗ Fin (Fintype.card I) := fun i => toLex (g i, e i)
  let B := fun i => Finset.univ.filter fun j => l j < l i
  let x := fun i => (B i).card
  have h : ∀ i j, l i < l j → x i < x j := by
    intro i j hij
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hij⟩
    intro hle
    have hi : i ∈ B j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hle hi)).2
  refine ⟨x, ?_, fun i j hij => h i j (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij))⟩
  intro i j he
  rcases lt_trichotomy (l i) (l j) with hlt | heq | hgt
  · exact False.elim ((h i j hlt).ne he)
  · exact e.injective (congrArg (fun z => (ofLex z).2) heq)
  exact False.elim ((h j i hgt).ne he.symm)

def Initial (x : I → ℕ) (S : Finset I) : Prop :=
  ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, x j < x i → j ∈ S

omit [Fintype I] in
theorem coord_mono {S U : Finset I} (h : S ⊆ U) : coordSpace K S ≤ coordSpace K U :=
  fun _ hv i hi => hv i fun hs => hi (h hs)

theorem initial_cost (x : I → ℕ) (hx : Function.Injective x)
    (f : Step K (I → K) → ℕ) (hf : IsCost f) (S U : Finset I)
    (hS : Initial x S) (hU : Initial x U) (h : S ⊆ U) :
    f (coordSpace K S, coordSpace K U) ≤
      ∑ i ∈ U \ S, f (gradeStep K x (x i)) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : S = U
    · rw [he, hf.zero]
      exact Nat.zero_le _
    have hne : (U \ S).Nonempty := Finset.sdiff_nonempty.mpr
      (fun hu => he (Finset.Subset.antisymm h hu))
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (U \ S) x hne
    obtain ⟨hiU, hiS⟩ := Finset.mem_sdiff.mp hi
    have htop : ∀ j ∈ U, x j ≤ x i := by
      intro j hj
      by_cases hjS : j ∈ S
      · exact le_of_not_gt fun hji => hiS (hS hjS hji)
      exact hmax j (Finset.mem_sdiff.mpr ⟨hj, hjS⟩)
    have hiff : ∀ j, j ∈ U ↔ x j ≤ x i := by
      intro j
      refine ⟨htop j, ?_⟩
      intro hj
      rcases hj.eq_or_lt with he' | hlt
      · rw [hx he']
        exact hiU
      exact hU hiU hlt
    have hiff' : ∀ j, j ∈ U.erase i ↔ x j < x i := by
      intro j
      rw [Finset.mem_erase, hiff]
      exact ⟨fun h' => lt_of_le_of_ne h'.2 (fun e => h'.1 (hx e)),
        fun h' => ⟨fun e => h'.ne (congrArg x e), h'.le⟩⟩
    have hs : S ⊆ U.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hij => hiS (hij ▸ hj), h hj⟩
    have hi' : Initial x (U.erase i) := fun j hj k hk =>
      (hiff' k).mpr (hk.trans ((hiff' j).mp hj))
    have hg : gradeStep K x (x i) = (coordSpace K (U.erase i), coordSpace K U) := by
      have h1 : (Finset.univ.filter fun j => x j < x i) = U.erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff']
      have h2 : (Finset.univ.filter fun j => x j ≤ x i) = U := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      rw [gradeStep, h1, h2]
    have hd : insert i (U.erase i \ S) = U \ S := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hiU, hiS]
      simp [hj]
    have hn : i ∉ U.erase i \ S := by simp
    calc
      _ ≤ f (coordSpace K S, coordSpace K (U.erase i)) +
          f (coordSpace K (U.erase i), coordSpace K U) :=
        hf.split (coord_mono hs) (coord_mono (Finset.erase_subset _ _))
      _ ≤ (∑ j ∈ U.erase i \ S, f (gradeStep K x (x j))) +
          f (coordSpace K (U.erase i), coordSpace K U) :=
        Nat.add_le_add_right (ih _ (Finset.erase_ssubset hiU) hi' hs) _
      _ = _ := by rw [← hd, Finset.sum_insert hn, hg, add_comm]

theorem refine_target [Fintype A] (g : I → A) (x : I → ℕ) (hx : RefinesOrder g x)
    (f : Step K (I → K) → ℕ) (hf : IsCost f) :
    (∑ a, f (gradeStep K g a)) ≤ ∑ i, f (gradeStep K x (x i)) := by
  let S := fun a => Finset.univ.filter fun i => g i < a
  let U := fun a => Finset.univ.filter fun i => g i ≤ a
  have hweak : ∀ i j, x j < x i → g j ≤ g i := fun i j h =>
    le_of_not_gt fun h' => h.not_ge (hx.2 h').le
  have hS : ∀ a, Initial x (S a) := fun a i hi j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hweak i j hj).trans_lt
      (Finset.mem_filter.mp hi).2⟩
  have hU : ∀ a, Initial x (U a) := fun a i hi j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hweak i j hj).trans
      (Finset.mem_filter.mp hi).2⟩
  have h : ∀ a, S a ⊆ U a := fun _ _ hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩
  have he : ∀ a i, i ∈ U a \ S a → g i = a := by
    intro a i hi
    obtain ⟨hu, hs⟩ := Finset.mem_sdiff.mp hi
    exact le_antisymm (Finset.mem_filter.mp hu).2 (le_of_not_gt fun hlt =>
      hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  have hd : (↑(Finset.univ : Finset A) : Set A).PairwiseDisjoint (fun a => U a \ S a) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun i hi hi' => hab ((he _ i hi).symm.trans (he _ i hi'))
  calc
    _ ≤ ∑ a, ∑ i ∈ U a \ S a, f (gradeStep K x (x i)) := Finset.sum_le_sum
      fun a _ => initial_cost x hx.1 f hf _ _ (hS a) (hU a) (h a)
    _ ≤ _ := by
      rw [← Finset.sum_biUnion hd]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

#print axioms break_ties
#print axioms initial_cost
#print axioms refine_target

end
end TensorTDA.Flag
