import FlagSteps
import Mathlib.Order.Zorn

/-!
# Refinement estimates for costs on intervals of a flag

This file handles a whole source axis at once. Extending the chain of
endpoints to a maximal chain produces a finite thin flag. The comparison
holds simultaneously for every nonnegative subadditive interval cost.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

open scoped Classical

abbrev Step (K E : Type*) [Field K] [AddCommGroup E] [Module K E] :=
  Submodule K E × Submodule K E

structure IsCost (f : Step K E → ℕ) : Prop where
  zero : ∀ A, f (A, A) = 0
  split : ∀ {A B C}, A ≤ B → B ≤ C → f (A, C) ≤ f (A, B) + f (B, C)

variable {J T : Type*} [LinearOrder J] [LinearOrder T]

structure ChainFlag (K E J : Type*) [Field K] [AddCommGroup E] [Module K E] [LinearOrder J] where
  space : J → Submodule K E
  prior : J → Submodule K E
  le : ∀ j, prior j ≤ space j
  earlier : ∀ ⦃i j⦄, i < j → space i ≤ prior j

def ChainFlag.atStep (F : ChainFlag K E J) (j : J) : Step K E := (F.prior j, F.space j)

def ThinFlag.atStep (F : ThinFlag K E J) (j : J) : Step K E := (F.prior j, F.space j)

def lower (s : T → Submodule K E) (t : T) := ⨆ u < t, s u

theorem lower_le {s : T → Submodule K E} (hs : Monotone s) (t : T) :
    lower s t ≤ s t := iSup₂_le fun _ h => hs h.le

theorem lower_contains (s : T → Submodule K E) {a b : T} (h : a < b) :
    s a ≤ lower s b := by
  unfold lower
  exact le_iSup₂_of_le a h le_rfl

variable [Fintype T]

def segment (a b : T) : Finset T := Finset.univ.filter fun t => a < t ∧ t ≤ b

theorem segment_mem {a b t : T} : t ∈ segment a b ↔ a < t ∧ t ≤ b := by
  simp [segment]

theorem segment_cost (s : T → Submodule K E) (hs : Monotone s)
    (f : Step K E → ℕ) (hf : IsCost f) {a b : T} (hab : a ≤ b) :
    f (s a, s b) ≤ ∑ t ∈ segment a b, f (lower s t, s t) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rcases hab.eq_or_lt with he | h
    · rw [he, hf.zero]
      exact Nat.zero_le _
    let B := Finset.univ.filter fun t => t < b
    have ha : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    let m := B.max' ⟨a, ha⟩
    have hm : m < b := (Finset.mem_filter.mp (B.max'_mem ⟨a, ha⟩)).2
    have ham : a ≤ m := Finset.le_max' B a ha
    have hlow : lower s b = s m := le_antisymm
      (iSup₂_le fun u hu => hs (Finset.le_max' B u
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))) (lower_contains s hm)
    have hsub : insert b (segment a m) ⊆ segment a b := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact segment_mem.mpr ⟨h, le_rfl⟩
      obtain ⟨ha', hm'⟩ := segment_mem.mp ht
      exact segment_mem.mpr ⟨ha', hm'.trans hm.le⟩
    have hb : b ∉ segment a m := fun ht => hm.not_ge (segment_mem.mp ht).2
    calc
      _ ≤ f (s a, s m) + f (s m, s b) := hf.split (hs ham) (hs hm.le)
      _ ≤ (∑ t ∈ segment a m, f (lower s t, s t)) + f (s m, s b) :=
        Nat.add_le_add_right (ih m hm ham) _
      _ = ∑ t ∈ insert b (segment a m), f (lower s t, s t) := by
        rw [Finset.sum_insert hb, hlow, add_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub

variable [Fintype J]

theorem sum_segments (a b : J → T) (h : ∀ ⦃i j⦄, i < j → b i ≤ a j) (g : T → ℕ) :
    (∑ j, ∑ t ∈ segment (a j) (b j), g t) ≤ ∑ t, g t := by
  have hd : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint
      (fun j => segment (a j) (b j)) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro t hi hj
    obtain ⟨hai, hbi⟩ := segment_mem.mp hi
    obtain ⟨haj, hbj⟩ := segment_mem.mp hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haj.not_ge (hbi.trans (h hlt))
    exact hai.not_ge (hbj.trans (h hgt))
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [Fintype J] in
theorem ChainFlag.chain (F : ChainFlag K E J) :
    IsChain (· ≤ ·) (Set.range F.prior ∪ Set.range F.space) := by
  have hp : Monotone F.prior := by
    intro i j h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    exact (F.le i).trans (F.earlier h)
  have hs : Monotone F.space := by
    intro i j h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    exact (F.earlier h).trans (F.le j)
  have both : ∀ i j, F.prior i ≤ F.space j ∨ F.space j ≤ F.prior i := by
    intro i j
    rcases le_or_gt i j with h | h
    · exact Or.inl ((hp h).trans (F.le j))
    exact Or.inr (F.earlier h)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩) _
  · exact (le_total i j).imp (fun h => hp h) (fun h => hp h)
  · exact both i j
  · exact (both j i).symm
  exact (le_total i j).imp (fun h => hs h) (fun h => hs h)

#print axioms segment_cost
#print axioms sum_segments

end
end TensorTDA.Flag
