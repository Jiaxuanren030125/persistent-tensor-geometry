import FlagJump
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing the local bound along two flags

Each flag comes with a linear form cutting out its predecessor. The proof
only uses that the predecessor contains every earlier term. Rank jumps on
the fourth axis and strict dimension increases on the third give a bound
for the sum at a fixed pair of target positions.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

variable {J T : Type*} [LinearOrder J] [LinearOrder T]

structure CutFlag (K E J : Type*) [Field K] [AddCommGroup E] [Module K E] [LinearOrder J] where
  space : J → Submodule K E
  form : J → Dual K E
  earlier : ∀ ⦃i j⦄, i < j → space i ≤ space j ⊓ ker (form j)

theorem CutFlag.earlier_inf (F : CutFlag K E T) (Y : Submodule K E)
    {s t : T} (h : s < t) :
    Y ⊓ F.space s ≤ Y ⊓ F.space t ⊓ ker (F.form t) := by
  rw [inf_assoc]
  exact inf_le_inf le_rfl (F.earlier h)

variable [FiniteDimensional K E]

theorem contribution_info (p : Fin 4 → Dual K E) (Y : Submodule K E)
    (h : 0 < contribution p Y) :
    2 ≤ finrank K Y ∧ ∀ i, ¬ Y ≤ ker (p i) := by
  obtain ⟨hp, hr, _⟩ := (homology_pos_iff _).mp h
  constructor
  · have := core_dim (restrictForms p Y)
    omega
  intro i hle
  apply hp i
  ext x
  exact hle x.property

theorem no_second_jump (f : Fin 3 → Dual K E) (Y : Submodule K E)
    (F : CutFlag K E T) {s t : T} (hst : s < t)
    (hs : 0 < contribution (addFourth f (F.form s)) (Y ⊓ F.space s)) :
    contribution (addFourth f (F.form t)) (Y ⊓ F.space t) = 0 := by
  by_contra hn
  have ht := Nat.pos_of_ne_zero hn
  have hj := (fourth_jump _ _ _ hs).2.1
  have hj' := (fourth_jump _ _ _ ht).1
  have := rankOn_mono f (F.earlier_inf Y hst)
  omega

theorem row_bound [Fintype T] (f : Fin 3 → Dual K E) (Y : Submodule K E)
    (F : CutFlag K E T) :
    (∑ t, contribution (addFourth f (F.form t)) (Y ⊓ F.space t)) ≤ coefficient K := by
  by_cases he : ∃ t, 0 < contribution (addFourth f (F.form t)) (Y ⊓ F.space t)
  · obtain ⟨s, hs⟩ := he
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · exact four_bound _
    intro t _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · by_contra hn
      exact (Nat.ne_of_gt hs) (no_second_jump f Y F h (Nat.pos_of_ne_zero hn))
    exact no_second_jump f Y F h hs
  rw [Finset.sum_eq_zero (fun t _ => Nat.eq_zero_of_not_pos (fun h => he ⟨t, h⟩))]
  exact Nat.zero_le _

def thirdForms (x y : Dual K E) (F : CutFlag K E J) (j : J) : Fin 3 → Dual K E :=
  ![x, y, F.form j]

def entry (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T) (j : J) (t : T) : ℕ :=
  contribution (addFourth (thirdForms x y F j) (G.form t)) (Y ⊓ F.space j ⊓ G.space t)

theorem entry_info (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T) {j : J} {t : T}
    (h : 0 < entry x y Y F G j t) :
    2 ≤ finrank K (Y ⊓ F.space j : Submodule K E) ∧
    ¬ Y ⊓ F.space j ≤ ker (F.form j) ∧ ¬ Y ≤ ker x ∧ ¬ Y ≤ ker y := by
  obtain ⟨hd, hn⟩ := contribution_info _ _ h
  refine ⟨hd.trans (finrank_mono inf_le_left), ?_, ?_, ?_⟩
  · exact fun hle => hn 2 (inf_le_left.trans hle)
  · exact fun hle => hn 0 (inf_le_left.trans (inf_le_left.trans hle))
  exact fun hle => hn 1 (inf_le_left.trans (inf_le_left.trans hle))

variable [Fintype T]

def row (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T) (j : J) : ℕ :=
  ∑ t, entry x y Y F G j t

omit [FiniteDimensional K E] in
theorem entry_of_row_pos (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T) {j : J}
    (h : 0 < row x y Y F G j) :
    ∃ t, 0 < entry x y Y F G j t := by
  by_contra hn
  apply Nat.ne_of_gt h
  exact Finset.sum_eq_zero fun t _ => Nat.eq_zero_of_not_pos (fun hp => hn ⟨t, hp⟩)

theorem dim_strict (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T) {i j : J} (hij : i < j)
    (hj : 0 < row x y Y F G j) :
    finrank K (Y ⊓ F.space i : Submodule K E) <
      finrank K (Y ⊓ F.space j : Submodule K E) := by
  obtain ⟨t, ht⟩ := entry_of_row_pos _ _ _ _ _ hj
  have hn := (entry_info _ _ _ _ _ ht).2.1
  have hle := F.earlier_inf Y hij
  exact finrank_lt_finrank_of_lt (lt_of_le_of_ne (hle.trans inf_le_left)
    fun he => hn (he.ge.trans (hle.trans inf_le_right)))

variable [Fintype J]

theorem contributing_rows (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T) :
    (Finset.univ.filter fun j => 0 < row x y Y F G j).card ≤ finrank K Y - 1 := by
  let d := fun j => finrank K (Y ⊓ F.space j : Submodule K E)
  have he : (Finset.Icc 2 (finrank K Y)).card = finrank K Y - 1 := by
    rw [Nat.card_Icc]
    omega
  refine le_trans (Finset.card_le_card_of_injOn d ?_ ?_) he.le
  · intro j hj
    obtain ⟨t, ht⟩ := entry_of_row_pos x y Y F G (Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨(entry_info _ _ _ _ _ ht).1, finrank_mono inf_le_left⟩
  intro i hi j hj h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((dim_strict x y Y F G hlt (Finset.mem_filter.mp hj).2).ne h)
  · exact heq
  exact False.elim ((dim_strict x y Y F G hgt (Finset.mem_filter.mp hi).2).ne h.symm)

theorem slice_bound (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T) :
    (∑ j, row x y Y F G j) ≤ (finrank K Y - 1) * coefficient K := by
  let S := Finset.univ.filter fun j => 0 < row x y Y F G j
  have he : (∑ j, row x y Y F G j) = ∑ j ∈ S, row x y Y F G j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hn
    exact Nat.eq_zero_of_not_pos fun hp => hn (Finset.mem_filter.mpr ⟨hj, hp⟩)
  rw [he]
  calc
    _ ≤ ∑ _j ∈ S, coefficient K := Finset.sum_le_sum fun j _ =>
      row_bound (thirdForms x y F j) (Y ⊓ F.space j) G
    _ = S.card * coefficient K := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (contributing_rows x y Y F G)

theorem slice_pos (x y : Dual K E) (Y : Submodule K E)
    (F : CutFlag K E J) (G : CutFlag K E T)
    (h : 0 < ∑ j, row x y Y F G j) :
    ¬ Y ≤ ker x ∧ ¬ Y ≤ ker y := by
  by_contra hn
  apply Nat.ne_of_gt h
  apply Finset.sum_eq_zero
  intro j _
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨t, ht⟩ := entry_of_row_pos x y Y F G hp
  exact hn (entry_info _ _ _ _ _ ht).2.2

#print axioms no_second_jump
#print axioms row_bound
#print axioms contributing_rows
#print axioms slice_bound
#print axioms slice_pos

end
end TensorTDA.Flag
