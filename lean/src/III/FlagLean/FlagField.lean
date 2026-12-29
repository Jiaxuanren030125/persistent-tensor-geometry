import FlagPencil
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The sharp local coefficient over every field

`Nat.card K = 2` means exactly two elements. In particular the improved
bound is about the size of the field, not its characteristic. We give
explicit four-form witnesses on a plane for both values of the bound.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

open scoped Classical

def coefficient (K : Type*) : ℕ := if Nat.card K = 2 then 1 else 2

theorem countWalls_le [Fintype I] (p : I → Dual K E) :
    countWalls p ≤ Fintype.card I :=
  Finset.card_image_le.trans_eq Finset.card_univ

theorem binary_pencil [Fintype I] [FiniteDimensional K E]
    (p : I → Dual K E) (hp : ∀ i, p i ≠ 0)
    (hr : normalRank p = 2) (hk : Nat.card K = 2) :
    countWalls p ≤ 3 := by
  let N := span K (Set.range p)
  let v : I → N := fun i => ⟨p i, subset_span (Set.mem_range_self i)⟩
  have hcard : Nat.card N = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hk, show finrank K N = 2 from hr]
    decide
  haveI : Finite N := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite N
  have h0 : (0 : N) ∉ Finset.univ.image v := by
    intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    exact hp i (congrArg Subtype.val hi)
  have hv := (insert (0 : N) (Finset.univ.image v)).card_le_univ
  rw [Finset.card_insert_of_notMem h0, ← Nat.card_eq_fintype_card, hcard] at hv
  have hle : countWalls p ≤ (Finset.univ.image v).card := by
    have hm : (Finset.univ.image v).image (fun x : N => ker x.val) =
        Finset.univ.image (walls p) := by
      rw [Finset.image_image]
      rfl
    rw [countWalls, ← hm]
    exact Finset.card_image_le
  omega

theorem four_bound [FiniteDimensional K E] (p : Fin 4 → Dual K E) :
    finrank K (Homology (walls p)) ≤ coefficient K := by
  have h4 : countWalls p ≤ 4 := (countWalls_le p).trans_eq (Fintype.card_fin _)
  rw [homology_formula]
  split
  · rename_i h
    unfold coefficient
    split
    · rename_i hk
      have := binary_pencil p h.1 h.2 hk
      omega
    omega
  exact Nat.zero_le _

theorem four_binary [FiniteDimensional K E] (p : Fin 4 → Dual K E) (hk : Nat.card K = 2) :
    finrank K (Homology (walls p)) ≤ 1 := by
  simpa [coefficient, hk] using four_bound p

theorem four_general [FiniteDimensional K E] (p : Fin 4 → Dual K E) :
    finrank K (Homology (walls p)) ≤ 2 :=
  (four_bound p).trans (by unfold coefficient; split <;> decide)

/-- A family with kernels at slopes infinity, zero, one and `t`. -/
def model (t : K) : Fin 4 → Dual K (K × K) :=
  let x := LinearMap.fst K K K
  let y := LinearMap.snd K K K
  ![y, x, x + y, x + t • y]

theorem model_nonzero (t : K) (i : Fin 4) : model t i ≠ 0 := by
  intro hi
  have hv := LinearMap.congr_fun hi ((1, 0) : K × K)
  have hw := LinearMap.congr_fun hi ((0, 1) : K × K)
  fin_cases i <;> simp [model] at hv hw

theorem model_rank (t : K) : normalRank (model t) = 2 := by
  have hc : core (walls (model t)) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨x, y⟩ h
    have hy : y = 0 := core_le _ 0 h
    have hx : x = 0 := core_le _ 1 h
    rw [hx, hy]
    exact zero_mem _
  have hd := core_dim (model t)
  rw [hc, finrank_bot, zero_add, Module.finrank_prod, Module.finrank_self] at hd
  exact hd

theorem model_three_distinct (t : K) :
    let H := walls (model t)
    H 0 ≠ H 1 ∧ H 0 ≠ H 2 ∧ H 1 ≠ H 2 := by
  intro H
  have h01 : H 0 ≠ H 1 := by
    intro h
    have hx : ((1, 0) : K × K) ∈ H 1 := h ▸ (by simp [H, walls, model] : ((1, 0) : K × K) ∈ H 0)
    simp [H, walls, model] at hx
  have h02 : H 0 ≠ H 2 := by
    intro h
    have hx : ((1, 0) : K × K) ∈ H 2 := h ▸ (by simp [H, walls, model] : ((1, 0) : K × K) ∈ H 0)
    simp [H, walls, model] at hx
  have h12 : H 1 ≠ H 2 := by
    intro h
    have hx : ((0, 1) : K × K) ∈ H 2 := h ▸ (by simp [H, walls, model] : ((0, 1) : K × K) ∈ H 1)
    simp [H, walls, model] at hx
  exact ⟨h01, h02, h12⟩

theorem model_first_three (t : K) :
    3 ≤ countWalls (model t) := by
  let H := walls (model t)
  obtain ⟨h01, h02, h12⟩ : H 0 ≠ H 1 ∧ H 0 ≠ H 2 ∧ H 1 ≠ H 2 := model_three_distinct t
  have h : ({H 0, H 1, H 2} : Finset (Submodule K (K × K))).card = 3 := by
    simp [h01, h02, h12]
  refine h.ge.trans (Finset.card_le_card ?_)
  intro U hU
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem model_four (t : K) (ht : t ≠ 0) (hu : t ≠ 1) :
    4 ≤ countWalls (model t) := by
  let H := walls (model t)
  have h03 : H 0 ≠ H 3 := by
    intro h
    have hx : ((1, 0) : K × K) ∈ H 3 := h ▸ (by simp [H, walls, model] : ((1, 0) : K × K) ∈ H 0)
    simp [H, walls, model] at hx
  have h13 : H 1 ≠ H 3 := by
    intro h
    have hx : ((0, 1) : K × K) ∈ H 3 := h ▸ (by simp [H, walls, model] : ((0, 1) : K × K) ∈ H 1)
    simp [H, walls, model, ht] at hx
  have h23 : H 2 ≠ H 3 := by
    intro h
    have hx : ((-1, 1) : K × K) ∈ H 3 := h ▸ (by simp [H, walls, model] : ((-1, 1) : K × K) ∈ H 2)
    simp [H, walls, model] at hx
    exact hu (by simpa using eq_neg_of_add_eq_zero_right hx)
  obtain ⟨h01, h02, h12⟩ : H 0 ≠ H 1 ∧ H 0 ≠ H 2 ∧ H 1 ≠ H 2 := model_three_distinct t
  have h : ({H 0, H 1, H 2, H 3} : Finset (Submodule K (K × K))).card = 4 := by
    simp [h01, h02, h03, h12, h13, h23]
  refine h.ge.trans (Finset.card_le_card ?_)
  intro U hU
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem four_sharp (K : Type*) [Field K] :
    ∃ p : Fin 4 → Dual K (K × K), finrank K (Homology (walls p)) = coefficient K := by
  by_cases hk : Nat.card K = 2
  · refine ⟨model (0 : K), le_antisymm (four_bound _) ?_⟩
    rw [coefficient, if_pos hk]
    have := model_first_three (0 : K)
    have := homology_rank_two _ (model_nonzero (0 : K)) (model_rank _)
    omega
  have hex : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    by_contra h
    exact hk ((Nat.card_eq_two_iff' (0 : K)).mpr
      ⟨1, one_ne_zero, fun t ht => by by_contra h1; exact h ⟨t, ht, h1⟩⟩)
  obtain ⟨t, ht, hu⟩ := hex
  refine ⟨model t, le_antisymm (four_bound _) ?_⟩
  rw [coefficient, if_neg hk]
  have := model_four t ht hu
  have := homology_rank_two _ (model_nonzero t) (model_rank _)
  omega

#print axioms binary_pencil
#print axioms four_bound
#print axioms four_general
#print axioms four_binary
#print axioms four_sharp

end
end TensorTDA.Flag
