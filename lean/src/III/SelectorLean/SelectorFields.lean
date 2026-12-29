import SelectorRecovery
import SelectorTransfer
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Field choices for separation of the connected summands

All tests use coefficients in the ground field if it has more than two
elements. For any ground field one may instead work over its rational
function field in one variable, retaining isomorphism over the ground field.
-/

namespace TensorTDA.Thin.Diagram

noncomputable section

open scoped Classical

variable {K L P I J : Type*} [Field K] [Field L] [PartialOrder P] [Fintype P]
  [Fintype I] [Fintype J] (a : I → Diagram P K) (b : J → Diagram P K)

/-- The finite case uses ThinLean. The infinite case uses the selector. -/
theorem recovery_gt_two (hq : 2 < ENat.card K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank a Y = testRank b Y) ↔
      ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  rcases finite_or_infinite K with hfin | hinf
  · letI := Fintype.ofFinite K
    rw [ENat.card_eq_coe_fintype_card] at hq
    exact recovery (by exact_mod_cast hq) a b ha hb
  · exact recovery_infinite a b ha hb

/-- Recovery descends from every extension field of size greater than two. -/
theorem recovery_extension (φ : K →+* L) (hq : 2 < ENat.card L)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank (extendFamily φ a) Y = testRank (extendFamily φ b) Y) ↔
      ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  rw [recovery_gt_two (extendFamily φ a) (extendFamily φ b) hq
    (fun i => (extend_connected φ _).mpr (ha i))
    (fun j => (extend_connected φ _).mpr (hb j))]
  simp only [extendFamily, extend_isomorphic]

theorem complete_gt_two (hq : 2 < ENat.card K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank a Y = testRank b Y) ↔ NaturallyIsomorphic a b := by
  refine ⟨?_, fun hn => testRank_congr a b hn⟩
  intro hr
  obtain ⟨σ, he⟩ := (recovery_gt_two a b hq ha hb).mp hr
  exact matching_natural a b σ he

theorem complete_extension (φ : K →+* L) (hq : 2 < ENat.card L)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank (extendFamily φ a) Y = testRank (extendFamily φ b) Y) ↔
      NaturallyIsomorphic a b := by
  refine ⟨?_, fun hn => testRank_congr _ _ (extend_natural φ a b hn)⟩
  intro hr
  obtain ⟨σ, he⟩ := (recovery_extension a b φ hq ha hb).mp hr
  exact matching_natural a b σ he

theorem ratFunc_gt_two (K : Type*) [Field K] : 2 < ENat.card (RatFunc K) := by
  haveI : Infinite (RatFunc K) := Infinite.of_injective _ (RatFunc.algebraMap_injective K)
  rw [ENat.card_eq_top_of_infinite]
  exact WithTop.coe_lt_top 2

/-- Includes the two-element field. -/
theorem complete_ratFunc
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank (extendFamily (algebraMap K (RatFunc K)) a) Y =
      testRank (extendFamily (algebraMap K (RatFunc K)) b) Y) ↔
      NaturallyIsomorphic a b :=
  complete_extension _ _ _ (ratFunc_gt_two K) ha hb

end

#print axioms recovery_gt_two
#print axioms recovery_extension
#print axioms complete_gt_two
#print axioms complete_extension
#print axioms ratFunc_gt_two
#print axioms complete_ratFunc

end TensorTDA.Thin.Diagram
