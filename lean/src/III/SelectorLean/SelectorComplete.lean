import SelectorFields
import ThinSplit

/-!
# Separation of arbitrary finite sums of thin diagrams

Every comparison is of natural isomorphism over the original field.
The test field may be larger. Empty supports and disconnected summands
are handled by the connected splitting from ThinLean.
-/

namespace TensorTDA.Thin.Diagram

noncomputable section

open scoped Classical

variable {K L P I J : Type*} [Field K] [Field L] [PartialOrder P] [Fintype P]
  [Fintype I] [Fintype J] (a : I → Diagram P K) (b : J → Diagram P K)

/-- Ground-field coefficients suffice for every field of size greater than two. -/
theorem rank_complete_gt_two (hq : 2 < ENat.card K) :
    (∀ Y, testRank a Y = testRank b Y) ↔ NaturallyIsomorphic a b := by
  refine ⟨?_, fun h => testRank_congr a b h⟩
  intro hr
  have hs : ∀ Y, testRank (splitFamily a) Y = testRank (splitFamily b) Y :=
    fun Y => (testRank_congr a _ (split_natural a) Y).symm.trans
      ((hr Y).trans (testRank_congr b _ (split_natural b) Y))
  have he := (complete_gt_two _ _ hq (split_connected a) (split_connected b)).mp hs
  exact (split_natural a).trans (he.trans (split_natural b).symm)

/-- The infinite-field conclusion without any characteristic restriction. -/
theorem rank_complete_infinite [Infinite K] :
    (∀ Y, testRank a Y = testRank b Y) ↔ NaturallyIsomorphic a b := by
  apply rank_complete_gt_two
  rw [ENat.card_eq_top_of_infinite]
  exact WithTop.coe_lt_top 2

/-- Testing over an arbitrary extension of size greater than two
detects the isomorphism over K, even if K has only two elements. -/
theorem rank_complete_extension (φ : K →+* L) (hq : 2 < ENat.card L) :
    (∀ Y, testRank (extendFamily φ a) Y = testRank (extendFamily φ b) Y) ↔
      NaturallyIsomorphic a b := by
  refine ⟨?_, fun h => testRank_congr _ _ (extend_natural φ a b h)⟩
  intro hr
  have ea := extend_natural φ a _ (split_natural a)
  have eb := extend_natural φ b _ (split_natural b)
  have hs := (complete_extension _ _ φ hq (split_connected a) (split_connected b)).mp
    (fun Y => (testRank_congr _ _ ea Y).symm.trans
      ((hr Y).trans (testRank_congr _ _ eb Y)))
  exact (split_natural a).trans (hs.trans (split_natural b).symm)

/-- In particular one indeterminate suffices over every field. -/
theorem rank_complete_ratFunc :
    (∀ Y, testRank (extendFamily (algebraMap K (RatFunc K)) a) Y =
      testRank (extendFamily (algebraMap K (RatFunc K)) b) Y) ↔
      NaturallyIsomorphic a b :=
  rank_complete_extension _ _ _ (ratFunc_gt_two K)

/-- Natural isomorphism itself is reflected across any such extension. -/
theorem natural_extension_iff (φ : K →+* L) (hq : 2 < ENat.card L) :
    NaturallyIsomorphic (extendFamily φ a) (extendFamily φ b) ↔
      NaturallyIsomorphic a b :=
  (rank_complete_gt_two _ _ hq).symm.trans (rank_complete_extension a b φ hq)

end

#print axioms rank_complete_gt_two
#print axioms rank_complete_infinite
#print axioms rank_complete_extension
#print axioms rank_complete_ratFunc
#print axioms natural_extension_iff

end TensorTDA.Thin.Diagram
