import SelectorComplete
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A finite coefficient field for binary input

The four-element extension already gives the extension-field test
conclusion over the two-element ground field.
-/

namespace TensorTDA.Thin.Diagram

noncomputable section

open scoped Classical

theorem four_card : ENat.card (GaloisField 2 2) = 4 := by
  letI := Fintype.ofFinite (GaloisField 2 2)
  have hc : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 (n := 2) (by decide)
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card]
  exact_mod_cast hc

variable {P I J : Type*} [PartialOrder P] [Fintype P] [Fintype I] [Fintype J]

/-- Binary diagrams can be compared using only a finite set of probes.
No minimality statement about the field size is required. -/
theorem rank_complete_binary (a : I → Diagram P (ZMod 2)) (b : J → Diagram P (ZMod 2)) :
    (∀ Y, testRank (extendFamily (algebraMap (ZMod 2) (GaloisField 2 2)) a) Y =
      testRank (extendFamily (algebraMap (ZMod 2) (GaloisField 2 2)) b) Y) ↔
      NaturallyIsomorphic a b := by
  apply rank_complete_extension
  rw [four_card]
  exact_mod_cast (show (2 : ℕ) < 4 by decide)

end

#print axioms four_card
#print axioms rank_complete_binary

end TensorTDA.Thin.Diagram
