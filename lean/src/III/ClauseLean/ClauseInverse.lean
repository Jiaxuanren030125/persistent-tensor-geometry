import ClauseCompletion
import ClauseDecode
import ClauseEncode

/-!
# Clause satisfiability and constrained inverses

Both implications hold over every field for arbitrary finite variable sets
and arbitrary finite linearly ordered families of clauses. The order controls
the two correction families. No interval hypothesis is needed for this step.
-/

namespace PTG.Clause

variable (K : Type*) [Field K] {V C : Type} [DecidableEq V] [Fintype V]
  [LinearOrder C] [Fintype C] (F : C → V × Bool → Prop)

/-- Satisfiability is equivalent to the old masked product being the identity. -/
theorem rectangular_iff : Rectangular K forward (reverse F) ↔ Satisfiable F := by
  constructor
  · rintro ⟨A, B, h, ha, hb⟩
    exact ⟨readAssignment A, decode h ha hb⟩
  · rintro ⟨t, ht⟩
    choose pick hin htrue using ht
    exact ⟨_, _, encode_mul K t pick htrue, encodeA_supported K t,
      encodeB_supported K t pick hin⟩

/-- The added slots have exactly the right size and are free in both directions. -/
theorem padded_iff : InversePair K lower (upper F) ↔ Rectangular K forward (reverse F) :=
  padding_iff K forward (reverse F) lower (upper F) (square_card V C)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => ⟨trivial, trivial⟩)

/-- Main theorem. The masks are exactly the two support tables. -/
theorem inversePair_iff : InversePair K lower (upper F) ↔ Satisfiable F :=
  (padded_iff K F).trans (rectangular_iff K F)

/-- Changing the field cannot affect feasibility for these masks. -/
theorem field_independent (K' : Type*) [Field K'] :
    InversePair K lower (upper F) ↔ InversePair K' lower (upper F) :=
  (inversePair_iff K F).trans (inversePair_iff K' F).symm

#print axioms rectangular_iff
#print axioms padded_iff
#print axioms inversePair_iff
#print axioms field_independent

end PTG.Clause
