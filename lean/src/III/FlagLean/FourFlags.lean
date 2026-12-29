import FlagProduct
import FlagTarget

/-!
# The full four-flag estimate, allowing ties and arbitrary jumps

The target orders are arbitrary maps of the relation labels to finite
chains. The source flags have no restriction on the size of a jump.
-/

namespace TensorTDA.Flag
noncomputable section
open Module Submodule LinearMap

variable {K I A B J T : Type*} [Field K] [Fintype I]
  [LinearOrder A] [LinearOrder B] [LinearOrder J] [LinearOrder T]
  [Fintype A] [Fintype B] [Fintype J] [Fintype T]

theorem four_flags_arbitrary (x : I → A) (y : I → B)
    (F : ChainFlag K (I → K) J) (G : ChainFlag K (I → K) T) :
    gridMass (gradeStep K x) (gradeStep K y) F.atStep G.atStep ≤
      coefficient K * (Fintype.card I + 1).choose 3 := by
  obtain ⟨u, hu⟩ := break_ties x
  obtain ⟨v, hv⟩ := break_ties y
  apply le_trans _ (grid_source u v hu.1 hv.1 F G)
  exact grid_refine (refine_target x u hu) (refine_target y v hv)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)

theorem four_flags_arbitrary_binary (x : I → A) (y : I → B)
    (F : ChainFlag K (I → K) J) (G : ChainFlag K (I → K) T) (hk : Nat.card K = 2) :
    gridMass (gradeStep K x) (gradeStep K y) F.atStep G.atStep ≤
      (Fintype.card I + 1).choose 3 := by
  simpa only [coefficient, if_pos hk, one_mul] using four_flags_arbitrary x y F G

#print axioms four_flags_arbitrary
#print axioms four_flags_arbitrary_binary

end
end TensorTDA.Flag
