import ClauseMasks
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Completing a prescribed pair of rectangular matrices

If `A * B = 1`, the extra columns may be any basis of the kernel of `A`.
The extra rows read the coordinates of the projection `1 - B * A` in that basis.
Both rectangular pieces are retained entry for entry.
-/

namespace PTG.Clause

open Matrix

/-- The one product required before padding, with both masks imposed. -/
def Rectangular (K : Type*) [Field K] {X Y : Type} [Fintype X] [DecidableEq Y]
    (L U : Y → X → Prop) : Prop :=
  ∃ A : Matrix Y X K, ∃ B : Matrix X Y K,
    A * B = 1 ∧ (∀ y x, A y x ≠ 0 → L y x) ∧ (∀ y x, B x y ≠ 0 → U y x)

section Completion

variable {K : Type*} [Field K] {X Y J : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]

/-- Complete any rectangular right inverse over a field. The extra rows and
columns have an arbitrary prescribed index type of the required cardinality. -/
theorem complete_inverse (A : Matrix Y X K) (B : Matrix X Y K) (h : A * B = 1)
    (hc : Fintype.card X = Fintype.card (Y ⊕ J)) :
    ∃ P : Matrix J X K, ∃ W : Matrix X J K,
      fromRows A P * fromCols B W = 1 ∧ fromCols B W * fromRows A P = 1 := by
  let a := A.toLin'
  let b := B.toLin'
  have hs (y : Y → K) : a (b y) = y := by
    change A.toLin' (B.toLin' y) = y
    rw [← Matrix.toLin'_mul_apply, h, Matrix.toLin'_one, LinearMap.id_apply]
  have hr : LinearMap.range a = ⊤ :=
    LinearMap.range_eq_top.mpr fun y => ⟨b y, hs y⟩
  have hd : Module.finrank K (LinearMap.ker a) = Module.finrank K (J → K) := by
    have r := LinearMap.finrank_range_add_finrank_ker a
    rw [hr, finrank_top, Module.finrank_pi, Module.finrank_pi, hc, Fintype.card_sum] at r
    rw [Module.finrank_pi]
    exact Nat.add_left_cancel r
  let e : LinearMap.ker a ≃ₗ[K] (J → K) := LinearEquiv.ofFinrankEq _ _ hd
  let proj : (X → K) →ₗ[K] LinearMap.ker a :=
    (LinearMap.id - b.comp a).codRestrict (LinearMap.ker a) (by
      intro x
      change a (x - b (a x)) = 0
      rw [map_sub, hs, sub_self])
  let p := e.toLinearMap.comp proj
  let w := (LinearMap.ker a).subtype.comp e.symm.toLinearMap
  have hw (x : X → K) : w (p x) = x - b (a x) := by
    change (e.symm (e (proj x))).val = _
    rw [e.symm_apply_apply]
    rfl
  have hfull : fromCols B w.toMatrix' * fromRows A p.toMatrix' = 1 := by
    rw [fromCols_mul_fromRows]
    apply Matrix.toLin'.injective
    rw [map_add, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
      Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
    change b (a x) + w (p x) = x
    rw [hw, add_sub_cancel]
  exact ⟨_, _, (Matrix.mul_eq_one_comm_of_card_eq X (Y ⊕ J) K hc).mp hfull, hfull⟩

/-- With free extra rows and columns, square feasibility is equivalent to
the constrained rectangular product on the old indices. -/
theorem padding_iff (K : Type*) [Field K] (L U : Y → X → Prop)
    (L' U' : (Y ⊕ J) → X → Prop)
    (hc : Fintype.card X = Fintype.card (Y ⊕ J))
    (hL : ∀ y x, L' (.inl y) x ↔ L y x) (hU : ∀ y x, U' (.inl y) x ↔ U y x)
    (hJ : ∀ j x, L' (.inr j) x ∧ U' (.inr j) x) :
    InversePair K L' U' ↔ Rectangular K L U := by
  constructor
  · rintro ⟨A, B, h, _, ha, hb⟩
    refine ⟨A.toRows₁, B.toCols₁, ?_, fun y x t => (hL y x).mp (ha _ _ t),
      fun y x t => (hU y x).mp (hb _ _ t)⟩
    ext y z
    have ht := congrArg (fun M : Matrix (Y ⊕ J) (Y ⊕ J) K => M (.inl y) (.inl z)) h
    simpa [Matrix.mul_apply, Matrix.one_apply] using ht
  · rintro ⟨A, B, h, ha, hb⟩
    obtain ⟨P, W, hp, hw⟩ := complete_inverse A B h hc
    refine ⟨_, _, hp, hw, ?_, ?_⟩
    · rintro (y | j) x t
      · exact (hL y x).mpr (ha y x t)
      · exact (hJ j x).1
    · rintro (y | j) x t
      · exact (hU y x).mpr (hb y x t)
      · exact (hJ j x).2

end Completion

#print axioms complete_inverse
#print axioms padding_iff

end PTG.Clause
