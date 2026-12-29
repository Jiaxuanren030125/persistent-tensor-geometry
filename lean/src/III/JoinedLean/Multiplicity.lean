import Sizes
import Summands
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts

/-!
# The exact multiplicity theorem on raw arrow matrices

One complete list of indecomposable summand types of the joint diagram
works for every decomposition of the two inputs. The weights are defined
using the actual endomorphism algebras of the represented summands.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
noncomputable section
open Module CategoryTheory CategoryTheory.Limits PTG08
open scoped Classical

namespace PTG.Joined.Arrays
open Quivers

universe u v w
variable {J : Type*} [Quiver.{w} J] {K : Type u} [Field K] [Fintype K]
  {n m : J → Type v} [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]
  [Fintype J] [∀ i j : J, Fintype (i ⟶ j)]
  (a : Input K n) (b : Input K m)

abbrev diagram (a : Input K n) := rep (decode K n a)
abbrev both (a : Input K n) (b : Input K m) := joint (diagram a) (diagram b)

omit [Fintype K] [∀ i j : J, Fintype (i ⟶ j)] in
theorem end_finite_input : FiniteDimensional K (CategoryTheory.End (diagram a)) := by
  letI : Finite (Paths J) := inferInstanceAs (Finite J)
  letI : ∀ i : Paths J, FiniteDimensional K ((diagram a).obj i) :=
    fun i ↦ inferInstanceAs (FiniteDimensional K (n i → K))
  exact end_finite _

omit [∀ i j : J, Fintype (i ⟶ j)] in
/-- Splittings exist for each input independently, even the zero input. -/
theorem input_splitting : ∃ (P : Type) (_ : Fintype P), Nonempty (Splitting (diagram a) P) := by
  letI := end_finite_input a
  exact has_splitting K _

/-- One representative of every isomorphism type of indecomposable
summand of the joint quiver representation. The displayed equality holds
for every pair of decompositions of the inputs into actual summands. -/
theorem query_delta :
    ∃ (l : ℕ) (T : Fin l → Piece (both a b)),
      (∀ U : Piece (both a b), ∃! t, Nonempty (U.obj ≅ (T t).obj)) ∧
      ∀ {P Q : Type*} [Fintype P] [Fintype Q]
        (D : Splitting (diagram a) P) (E : Splitting (diagram b) Q),
        ((query true a b).rank : ℤ) - (query false a b).rank =
          ∑ t, (finrank K (CategoryTheory.End (T t).obj ⧸
            Ring.jacobson (CategoryTheory.End (T t).obj)) : ℤ) *
            ((D.multiplicity (T t).obj : ℤ) - E.multiplicity (T t).obj)^2 := by
  letI : FiniteDimensional K (CategoryTheory.End (both a b)) :=
    jointEnd_finite (unitBasis K n m) (decode K n a) (decode K m b)
  obtain ⟨l,F,d,hfield,halg,hfin,hd,⟨φ⟩⟩ := exists_blocks K (CategoryTheory.End (both a b))
  obtain ⟨T,hT⟩ := representatives φ
  refine ⟨l,T,complete_representatives φ T hT,?_⟩
  intro P Q _ _ D E
  obtain ⟨hl,hr⟩ := joint_splits (diagram a) (diagram b)
  have h := query_copies a b φ
    (D.lift_orthogonal _ _ hl K) (D.lift_primitive _ _ hl) (D.lift_sum _ _ hl K)
    (E.lift_orthogonal _ _ hr K) (E.lift_primitive _ _ hr) (E.lift_sum _ _ hr K)
  rw [h]
  apply Finset.sum_congr rfl
  intro t _
  rw [degree_eq φ T hT, multiplicity_eq φ T hT D, multiplicity_eq φ T hT E]

#check input_splitting
#check query_delta
#print axioms input_splitting
#print axioms query_delta

end PTG.Joined.Arrays
