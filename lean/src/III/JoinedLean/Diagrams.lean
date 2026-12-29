import Matrices
import QuiverSystem

/-!
# Matrix comparison of finite quiver diagrams

Only bases of the ambient matrix space and edge equation space enter.
The rank test and multiplicity identity share exactly the same matrices.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Module CategoryTheory PTG08
open scoped Classical

namespace PTG.Joined.Quivers

universe v w
variable {K J : Type*} [Field K] [Quiver.{w} J]
  {V W : J → ModuleCat.{v} K}

/-- Isomorphism means invertible vertex maps intertwining the original
arrows, including every labelled loop or parallel edge. -/
theorem intertwining_iff (a : Arrows V) (b : Arrows W) :
    Nonempty (rep a ≅ rep b) ↔
      ∃ c : ∀ i : J, V i ≃ₗ[K] W i, ∀ (i j : J) (t : i ⟶ j),
        (c j).toLinearMap.comp (a i j t) = (b i j t).comp (c i).toLinearMap := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun i ↦ (e.app ((Paths.of J).obj i)).toLinearEquiv, ?_⟩
    intro i j t
    have h := e.hom.naturality ((Paths.of J).map t)
    rw [rep_edge, rep_edge] at h
    exact congrArg ModuleCat.Hom.hom h
  · rintro ⟨c,h⟩
    let e : ∀ i : Paths J, (rep a).obj i ≅ (rep b).obj i := fun i ↦ (c i).toModuleIso
    have h' : ∀ (i j : J) (t : i ⟶ j),
        (rep a).map ((Paths.of J).map t) ≫ (e ((Paths.of J).obj j)).hom =
          (e ((Paths.of J).obj i)).hom ≫ (rep b).map ((Paths.of J).map t) := by
      intro i j t
      rw [rep_edge, rep_edge]
      exact ModuleCat.hom_ext (h i j t)
    refine ⟨NatIso.ofComponents e ?_⟩
    apply Paths.induction (V := J) (P := fun {i j} u ↦
      (rep a).map u ≫ (e j).hom = (e i).hom ≫ (rep b).map u)
    · simp
    · intro i j k p t hp
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, h' j k t, ← Category.assoc,
        hp, Category.assoc]

variable [Fintype K] {I B : Type*} [Fintype I] [Fintype B]
  (r : Basis I K (Ambient (sumSpace V W))) (s : Basis B K (Arrows (sumSpace V W)))

/-- True assigns the diagonal corners to D. False assigns the cross corners. -/
def diagramMatrix (diagonal : Bool) (a : Arrows V) (b : Arrows W) :
    Matrix (Lines (Fintype.card K) I B) (Cols (Fintype.card K) I B) K :=
  let e := first V W
  let f := second V W
  testMatrix r s (jointL V W (a,b)) e f (if diagonal then e else f)
    (if diagonal then f else e)

/-- One simultaneous affine construction for the two arrow arrays. -/
theorem diagramMatrix_affine (diagonal : Bool) :
    ∃ C : (Arrows V × Arrows W) →ₗ[K]
        Matrix (Lines (Fintype.card K) I B) (Cols (Fintype.card K) I B) K,
      ∀ a b, diagramMatrix r s diagonal a b = diagramMatrix r s diagonal 0 0 + C (a,b) := by
  let e := first V W
  let f := second V W
  obtain ⟨C,hC⟩ := testMatrix_affine r s e f (if diagonal then e else f)
    (if diagonal then f else e)
  refine ⟨C.comp (jointL V W), fun a b ↦ ?_⟩
  have hz : jointL V W (0,0) = 0 := map_zero (jointL V W)
  unfold diagramMatrix
  rw [hz]
  exact hC _

variable (a : Arrows V) (b : Arrows W)

abbrev JointEnd (a : Arrows V) (b : Arrows W) :=
  CategoryTheory.End (joint (rep a) (rep b))

include r in
omit [Fintype K] in
theorem jointEnd_finite : FiniteDimensional K (JointEnd a b) := by
  letI : FiniteDimensional K (Ambient (sumSpace V W)) := Module.Finite.of_basis r
  exact FiniteDimensional.of_injective (jointRead a b).toLinearMap
    (read_injective (joint (rep a) (rep b)))

/-- The complete two-matrix comparison on diagrams. -/
theorem diagram_iff :
    (diagramMatrix r s true a b).rank = (diagramMatrix r s false a b).rank ↔
      Nonempty (rep a ≅ rep b) := by
  letI : FiniteDimensional K (Ambient (sumSpace V W)) := Module.Finite.of_basis r
  letI : FiniteDimensional K (Arrows (sumSpace V W)) := Module.Finite.of_basis s
  letI : FiniteDimensional K (JointEnd a b) := jointEnd_finite r a b
  have h := matrices_iff_matched r s (jointL V W (a,b)) (jointRead a b)
    (read_injective _) (joint_range a b) (left_idem a b) (right_idem a b)
  rw [read_left, read_right] at h
  exact h.trans (matched_iff a b)

/-- Integer equality in any system of reduced blocks and for any two
finite orthogonal splittings into primitive projections. -/
theorem diagram_copies {T P Q : Type*} [Fintype T] [Fintype P] [Fintype Q]
    {F : T → Type*} {d : T → ℕ}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, FiniteDimensional K (F i)]
    (φ : (JointEnd a b ⧸ Ring.jacobson (JointEnd a b)) ≃ₐ[K] Blocks F d)
    {u : P → JointEnd a b} {v : Q → JointEnd a b}
    (hu : OrthogonalIdempotents u) (pu : ∀ i, Primitive (u i)) (su : ∑ i, u i = leftIdem a b)
    (hv : OrthogonalIdempotents v) (pv : ∀ i, Primitive (v i)) (sv : ∑ i, v i = rightIdem a b) :
    ((diagramMatrix r s true a b).rank : ℤ) - (diagramMatrix r s false a b).rank =
      ∑ i, (finrank K (F i) : ℤ) *
        ((copies (PTG08.factors φ) u i : ℤ) - copies (PTG08.factors φ) v i)^2 := by
  letI : FiniteDimensional K (Ambient (sumSpace V W)) := Module.Finite.of_basis r
  letI : FiniteDimensional K (Arrows (sumSpace V W)) := Module.Finite.of_basis s
  letI : FiniteDimensional K (JointEnd a b) := jointEnd_finite r a b
  have h := matrices_copies r s (jointL V W (a,b)) (jointRead a b)
    (read_injective _) (joint_range a b) φ hu pu hv pv
  dsimp only at h
  rw [su,sv,read_left,read_right] at h
  exact h

#print axioms intertwining_iff
#print axioms diagramMatrix_affine
#print axioms diagram_iff
#print axioms diagram_copies

end PTG.Joined.Quivers
