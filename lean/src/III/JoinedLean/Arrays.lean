import Diagrams

/-!
# Two matrices from raw finite quiver arrays

The two inputs may have completely different basis sets at each vertex.
The query uses only those sets, the vertices and labelled edges, and
the input matrices. No decomposition is part of the query.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
noncomputable section
open Module CategoryTheory PTG08
open scoped Classical

namespace PTG.Joined.Arrays

open Quivers

universe u v w

variable {J : Type*} [Quiver.{w} J]

/-- A matrix with target rows and source columns on every labelled edge. -/
abbrev Input (K : Type u) (n : J → Type v) :=
  ∀ i j : J, (i ⟶ j) → Matrix (n j) (n i) K

def spaces (K : Type u) [Field K] (n : J → Type v) (i : J) : ModuleCat.{max u v} K :=
  ModuleCat.of K (n i → K)

/-- The basis labels of the joint vector space at i. -/
abbrev Joint (n m : J → Type v) (i : J) := n i ⊕ m i

/-- Matrix units in the joint vertex endomorphism space. -/
abbrev Units (n m : J → Type v) := Σ i : J, Joint n m i × Joint n m i

/-- Matrix units of the edge equation space, with edge labels kept. -/
abbrev EdgeUnits (n m : J → Type v) :=
  Σ i : J, Σ j : J, Σ _ : i ⟶ j, Joint n m j × Joint n m i

variable (K : Type u) [Field K] (n m : J → Type v)
  [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]

def decode : Input K n →ₗ[K] Arrows (spaces K n) where
  toFun a i j t := Matrix.toLin' (a i j t)
  map_add' a b := by
    funext i j t
    exact map_add Matrix.toLin' (a i j t) (b i j t)
  map_smul' c a := by
    funext i j t
    exact map_smul Matrix.toLin' c (a i j t)

def vertexBasis (i : J) :
    Basis (Joint n m i) K (sumSpace (spaces K n) (spaces K m) i) :=
  (Pi.basisFun K (n i)).prod (Pi.basisFun K (m i))

variable [Fintype J] [∀ i j : J, Fintype (i ⟶ j)]

def unitBasis :
    Basis (Units n m) K (Ambient (sumSpace (spaces K n) (spaces K m))) :=
  Pi.basis (fun i ↦ (vertexBasis K n m i).end)

def edgeBasis :
    Basis (EdgeUnits n m) K (Arrows (sumSpace (spaces K n) (spaces K m))) :=
  Pi.basis (fun i ↦ Pi.basis (fun j ↦ Pi.basis (fun _ : i ⟶ j ↦
    (vertexBasis K n m i).linearMap (vertexBasis K n m j))))

variable {K n m} [Fintype K]

abbrev TestRows (K : Type u) [Fintype K] (n m : J → Type v) :=
  Lines (Fintype.card K) (Units n m) (EdgeUnits n m)

abbrev TestCols (K : Type u) [Fintype K] (n m : J → Type v) :=
  Cols (Fintype.card K) (Units n m) (EdgeUnits n m)

/-- Both matrices have the same index sets. The Bool only routes corners. -/
def query (diagonal : Bool) (a : Input K n) (b : Input K m) :
    Matrix (TestRows K n m) (TestCols K n m) K :=
  diagramMatrix (unitBasis K n m) (edgeBasis K n m) diagonal (decode K n a) (decode K m b)

/-- Affine dependence on the raw arrow matrices in both inputs. -/
theorem query_affine (diagonal : Bool) :
    ∃ C : (Input K n × Input K m) →ₗ[K] Matrix (TestRows K n m) (TestCols K n m) K,
      ∀ a b, query diagonal a b = query diagonal (0 : Input K n) (0 : Input K m) + C (a,b) := by
  obtain ⟨C,hC⟩ := diagramMatrix_affine (unitBasis K n m) (edgeBasis K n m) diagonal
  refine ⟨C.comp ((decode K n).prodMap (decode K m)), fun a b ↦ ?_⟩
  unfold query
  rw [map_zero, map_zero]
  exact hC _ _

variable (a : Input K n) (b : Input K m)

/-- This is the ordinary quiver isomorphism problem on supplied arrays. -/
def Isomorphic (a : Input K n) (b : Input K m) : Prop :=
  ∃ c : ∀ i : J, (n i → K) ≃ₗ[K] (m i → K), ∀ (i j : J) (t : i ⟶ j) (x : n i → K),
    c j ((a i j t).mulVec x) = (b i j t).mulVec (c i x)

/-- Isomorphism iff equality of two explicit ranks. There is no simple
block, semisimplicity, path finiteness, or decomposition hypothesis. -/
theorem query_iff :
    (query true a b).rank = (query false a b).rank ↔ Isomorphic a b := by
  unfold query
  rw [diagram_iff, intertwining_iff]
  unfold Isomorphic
  apply exists_congr
  intro c
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro t
  exact LinearMap.ext_iff

/-- Joint diagram algebra, used only to interpret the value of the score. -/
abbrev EndAlg (a : Input K n) (b : Input K m) :=
  JointEnd (decode K n a) (decode K m b)

/-- Exact equality for the *same* two matrices. Input splittings are
arbitrary, including empty ones. -/
theorem query_copies {T P Q : Type*} [Fintype T] [Fintype P] [Fintype Q]
    {F : T → Type*} {d : T → ℕ}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, FiniteDimensional K (F i)]
    (φ : (EndAlg a b ⧸ Ring.jacobson (EndAlg a b)) ≃ₐ[K] Blocks F d)
    {x : P → EndAlg a b} {y : Q → EndAlg a b}
    (hx : OrthogonalIdempotents x) (px : ∀ i, Primitive (x i))
    (sx : ∑ i, x i = leftIdem (decode K n a) (decode K m b))
    (hy : OrthogonalIdempotents y) (py : ∀ i, Primitive (y i))
    (sy : ∑ i, y i = rightIdem (decode K n a) (decode K m b)) :
    ((query true a b).rank : ℤ) - (query false a b).rank =
      ∑ i, (finrank K (F i) : ℤ) *
        ((copies (PTG08.factors φ) x i : ℤ) - copies (PTG08.factors φ) y i)^2 :=
  diagram_copies (unitBasis K n m) (edgeBasis K n m) (decode K n a) (decode K m b)
    φ hx px sx hy py sy

#check query_affine
#check query_iff
#check query_copies

#print axioms query
#print axioms query_affine
#print axioms query_iff
#print axioms query_copies

end PTG.Joined.Arrays
