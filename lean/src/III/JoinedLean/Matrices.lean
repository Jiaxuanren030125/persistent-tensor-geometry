import Comparison
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix indices built from the ambient indices alone

I indexes the ambient algebra and J the edge equation space. Each tensor
power contributes words of length q. The result never indexes a basis of
a kernel, a radical, or a multiplicity space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Module PTG08
open scoped Classical

namespace PTG.Joined

abbrev HIndex (q : ℕ) (I J : Type*) :=
  J ⊕ (Σ _ : Fin q, Fin q → I ⊕ J) ⊕ (Fin q → I) ⊕ I

abbrev AuxIndex (q : ℕ) (I J : Type*) :=
  ((I ⊕ (Fin q → I) ⊕ (Fin q → I)) × I) ⊕ (HIndex q I J × J)

abbrev OutputIndex (q : ℕ) (I J : Type*) :=
  J ⊕ (HIndex q I J × I)

abbrev Cols (q : ℕ) (I J : Type*) :=
  ((I ⊕ AuxIndex q I J) ⊕ (I ⊕ AuxIndex q I J)) ⊕ I ⊕ I

abbrev Lines (q : ℕ) (I J : Type*) :=
  (OutputIndex q I J ⊕ OutputIndex q I J) ⊕ J ⊕ J

variable {K R U I J : Type*} [Field K] [Fintype K] [Ring R] [Algebra K R]
  [AddCommGroup U] [Module K U]

local notation "q₀" => Fintype.card K

def wordBasis {V : Type*} [AddCommMonoid V] [Module K V] (b : Basis I K V) (n : ℕ) :
    Basis (Fin n → I) K (TensorPower K n V) :=
  Basis.piTensorProduct (fun _ : Fin n ↦ b)

def hBasis (b : Basis I K R) (c : Basis J K U) :
    Basis (HIndex q₀ I J) K (HRows K R U) :=
  c.prod ((Pi.basis (fun _ : Fin q₀ ↦ wordBasis (b.prod c) q₀)).prod
    ((wordBasis b q₀).prod b))

variable [Fintype I] [Fintype J] (b : Basis I K R) (c : Basis J K U)

def auxBasis : Basis (AuxIndex q₀ I J) K (Aux K R U) :=
  (b.linearMap (b.prod ((wordBasis b q₀).prod (wordBasis b q₀)))).prod
    (c.linearMap (hBasis b c))

def outBasis : Basis (OutputIndex q₀ I J) K (Rows K R U) :=
  c.prod (b.linearMap (hBasis b c))

def colBasis : Basis (Cols q₀ I J) K
    (((R × Aux K R U) × (R × Aux K R U)) × R × R) :=
  let a := b.prod (auxBasis b c)
  (a.prod a).prod (b.prod b)

def rowBasis : Basis (Lines q₀ I J) K
    ((Rows K R U × Rows K R U) × U × U) :=
  let a := outBasis b c
  (a.prod a).prod (c.prod c)

/-- One of the two actual matrices, assembled without solving any system. -/
def testMatrix (L : R →ₗ[K] U) (e f p q : R) : Matrix (Lines q₀ I J) (Cols q₀ I J) K :=
  LinearMap.toMatrix (colBasis b c) (rowBasis b c) (test b L e f p q)

/-- Entries vary affinely as the arrow constraints vary. -/
theorem testMatrix_affine (e f p q : R) :
    ∃ C : (R →ₗ[K] U) →ₗ[K] Matrix (Lines q₀ I J) (Cols q₀ I J) K,
      ∀ L, testMatrix b c L e f p q =
        testMatrix b c (0 : R →ₗ[K] U) e f p q + C L := by
  obtain ⟨B,hB⟩ := test_affine (U := U) b e f p q
  let T := LinearMap.toMatrix (colBasis b c) (rowBasis b c)
  exact ⟨T.toLinearMap.comp B, fun L ↦ (congrArg T (hB L)).trans (map_add T _ _)⟩

theorem testMatrix_rank (L : R →ₗ[K] U) (e f p q : R) :
    (testMatrix b c L e f p q).rank = rk (test b L e f p q) := by
  unfold testMatrix rk
  rw [Matrix.rank_eq_finrank_range_toLin _ (rowBasis b c) (colBasis b c),
    Matrix.toLin_toMatrix]

variable {A : Type*} [Ring A] [Algebra K A]
  [FiniteDimensional K A] [FiniteDimensional K R] [FiniteDimensional K U]
  (L : R →ₗ[K] U) (j : A →ₐ[K] R) (hj : Function.Injective j)
  (hL : LinearMap.range j.toLinearMap = LinearMap.ker L)

include hj hL

/-- Exact decision by equality of two ordinary matrix ranks. -/
theorem matrices_iff_matched {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (testMatrix b c L (j e) (j f) (j e) (j f)).rank =
      (testMatrix b c L (j e) (j f) (j f) (j e)).rank ↔ Matched e f := by
  rw [testMatrix_rank, testMatrix_rank]
  exact test_iff_matched b L j hj hL he hf

/-- The rank difference agrees exactly with the weighted discrepancy in
any pair of primitive splittings. -/
theorem matrices_copies {T P Q : Type*} [Fintype T] [Fintype P] [Fintype Q]
    {F : T → Type*} {d : T → ℕ}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, FiniteDimensional K (F i)]
    (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks F d)
    {u : P → A} {v : Q → A}
    (hu : OrthogonalIdempotents u) (pu : ∀ i, Primitive (u i))
    (hv : OrthogonalIdempotents v) (pv : ∀ i, Primitive (v i)) :
    let e := j (∑ i, u i)
    let f := j (∑ i, v i)
    ((testMatrix b c L e f e f).rank : ℤ) - (testMatrix b c L e f f e).rank =
      ∑ i, (finrank K (F i) : ℤ) *
        ((copies (PTG08.factors φ) u i : ℤ) - copies (PTG08.factors φ) v i)^2 := by
  dsimp only
  rw [testMatrix_rank, testMatrix_rank]
  exact test_copies b L j hj hL φ hu pu hv pv

#print axioms colBasis
#print axioms rowBasis
#print axioms testMatrix_affine
#print axioms testMatrix_rank
#print axioms matrices_iff_matched
#print axioms matrices_copies

end PTG.Joined
