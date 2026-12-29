import Weights

/-!
# Real indecomposable summands and their residue weights

A splitting is a finite orthogonal family of split projections summing
to the identity. Multiplicity counts actual objects isomorphic to a given
one. The blocks are used to prove that the count has the desired value.
-/

set_option autoImplicit false
noncomputable section
open Module PTG08 CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace PTG.Joined

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {X W : C}

/-- An actual split indecomposable subobject of W. -/
structure Piece (W : C) where
  obj : C
  inc : obj ⟶ W
  ret : W ⟶ obj
  split : inc ≫ ret = 𝟙 obj
  indecomp : Indecomposable obj

def Piece.proj (P : Piece W) : CategoryTheory.End W :=
  CategoryTheory.End.of (P.ret ≫ P.inc)

/-- A decomposition into finitely many indecomposable summands. -/
structure Splitting (X : C) (P : Type*) [Fintype P] where
  term : P → Piece X
  orthogonal : OrthogonalIdempotents (fun j ↦ (term j).proj)
  total : ∑ j, (term j).proj = (1 : CategoryTheory.End X)

/-- Count summands up to isomorphism in the category itself. -/
def Splitting.multiplicity {P : Type*} [Fintype P] (D : Splitting X P) (T : C) : ℕ :=
  Nat.card {j : P // Nonempty ((D.term j).obj ≅ T)}

/-- View a summand of X as a summand of W. -/
def Piece.inside (U : Piece X) (i : X ⟶ W) (p : W ⟶ X) (hi : i ≫ p = 𝟙 X) :
    Piece W where
  obj := U.obj
  inc := U.inc ≫ i
  ret := p ≫ U.ret
  split := by rw [Category.assoc, ← Category.assoc i p, hi, Category.id_comp,U.split]
  indecomp := U.indecomp

variable [IsIdempotentComplete C]

theorem Piece.primitive (U : Piece W) : Primitive U.proj :=
  (primitive_split_iff U.inc U.ret U.split).mpr U.indecomp

theorem piece_of_primitive {e : CategoryTheory.End W} (he : Primitive e) :
    ∃ U : Piece W, U.proj = e := by
  obtain ⟨X,i,p,hi,hp,hX⟩ := primitive_represents he
  exact ⟨⟨X,i,p,hi,hX⟩,hp⟩

variable {K : Type*} [Field K] [CategoryTheory.Linear K C]

/-- The summand counts used below are always defined, including for zero. -/
theorem has_splitting (K : Type*) [Field K] [Fintype K] [CategoryTheory.Linear K C]
    (W : C) [FiniteDimensional K (CategoryTheory.End W)] :
    ∃ (P : Type) (_ : Fintype P), Nonempty (Splitting W P) := by
  obtain ⟨P,hP,u,hu,pu,su⟩ := exists_primitive_split K (1 : CategoryTheory.End W)
    (by rw [IsIdempotentElem,one_mul])
  choose T hT using fun j ↦ piece_of_primitive (pu j)
  exact ⟨P,hP,⟨⟨T,by simpa only [hT] using hu,by simpa only [hT] using su⟩⟩⟩

section Lift
variable {P : Type*} [Fintype P] (D : Splitting X P)
    (i : X ⟶ W) (p : W ⟶ X) (hi : i ≫ p = 𝟙 X)

/-- Explicit primitive projections in the ambient endomorphism algebra. -/
def Splitting.liftProj (D : Splitting X P) (i : X ⟶ W) (p : W ⟶ X)
    (hi : i ≫ p = 𝟙 X) (j : P) : CategoryTheory.End W :=
  ((D.term j).inside i p hi).proj

omit [IsIdempotentComplete C] in
theorem Splitting.lift_ext (K : Type*) [Field K] [CategoryTheory.Linear K C]
    (j : P) : D.liftProj i p hi j = extendEnd K i p (D.term j).proj := by
  change (p ≫ (D.term j).ret) ≫ (D.term j).inc ≫ i =
    p ≫ ((D.term j).ret ≫ (D.term j).inc) ≫ i
  simp only [Category.assoc]

theorem Splitting.lift_primitive (j : P) : Primitive (D.liftProj i p hi j) :=
  ((D.term j).inside i p hi).primitive

omit [IsIdempotentComplete C] in
theorem Splitting.lift_sum (K : Type*) [Field K] [CategoryTheory.Linear K C] :
    ∑ j, D.liftProj i p hi j = CategoryTheory.End.of (p ≫ i) := by
  simp_rw [D.lift_ext i p hi K]
  rw [← map_sum, D.total, extend_one]

theorem Splitting.lift_orthogonal (K : Type*) [Field K] [CategoryTheory.Linear K C] :
    OrthogonalIdempotents (D.liftProj i p hi) := by
  refine ⟨fun j ↦ (D.lift_primitive i p hi j).idem, ?_⟩
  intro j k hjk
  rw [D.lift_ext i p hi K,D.lift_ext i p hi K, ← extend_mul i p hi,
    D.orthogonal.ortho hjk,map_zero]

end Lift

section Types
variable [FiniteDimensional K (CategoryTheory.End W)]
  {I : Type*} {F : I → Type*} {d : I → ℕ}
  [∀ k, Field (F k)] [∀ k, Algebra K (F k)]
  (φ : (CategoryTheory.End W ⧸ Ring.jacobson (CategoryTheory.End W)) ≃ₐ[K] Blocks F d)

theorem unique_block (T : Piece W) : ∃! k, PTG08.factors φ T.proj k ≠ 0 := by
  have hp := T.primitive.map_nil (PTG08.factors φ) (factors_onto φ) (factors_nil φ)
  obtain ⟨k,hk,h0⟩ := hp.support (D := F) (d := d)
  refine ⟨k,?_,fun j hj ↦ Classical.byContradiction fun h ↦ hj (h0 j h)⟩
  intro h
  rw [h,Matrix.rank_zero] at hk
  exact Nat.zero_ne_one hk

/-- Choose one actual indecomposable summand for each simple factor. -/
theorem representatives [Fintype K] [∀ k, NeZero (d k)] :
    ∃ T : I → Piece W, ∀ k, PTG08.factors φ (T k).proj k ≠ 0 := by
  classical
  obtain ⟨P,hP,⟨D⟩⟩ := has_splitting K W
  let g := PTG08.factors φ
  have h (k : I) : ∃ j : P, g (D.term j).proj k ≠ 0 := by
    by_contra! hn
    have hz := congrArg (fun x ↦ g x k) D.total
    rw [map_sum,map_one,Finset.sum_apply,Pi.one_apply,Finset.sum_eq_zero (fun j _ ↦ hn j)] at hz
    exact zero_ne_one hz
  choose j hj using h
  exact ⟨fun k ↦ D.term (j k),hj⟩

variable (T : I → Piece W) (hT : ∀ k, PTG08.factors φ (T k).proj k ≠ 0)

include hT

theorem iso_iff_support (U : Piece W) (k : I) :
    Nonempty (U.obj ≅ (T k).obj) ↔ PTG08.factors φ U.proj k ≠ 0 := by
  have h := indecomposable_same_block φ U.inc U.ret (T k).inc (T k).ret
    U.split (T k).split U.indecomp (T k).indecomp
  rw [h]
  constructor
  · rintro ⟨j,hj,hk⟩
    have he := (unique_block φ (T k)).unique hk (hT k)
    subst j
    exact hj
  · intro hk
    exact ⟨k,hk,hT k⟩

/-- A complete list with no repeated isomorphism types. -/
theorem complete_representatives (U : Piece W) : ∃! k, Nonempty (U.obj ≅ (T k).obj) := by
  simp_rw [iso_iff_support φ T hT U]
  exact unique_block φ U

theorem multiplicity_eq {P : Type*} [Fintype P] (D : Splitting X P)
    (i : X ⟶ W) (p : W ⟶ X) (hi : i ≫ p = 𝟙 X) (k : I) :
    copies (PTG08.factors φ) (D.liftProj i p hi) k = D.multiplicity (T k).obj := by
  have he : (fun j ↦ PTG08.factors φ (D.liftProj i p hi j) k ≠ 0) =
      fun j ↦ Nonempty ((D.term j).obj ≅ (T k).obj) := by
    funext j
    exact propext (iso_iff_support φ T hT ((D.term j).inside i p hi) k).symm
  exact congrArg (fun r : P → Prop ↦ Nat.card (Subtype r)) he

/-- The field dimension in the sum is intrinsic to the summand. -/
theorem degree_eq [Fintype K] [Fintype I] [∀ k, FiniteDimensional K (F k)] (k : I) :
    finrank K (F k) =
      finrank K (CategoryTheory.End (T k).obj ⧸ Ring.jacobson (CategoryTheory.End (T k).obj)) :=
  (primitive_weight (T k).inc (T k).ret (T k).split φ (T k).primitive k (hT k)).symm

end Types

#print axioms has_splitting
#print axioms Splitting.lift_orthogonal
#print axioms representatives
#print axioms complete_representatives
#print axioms multiplicity_eq
#print axioms degree_eq

end PTG.Joined
