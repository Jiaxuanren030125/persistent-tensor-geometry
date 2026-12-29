import TDA.Persistence.Modules
import TDA.Persistence.ErosionPiece

/-!
# Subquotient representatives up to natural isomorphism

The ambient diagram type permits arbitrary vector spaces and structure maps.
The original barcode consists of nonempty planar upset indicators.
Candidate erosion representatives may have arbitrary structure maps.
-/
namespace TDA.Erosion
noncomputable section
open scoped DirectSum

universe u v w z

/-- A real two-parameter persistence module over an arbitrary field. -/
structure Diagram (𝕜 : Type u) [Field 𝕜] where
  /-- The underlying type of the vector space at each grade. -/
  obj : Plane → Type v
  /-- The additive commutative group structure on each fiber. -/
  [add : ∀ p, AddCommGroup (obj p)]
  /-- The vector space structure over `𝕜` on each fiber. -/
  [modInst : ∀ p, Module 𝕜 (obj p)]
  /-- The linear structure map for each ordered pair of comparable grades `p ≤ q`. -/
  map : ∀ {p q}, p ≤ q → obj p →ₗ[𝕜] obj q
  /-- The structure map from a grade to itself is the identity. -/
  map_id : ∀ p, map (le_refl p) = LinearMap.id
  /-- Structure maps compose along chains of grades. -/
  map_comp : ∀ {p q r} (h : p ≤ q) (k : q ≤ r), (map k).comp (map h) = map (h.trans k)

attribute [instance] Diagram.add Diagram.modInst

variable {𝕜 : Type u} [Field 𝕜] {I J : Type}

namespace Diagram

/-- A natural family of isomorphisms, allowing different universes of fibers. -/
def Iso (M : Diagram.{u,v} 𝕜) (N : Diagram.{u,w} 𝕜) : Prop :=
  ∃ e : ∀ p, M.obj p ≃ₗ[𝕜] N.obj p,
    ∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : M.obj p), e q (M.map h x) = N.map h (e p x)

variable {M : Diagram.{u,v} 𝕜} {N : Diagram.{u,w} 𝕜} {O : Diagram.{u,z} 𝕜}

/-- The identity maps give a natural isomorphism from a diagram to itself. -/
theorem Iso.refl (M : Diagram.{u,v} 𝕜) : Iso M M :=
  ⟨fun p => LinearEquiv.refl 𝕜 (M.obj p), fun _ _ _ _ => rfl⟩

/-- Taking inverses in each fiber reverses a natural isomorphism. -/
theorem Iso.symm (h : Iso M N) : Iso N M := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun p => (e p).symm, ?_⟩
  intro p q hpq x
  apply (e q).injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]

/-- Natural isomorphisms compose by composing their maps in each fiber. -/
theorem Iso.trans (h : Iso M N) (k : Iso N O) : Iso M O := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨fun p => (e p).trans (f p), ?_⟩
  intro p q hpq x
  simp only [LinearEquiv.trans_apply, he, hf]

/-- Direct sum of any family of diagrams. -/
def sum (A : I → Diagram.{u,v} 𝕜) : Diagram.{u,v} 𝕜 where
  obj p := ⨁ i, (A i).obj p
  map h := DirectSum.lmap (fun i => (A i).map h)
  map_id p := by simp only [map_id, DirectSum.lmap_id]
  map_comp h k := by rw [← DirectSum.lmap_comp]; simp only [map_comp]

/-- Natural isomorphisms of corresponding summands induce one on the direct sums. -/
theorem sum_iso {A : I → Diagram.{u,v} 𝕜} {B : I → Diagram.{u,w} 𝕜}
    (h : ∀ i, Iso (A i) (B i)) : Iso (sum A) (sum B) := by
  choose e he using h
  refine ⟨fun p => DirectSum.congrLinearEquiv (fun i => e i p), ?_⟩
  intro p q hpq x
  change (⨁ i, (A i).obj p) at x
  exact DFinsupp.ext fun i => he i hpq (x i)

/-- The existing coordinate model with the persistence functor laws exposed. -/
def family (𝕜 : Type u) [Field 𝕜] (U : I → Upset) : Diagram.{u,u} 𝕜 where
  obj p := Fiber 𝕜 U p
  map h := fiberMap 𝕜 U h
  map_id p := fiberMap_id 𝕜 U p
  map_comp h k := fiberMap_comp 𝕜 U h k

/-- For coordinate diagrams, natural isomorphism is equivalent to `GradeIsomorphic`. -/
theorem family_iso_iff (𝕜 : Type u) [Field 𝕜] (U : I → Upset) (V : J → Upset) :
    Iso (family 𝕜 U) (family 𝕜 V) ↔ GradeIsomorphic 𝕜 U V := Iff.rfl

/-- A finite direct sum of upset indicators is naturally isomorphic to its coordinate model. -/
theorem sum_family_iso (𝕜 : Type u) [Field 𝕜] [Fintype I] (U : I → Upset) :
    Iso (sum (fun i => family 𝕜 (indicator (U i)))) (family 𝕜 U) := by
  refine ⟨sumFiberEquiv 𝕜 U, ?_⟩
  intro p q h x
  exact DFunLike.congr_fun (sumFiberEquiv_natural 𝕜 U h) x

end Diagram

open Diagram
variable {U : Upset} {t : ℝ} {ht : 0 ≤ t}

/-- The numerator modulo the denominator with its induced structure maps. -/
def Piece.quotient (D : Piece 𝕜 U ht) : Diagram.{u,u} 𝕜 where
  obj := D.space
  map h := D.map h
  map_id p := D.map_id p
  map_comp h k := D.map_comp h k

/-- The subquotient is naturally isomorphic to the indicator of the numerator support. -/
theorem Piece.quotient_iso (D : Piece 𝕜 U ht) :
    Iso D.quotient (family 𝕜 (indicator D.upset)) :=
  ⟨D.equiv, fun _ _ h x => D.equiv_natural h x⟩

/-- Definition 3.8, including closure under natural isomorphism. -/
def Neighborhood (U : Upset) (ht : 0 ≤ t) (M : Diagram.{u,v} 𝕜) : Prop :=
  ∃ D : Piece 𝕜 U ht, Iso M D.quotient

/-- Bjerkevik's Lemma 6.3 for a nonempty planar upset.
The candidate M can be an arbitrary persistence module. -/
theorem neighborhood_iff (U : Upset) (ht : 0 ≤ t) (M : Diagram.{u,v} 𝕜) :
    Neighborhood U ht M ↔
      ∃ Z : Upset, Refines Z U t ∧ Iso M (family 𝕜 (indicator Z)) := by
  constructor
  · rintro ⟨D, h⟩
    exact ⟨D.upset, D.refines, h.trans D.quotient_iso⟩
  · rintro ⟨Z, hz, h⟩
    have e := (Piece.ofRefines 𝕜 ht hz).quotient_iso
    rw [Piece.upset_ofRefines] at e
    exact ⟨_, h.trans e.symm⟩

end
end TDA.Erosion
