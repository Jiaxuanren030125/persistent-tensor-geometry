import ThinVertices
import Mathlib.Order.Interval.Finset.Basic

/-!
# Finite poset diagrams in thin coordinates

A chosen basis in each one-dimensional fibre records a scalar for every
comparable pair. The diagonal records the occupied vertices. The composition
equation alone then forces the vanishing at missing endpoints. Isomorphisms
on cover arrows extend to every comparable pair by a saturated chain.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical
open Module

abbrev CoverEdge (P : Type*) [PartialOrder P] := {e : P × P // e.1 ⋖ e.2}

def coverPattern (P : Type*) [PartialOrder P] : Pattern P P (CoverEdge P) where
  row e := e.val.2
  col e := e.val.1

/-- The value at (p,q) is used only for p ≤ q. An absent fibre has
dimension zero and an occupied fibre has dimension one. -/
structure Diagram (P K : Type*) [PartialOrder P] [Field K] where
  occupied : Set P
  value : P → P → K
  identity : ∀ p, value p p = if p ∈ occupied then 1 else 0
  compose : ∀ {p q r}, p ≤ q → q ≤ r → value p r = value q r * value p q

namespace Diagram

variable {P K I J : Type*} [PartialOrder P] [Field K] (A B : Diagram P K)

theorem endpoints {p q : P} (hpq : p ≤ q) (hne : A.value p q ≠ 0) :
    q ∈ A.occupied ∧ p ∈ A.occupied := by
  constructor
  · by_contra h
    apply hne
    exact (A.compose hpq le_rfl).trans (by rw [A.identity, if_neg h, zero_mul])
  · by_contra h
    apply hne
    exact (A.compose le_rfl hpq).trans (by rw [A.identity, if_neg h, mul_zero])

def arrows : QuiverData (coverPattern P) K where
  occupied := A.occupied
  arrow e := A.value e.val.1 e.val.2
  supported e he := A.endpoints e.property.le he

def Connected : Prop := A.arrows.Connected

/-- Invertible vertex scalars commuting with every comparable structure map. -/
def Isomorphic : Prop :=
  A.occupied = B.occupied ∧ ∃ u : P → K, (∀ p, u p ≠ 0) ∧
    ∀ p q, p ≤ q → u q * A.value p q = B.value p q * u p

variable [Fintype P]

theorem cover_iso_iff : A.arrows.Isomorphic B.arrows ↔ A.Isomorphic B := by
  constructor
  · rintro ⟨hocc, u, hu, he⟩
    change A.occupied = B.occupied at hocc
    refine ⟨hocc, u, hu, ?_⟩
    intro p q hpq
    letI : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
    have hpath := le_iff_reflTransGen_covBy.mp hpq
    clear hpq
    induction hpath with
    | refl => rw [A.identity, B.identity, hocc, mul_comm]
    | @tail q r hpath hqr ih =>
      have hpq := le_iff_reflTransGen_covBy.mpr hpath
      have hc : u r * A.value q r = B.value q r * u q := he ⟨(q, r), hqr⟩
      rw [A.compose hpq hqr.le, B.compose hpq hqr.le, ← mul_assoc, hc, mul_assoc, ih,
        mul_assoc]
  · rintro ⟨hocc, u, hu, he⟩
    exact ⟨hocc, u, hu, fun e => he _ _ e.property.le⟩

/-- The actual rank on the sum of all vertex spaces. Probes use only
one coefficient per identity or cover, shared by every summand. -/
def testRank (a : I → Diagram P K) (Y : P ⊕ CoverEdge P → K) : ℕ :=
  finrank K (LinearMap.range (QuiverData.vertexTest (fun i => (a i).arrows) Y))

/-- Width-one identity and cover probes recover finite families of
connected thin diagrams over every finite field of size greater than two. -/
theorem recovery [Fintype K] [Fintype I] [Fintype J] (hq : 2 < Fintype.card K)
    (a : I → Diagram P K) (b : J → Diagram P K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank a Y = testRank b Y) ↔
      ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  simp only [← cover_iso_iff]
  exact QuiverData.vertex_recovery (fun i => (a i).arrows) hq (fun j => (b j).arrows) ha hb

end Diagram

end

#print axioms Diagram.endpoints
#print axioms Diagram.cover_iso_iff
#print axioms Diagram.recovery

end TensorTDA.Thin

