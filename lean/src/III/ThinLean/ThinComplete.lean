import ThinNatural

/-!
# Rank completeness for sums of connected thin diagrams

The probe at each target is the scalar sum of the incoming structure
maps on the direct sums, with a single copy of every source and target.
This expression makes invariance under unrestricted natural isomorphisms
transparent, including isomorphisms mixing different summands.
-/

namespace TensorTDA.Thin.Diagram

noncomputable section

open scoped Classical
open Module

variable {P K I J : Type*} [PartialOrder P] [Field K]

abbrev target := (coverPattern P).doubled.row
abbrev source := (coverPattern P).doubled.col

theorem source_le (e : P ⊕ CoverEdge P) : source e ≤ target e := by
  cases e with
  | inl p => exact le_rfl
  | inr e => exact e.property.le

theorem entries_value (A : Diagram P K) (e : P ⊕ CoverEdge P) :
    A.arrows.entries e = A.value (source e) (target e) := by
  cases e with
  | inl p => exact (A.identity p).symm
  | inr e => rfl

variable [Fintype P] (a : I → Diagram P K) (b : J → Diagram P K)

def probeMap (Y : P ⊕ CoverEdge P → K) :
    (∀ p, Fibre a p) →ₗ[K] (∀ p, Fibre a p) :=
  QuiverData.vertexTest (fun i => (a i).arrows) Y

/-- This identifies the tested block matrix with the weighted structure maps
of the sums on the original vertices, with no repetition. -/
theorem probe_formula (Y : P ⊕ CoverEdge P → K) (x : ∀ p, Fibre a p) (q : P) :
    probeMap a Y x q =
      ∑ e, if target e = q then Y e • transition a (source e) q (x (source e)) else 0 := by
  funext i
  rw [Finset.sum_apply]
  refine (QuiverData.vertex_apply (fun i => (a i).arrows) Y x q i).trans ?_
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : target e = q
  · rw [if_pos h, if_pos h, entries_value, h, Pi.smul_apply, smul_eq_mul,
      mul_comm _ (Y e), mul_assoc]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

theorem testRank_congr (h : NaturallyIsomorphic a b) (Y : P ⊕ CoverEdge P → K) :
    testRank a Y = testRank b Y := by
  obtain ⟨f, hf⟩ := h
  let F := LinearEquiv.piCongrRight f
  have he : F.toLinearMap.comp (probeMap a Y) = (probeMap b Y).comp F.toLinearMap := by
    apply LinearMap.ext
    intro x
    funext q
    change f q (probeMap a Y x q) = probeMap b Y (F x) q
    rw [probe_formula, probe_formula, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    split
    · rename_i hq
      rw [map_smul, hf _ _ ((source_le e).trans_eq hq)]
      rfl
    · exact map_zero _
  have hd := congrArg (fun L => finrank K (LinearMap.range L)) he
  rw [LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective _ F.injective _).finrank_eq,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr F.surjective)] at hd
  exact hd

/-- Completeness for arbitrary finite families of connected thin summands
over finite fields of cardinality greater than two. -/
theorem rank_complete [Fintype K] [Fintype I] [Fintype J]
    (hq : 2 < Fintype.card K) (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank a Y = testRank b Y) ↔ NaturallyIsomorphic a b := by
  refine ⟨?_, fun h => testRank_congr a b h⟩
  intro hr
  obtain ⟨σ, hσ⟩ := (recovery hq a b ha hb).mp hr
  exact matching_natural a b σ hσ

end

#print axioms source_le
#print axioms entries_value
#print axioms probe_formula
#print axioms testRank_congr
#print axioms rank_complete

end TensorTDA.Thin.Diagram

