import SelectorSeparation
import ThinPosets

/-!
# Width-one recovery over infinite fields

The coordinate models and shared-probe linear maps are from ThinLean.
The vertex spaces may have arbitrary finite dimensions in the two sums.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical
open Module

variable {K E R C P I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]

namespace Pattern

variable [Fintype E] [Fintype C] (G : Pattern R C E)

/-- Matching arbitrary repeated labels by the sizes of the scaling classes. -/
theorem block_recovery_infinite (a : I → E → K) (b : J → E → K)
    (ha : ∀ i, (G.subpattern (active (a i))).Connected)
    (hb : ∀ j, (G.subpattern (active (b j))).Connected)
    (hr : ∀ Y, G.blockRank a Y = G.blockRank b Y) :
    ∃ σ : I ≃ J, ∀ i, G.Scales (a i) (b (σ i)) := by
  let d : I ⊕ J → E → K := Sum.elim a b
  let S : Setoid (I ⊕ J) :=
    { r := fun i j => G.Scales (d i) (d j)
      iseqv := ⟨fun _ => G.scales_refl _, fun h => G.scales_symm h,
        fun h h' => G.scales_trans h h'⟩ }
  let Q := Quotient S
  letI : Fintype Q := Fintype.ofFinite Q
  letI : DecidableEq Q := fun x y => Classical.propDecidable (x = y)
  let rep (q : Q) := d q.out
  let f (i : I) : Q := Quotient.mk S (.inl i)
  let g (j : J) : Q := Quotient.mk S (.inr j)
  have hrep (t : I ⊕ J) : G.Scales (d t) (rep (Quotient.mk S t)) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk S t)).symm
  have hc (t : Q) : (G.subpattern (active (rep t))).Connected := by
    change (G.subpattern (active (d t.out))).Connected
    cases t.out with
    | inl i => exact ha i
    | inr j => exact hb j
  have hd (s t : Q) (h : G.Scales (rep s) (rep t)) : s = t := by
    have he : Quotient.mk S s.out = Quotient.mk S t.out := Quotient.sound h
    exact (Quotient.out_eq s).symm.trans (he.trans (Quotient.out_eq t))
  have hcard := G.multiplicities_infinite rep hc hd
    (fun q => Fintype.card {i // f i = q}) (fun q => Fintype.card {j // g j = q})
    (fun Y => (G.group_rank a rep f (fun i => hrep (.inl i)) Y).symm.trans
      ((hr Y).trans (G.group_rank b rep g (fun j => hrep (.inr j)) Y)))
  let e (q : Q) : {i // f i = q} ≃ {j // g j = q} :=
    Fintype.equivOfCardEq (congrFun hcard q)
  refine ⟨Equiv.ofFiberEquiv e, fun i => ?_⟩
  have he : g (Equiv.ofFiberEquiv e i) = f i := Equiv.ofFiberEquiv_map e i
  exact Quotient.exact he.symm

theorem block_iff_infinite (a : I → E → K) (b : J → E → K)
    (ha : ∀ i, (G.subpattern (active (a i))).Connected)
    (hb : ∀ j, (G.subpattern (active (b j))).Connected) :
    (∀ Y, G.blockRank a Y = G.blockRank b Y) ↔
      ∃ σ : I ≃ J, ∀ i, G.Scales (a i) (b (σ i)) := by
  refine ⟨G.block_recovery_infinite a b ha hb, ?_⟩
  rintro ⟨σ, hs⟩ Y
  rw [G.block_rank, G.block_rank]
  exact Fintype.sum_equiv σ _ _ fun i => G.rank_congr (hs i) Y

end Pattern

variable [Fintype P]

namespace QuiverData

variable [Fintype E] {G : Pattern P P E}

theorem recovery_infinite (a : I → QuiverData G K) (b : J → QuiverData G K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, observation a Y = observation b Y) ↔
      ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  simp only [← scales_iff_iso]
  exact G.doubled.block_iff_infinite (fun i => (a i).entries) (fun j => (b j).entries) ha hb

theorem vertex_recovery_infinite (a : I → QuiverData G K) (b : J → QuiverData G K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, finrank K (LinearMap.range (vertexTest a Y)) =
      finrank K (LinearMap.range (vertexTest b Y))) ↔
    ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  rw [← recovery_infinite a b ha hb]
  simp only [← vertex_rank, Nat.cast_inj]

end QuiverData

namespace Diagram

variable [PartialOrder P]

/-- The test coefficients on identities and covers always lie in K.
No bound on the size of a search for a distinguishing probe is asserted. -/
theorem recovery_infinite (a : I → Diagram P K) (b : J → Diagram P K)
    (ha : ∀ i, (a i).Connected) (hb : ∀ j, (b j).Connected) :
    (∀ Y, testRank a Y = testRank b Y) ↔
      ∃ σ : I ≃ J, ∀ i, (a i).Isomorphic (b (σ i)) := by
  simp only [← cover_iso_iff]
  exact QuiverData.vertex_recovery_infinite (fun i => (a i).arrows)
    (fun j => (b j).arrows) ha hb

end Diagram

end

#print axioms Pattern.block_recovery_infinite
#print axioms Pattern.block_iff_infinite
#print axioms QuiverData.recovery_infinite
#print axioms QuiverData.vertex_recovery_infinite
#print axioms Diagram.recovery_infinite

end TensorTDA.Thin
