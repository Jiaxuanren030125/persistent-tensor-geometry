import ThinPaths
import ThinComplete

/-!
# Splitting every summand

Each occupied label at a vertex belongs to exactly one component. The
resulting vertexwise bijections commute with every transport, including
zero maps. This handles disconnected inputs and empty diagrams.
-/

namespace TensorTDA.Thin.Diagram

noncomputable section

open scoped Classical

variable {P I J L K : Type*} [PartialOrder P] [Field K]

theorem NaturallyIsomorphic.symm {a : I → Diagram P K} {b : J → Diagram P K}
    (hab : NaturallyIsomorphic a b) : NaturallyIsomorphic b a := by
  obtain ⟨f, hf⟩ := hab
  refine ⟨fun p => (f p).symm, ?_⟩
  intro p q hpq x
  apply (f q).injective
  rw [LinearEquiv.apply_symm_apply, hf p q hpq, LinearEquiv.apply_symm_apply]

theorem NaturallyIsomorphic.trans {a : I → Diagram P K} {b : J → Diagram P K}
    {c : L → Diagram P K} (hab : NaturallyIsomorphic a b) (hbc : NaturallyIsomorphic b c) :
    NaturallyIsomorphic a c := by
  obtain ⟨f, hf⟩ := hab
  obtain ⟨g, hg⟩ := hbc
  refine ⟨fun p => (f p).trans (g p), ?_⟩
  intro p q hpq x
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hf p q hpq, hg p q hpq]

variable (a : I → Diagram P K)

abbrev Pieces := Σ i, (a i).components

variable [Fintype P]

def splitFamily (j : Pieces a) : Diagram P K := (a j.1).part j.2

theorem split_connected (j : Pieces a) : (splitFamily a j).Connected :=
  (a j.1).part_connected j.2

def splitLabels (p : P) : live (splitFamily a) p ≃ live a p where
  toFun j := ⟨j.val.1, j.property.1⟩
  invFun i := ⟨⟨i.val, (a i).label p i.property⟩, i.property, rfl⟩
  left_inv := by
    rintro ⟨⟨i, t⟩, h⟩
    have he : (a i).label p h.1 = t := Subtype.ext h.2
    apply Subtype.ext
    exact congrArg (fun s : (a i).components => (⟨i, s⟩ : Pieces a)) he
  right_inv _ := rfl

def splitEquiv (p : P) : Fibre a p ≃ₗ[K] Fibre (splitFamily a) p :=
  LinearEquiv.piCongrLeft' K (fun _ : live a p => K) (splitLabels a p).symm

theorem split_natural : NaturallyIsomorphic a (splitFamily a) := by
  refine ⟨splitEquiv a, ?_⟩
  intro p q hpq x
  funext j
  rcases j with ⟨⟨i, t⟩, hj⟩
  change (a i).value p q * pad (live a p) x i =
    ((a i).part t).value p q *
      pad (live (splitFamily a) p) (splitEquiv a p x) ⟨i, t⟩
  rw [part_value]
  by_cases hz : (a i).value p q = 0
  · simp [hz]
  · have he : (a i).classOf p = t.val := ((a i).compare_class hpq hz).trans hj.2
    have hp : i ∈ live a p := ((a i).endpoints hpq hz).2
    have hp' : (⟨i, t⟩ : Pieces a) ∈ live (splitFamily a) p := ⟨hp, he⟩
    rw [if_pos he, pad_apply, dif_pos hp, pad_apply, dif_pos hp']
    rfl

/-- Completeness without any connectivity hypothesis on the input arrays. -/
theorem rank_complete_all [Fintype K] [Fintype I] [Fintype J]
    (hq : 2 < Fintype.card K) (b : J → Diagram P K) :
    (∀ Y, testRank a Y = testRank b Y) ↔ NaturallyIsomorphic a b := by
  refine ⟨?_, fun h => testRank_congr a b h⟩
  intro hr
  have hr' (Y) : testRank (splitFamily a) Y = testRank (splitFamily b) Y := by
    rw [← testRank_congr a _ (split_natural a), ← testRank_congr b _ (split_natural b), hr]
  have hs := (rank_complete _ _ hq (split_connected a) (split_connected b)).mp hr'
  exact (split_natural a).trans (hs.trans (split_natural b).symm)

end

#print axioms NaturallyIsomorphic.symm
#print axioms NaturallyIsomorphic.trans
#print axioms split_connected
#print axioms split_natural
#print axioms rank_complete_all

end TensorTDA.Thin.Diagram

