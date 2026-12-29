import ThinBlocks

/-!
# Matching the summands of two actual block tests

We group the two input lists together by their scaling classes. Equality
of every block rank forces equality of all fibre sizes. Choosing bijections
of these finite fibres then matches the original labels, including repetitions.
-/

namespace TensorTDA.Thin.Pattern

noncomputable section

open scoped Classical

variable {R C E I J T K : Type*} [Field K] (G : Pattern R C E)
  [Fintype E] [Fintype C] [Fintype I] [Fintype J]

theorem group_rank [Fintype T] (a : I → E → K) (d : T → E → K) (f : I → T)
    (hf : ∀ i, G.Scales (a i) (d (f i))) (Y : E → K) :
    G.blockRank a Y =
      ∑ t, (Fintype.card {i // f i = t} : ℤ) * G.rank (d t) Y := by
  rw [G.block_rank]
  calc
    _ = ∑ i, G.rank (d (f i)) Y :=
      Finset.sum_congr rfl fun i _ => G.rank_congr (hf i) Y
    _ = _ := by
      rw [← Fintype.sum_fiberwise' f (fun t => G.rank (d t) Y)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [Fintype K]

theorem match_with_reps [Fintype T] (hq : 2 < Fintype.card K)
    (a : I → E → K) (b : J → E → K) (d : T → E → K) (f : I → T) (g : J → T)
    (hf : ∀ i, G.Scales (a i) (d (f i))) (hg : ∀ j, G.Scales (b j) (d (g j)))
    (hc : ∀ t, (G.subpattern (active (d t))).Connected)
    (hd : ∀ s t, G.Scales (d s) (d t) → s = t)
    (hr : ∀ Y, G.blockRank a Y = G.blockRank b Y) :
    ∃ σ : I ≃ J, ∀ i, G.Scales (a i) (b (σ i)) := by
  have hcard := G.multiplicities hq d hc hd
    (fun t => Fintype.card {i // f i = t}) (fun t => Fintype.card {j // g j = t})
    (fun Y => by rw [← G.group_rank a d f hf, ← G.group_rank b d g hg, hr])
  let e (t : T) : {i // f i = t} ≃ {j // g j = t} :=
    Fintype.equivOfCardEq (congrFun hcard t)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  intro i
  have hb := hg (Equiv.ofFiberEquiv e i)
  rw [Equiv.ofFiberEquiv_map e] at hb
  exact G.scales_trans (hf i) (G.scales_symm hb)

/-- Over any finite field with more than two elements, arbitrary repeated
connected active arrays are identified up to bijection and individual
row and column scalings by equality of the actual shared-probe ranks. -/
theorem block_recovery (hq : 2 < Fintype.card K) (a : I → E → K) (b : J → E → K)
    (ha : ∀ i, (G.subpattern (active (a i))).Connected)
    (hb : ∀ j, (G.subpattern (active (b j))).Connected)
    (hr : ∀ Y, G.blockRank a Y = G.blockRank b Y) :
    ∃ σ : I ≃ J, ∀ i, G.Scales (a i) (b (σ i)) := by
  let D : I ⊕ J → E → K := Sum.elim a b
  let S : Setoid (I ⊕ J) :=
    { r := fun i j => G.Scales (D i) (D j)
      iseqv := ⟨fun _ => G.scales_refl _, fun h => G.scales_symm h,
        fun h h' => G.scales_trans h h'⟩ }
  let Q := Quotient S
  letI : Fintype Q := Fintype.ofFinite Q
  let d : Q → E → K := fun t => D t.out
  have hf (i : I ⊕ J) : G.Scales (D i) (d (Quotient.mk S i)) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk S i)).symm
  have hc (t : Q) : (G.subpattern (active (d t))).Connected := by
    change (G.subpattern (active (D t.out))).Connected
    cases t.out with
    | inl i => exact ha i
    | inr j => exact hb j
  have hd (s t : Q) (h : G.Scales (d s) (d t)) : s = t := by
    have he : Quotient.mk S s.out = Quotient.mk S t.out := Quotient.sound h
    exact (Quotient.out_eq s).symm.trans (he.trans (Quotient.out_eq t))
  exact G.match_with_reps hq a b d (fun i => Quotient.mk S (.inl i))
    (fun j => Quotient.mk S (.inr j)) (fun i => hf (.inl i)) (fun j => hf (.inr j))
    hc hd hr

theorem block_iff (hq : 2 < Fintype.card K) (a : I → E → K) (b : J → E → K)
    (ha : ∀ i, (G.subpattern (active (a i))).Connected)
    (hb : ∀ j, (G.subpattern (active (b j))).Connected) :
    (∀ Y, G.blockRank a Y = G.blockRank b Y) ↔
      ∃ σ : I ≃ J, ∀ i, G.Scales (a i) (b (σ i)) := by
  refine ⟨G.block_recovery hq a b ha hb, ?_⟩
  rintro ⟨σ, hs⟩ Y
  rw [G.block_rank, G.block_rank]
  exact Fintype.sum_equiv σ _ _ fun i => G.rank_congr (hs i) Y

end

#print axioms group_rank
#print axioms match_with_reps
#print axioms block_recovery
#print axioms block_iff

end TensorTDA.Thin.Pattern

