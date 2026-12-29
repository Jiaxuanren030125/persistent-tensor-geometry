import CellFrame
import CellTop

/-!
# Turning a splitting into labelled principal coordinates

A block of size dim U born at (p,y) contributes U after that pair.
Products of these blocks are realized by addition. At the terminal
fibre the known dimension forces injectivity of this one ambient map.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic Module

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {P Q : Type} [PartialOrder P] [PartialOrder Q]

namespace Free

theorem image {X : P → Q → Submodule K E} {Y : P → Q → Submodule K F}
    {b : ℕ} (h : Free X b) (f : E →ₗ[K] F)
    (hmap : ∀ p y, Submodule.map f (X p y) = Y p y)
    (p : P) (y : Q) (hb : b ≤ finrank K (Y p y)) : Free Y b := by
  obtain ⟨R,hR⟩ := h
  let e := f.comp R.emit
  have hs {p' y' z} (hz : z ∈ Y p' y') : ∃ t, Live R.u R.v p' y' t ∧ e t = z := by
    rw [← hmap] at hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨t,ht,rfl⟩ := R.onto hx
    exact ⟨t,ht,rfl⟩
  have hle : Y p y ≤ LinearMap.range e := by
    intro z hz
    obtain ⟨t,_,ht⟩ := hs hz
    exact ⟨t,ht⟩
  have hdim := e.finrank_range_add_finrank_ker
  rw [finrank_pi] at hdim
  have hr := Submodule.finrank_mono hle
  have hi : Function.Injective e :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  refine ⟨{ Label := R.Label
            u := R.u
            v := R.v
            emit := e
            injective := hi
            into := ?_
            onto := hs }, hR⟩
  intro p' y' t ht
  rw [← hmap]
  exact Submodule.mem_map_of_mem (R.into ht)

theorem block [FiniteDimensional K E] (U : Submodule K E) (a : P) (b : Q) :
    Free (fun p y => slot (a ≤ p ∧ b ≤ y) U) (finrank K U) := by
  let e := (finBasis K U).equivFun.symm
  refine ⟨{ Label := Fin (finrank K U)
            u := fun _ => a
            v := fun _ => b
            emit := U.subtype.comp e.toLinearMap
            injective := Subtype.val_injective.comp e.injective
            into := ?_
            onto := ?_ }, Fintype.card_fin _ |>.le⟩
  · intro p y t ht
    refine ⟨(e t).property, fun hn => ?_⟩
    have h0 : t = 0 := funext fun i => ht i hn
    rw [h0, map_zero]
  · intro p y z hz
    let w : U := ⟨z,hz.1⟩
    refine ⟨e.symm w, ?_, ?_⟩
    · intro i hn
      have h0 : w = 0 := Subtype.ext (hz.2 hn)
      rw [h0, map_zero]
      rfl
    · change (e (e.symm w)).val = z
      rw [e.apply_symm_apply]

section Split

variable [Fintype P] {W : P → Submodule K E} (S : Splitting W) (b : Q)

def addBlocks : (P → E) →ₗ[K] E where
  toFun f := ∑ i, f i
  map_add' := fun _ _ => Finset.sum_add_distrib
  map_smul' := by intro c f; simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]

theorem fold_pieces (p : P) (y : Q) :
    Submodule.map (addBlocks (K := K) (E := E))
      (Submodule.pi Set.univ (fun i => slot (i ≤ p ∧ b ≤ y) (S.piece i))) =
      slot (b ≤ y) (W p) := by
  classical
  apply le_antisymm
  · rintro z ⟨x,hx,rfl⟩
    have hx' (i : P) := Submodule.mem_pi.mp hx i (Set.mem_univ i)
    constructor
    · change (∑ i, x i) ∈ W p
      apply (W p).sum_mem
      intro i _
      by_cases hi : i ≤ p
      · exact S.mono hi (S.le i (hx' i).1)
      · rw [(hx' i).2 (fun h => hi h.1)]
        exact (W p).zero_mem
    · intro hn
      have hz : x = 0 := funext fun i => (hx' i).2 (fun h => hn h.2)
      rw [hz, map_zero]
  · intro z hz
    by_cases h : b ≤ y
    · have hle : W p ≤ Submodule.map (addBlocks (K := K) (E := E))
          (Submodule.pi Set.univ (fun i => slot (i ≤ p ∧ b ≤ y) (S.piece i))) := by
        rw [← S.span p]
        refine iSup₂_le fun i hi => ?_
        intro w hw
        refine ⟨Pi.single i w, Submodule.mem_pi.mpr ?_, ?_⟩
        · intro j _
          by_cases hj : j = i
          · subst j
            rw [Pi.single_eq_same]
            exact ⟨hw, fun hn => False.elim (hn ⟨hi,h⟩)⟩
          · rw [Pi.single_eq_of_ne hj]
            exact Submodule.zero_mem _
        · simp [addBlocks, Pi.single_apply]
      exact hle hz.1
    · rw [hz.2 h]
      exact Submodule.zero_mem _

theorem split [OrderTop P] [FiniteDimensional K E] (S : Splitting W) :
    Free (fun p y => slot (b ≤ y) (W p)) (finrank K (W ⊤)) := by
  have h := Free.pi (fun i : P => Free.block (S.piece i) i b)
  rw [S.total_count] at h
  apply Free.image h addBlocks (fold_pieces S b) ⊤ b
  apply Submodule.finrank_mono
  exact fun _ hz => ⟨hz, fun hn => False.elim (hn le_rfl)⟩

end Split

end Free

#print axioms Free.image
#print axioms Free.block
#print axioms Free.fold_pieces
#print axioms Free.split

end TensorTDA.Cell
