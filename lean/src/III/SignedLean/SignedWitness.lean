import SignedExtremal
import SignedEvents

/-!
# The sharp family satisfies the numerical projection hypotheses

Each line has `m` matched births, no matched deaths and one deleted
left interval. Coincident endpoints are allowed as a pair of spare
entries in the numerical model. This statement concerns real arrays.
-/

namespace TensorTDA.Signed.Sharp

noncomputable section

variable {D : Type*}

/-- Reindex the regular labels followed by the single exceptional label. -/
def splitLabels (m : ℕ) : (Fin m ⊕ Fin 1) ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (.inr 0) Sum.inl
  left_inv := by
    rintro (i | j)
    · simp
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  right_inv := by
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ k => simp

theorem empty_count {I : Type*} [Fintype I] [IsEmpty I] (f : I → ℝ) (t : ℝ) :
    lowerCount f t = 0 := by
  simp [lowerCount]

variable [DecidableEq D] [Fintype D] [Nonempty D] {s : ℝ}

/-- Compare `m + 1` even and one odd left occurrence with `m` even
and no odd right occurrences. The projected data are constructed
on every normalized line, including each diagonal. -/
theorem projected_witness (x : D) (m : ℕ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (p v : D → ℝ) (hv : ∀ k, 1 ≤ v k) :
    ∃ E : Events 1 s,
      Projection (entry p v ∘ left x m)
        (entry p v ∘ (fun _ : Fin 1 => right x m s 0)) E.birthL E.deathL ∧
      Projection (entry p v ∘ (fun i : Fin m => right x m s i.succ))
        (entry p v ∘ (Fin.elim0 : Fin 0 → D → ℝ)) E.birthR E.deathR := by
  obtain ⟨e, hnear, heq, hle, hshort⟩ := one_relation_line x m hs hs1 p v hv
  let E : Events 1 s :=
    { births := m
      deaths := 0
      droppedL := 1
      droppedR := 0
      bL := fun i => entry p v (left x m (e i.succ))
      bR := fun i => entry p v (right x m s i.succ)
      dL := Fin.elim0
      dR := Fin.elim0
      loL := fun _ => max (entry p v (left x m 0)) (entry p v (left x m (Fin.last m)))
      hiL := fun _ => entry p v (right x m s 0)
      loR := Fin.elim0
      hiR := Fin.elim0
      near_birth := fun i => hnear i.succ (Fin.succ_ne_zero i)
      near_death := fun j => Fin.elim0 j
      shortL := fun _ => by rw [← heq]; exact ⟨hle, hshort⟩
      shortR := fun j => Fin.elim0 j }
  have hb : E.birthL = (entry p v ∘ left x m) ∘ ((splitLabels m).trans e) := by
    funext i
    rcases i with i | j
    · rfl
    · exact heq.symm
  have hd : E.deathL = (entry p v ∘ (fun _ : Fin 1 => right x m s 0)) ∘
      (Equiv.emptySum (Fin 0) (Fin 1)) := by
    funext i
    rcases i with i | j
    · exact Fin.elim0 i
    · rfl
  have hr : E.birthR = (entry p v ∘ (fun i : Fin m => right x m s i.succ)) ∘
      (Equiv.sumEmpty (Fin m) (Fin 0)) := by
    funext i
    rcases i with i | j
    · rfl
    · exact Fin.elim0 j
  refine ⟨E, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t
    rw [hb, hd, lowerCount_reindex, lowerCount_reindex, Nat.add_comm]
  · let f := Equiv.emptySum (Fin 0) (Fin 1)
    refine ⟨f, f.injective, ?_⟩
    rw [hd]
    exact fun _ => rfl
  · intro t
    rw [hr, lowerCount_reindex]
    have hzero : lowerCount E.deathR t = 0 :=
      empty_count (E.deathR : Fin 0 ⊕ Fin 0 → ℝ) t
    rw [hzero, empty_count (entry p v ∘ (Fin.elim0 : Fin 0 → D → ℝ)), Nat.add_zero, Nat.zero_add]
  · let f := Equiv.emptySum (Fin 0) (Fin 0)
    exact ⟨f, f.injective, fun i => Fin.elim0 (f i)⟩

/-- The abstract numerical hypotheses of the interpolated estimate
have examples realizing the entire coefficient at unit tolerance. -/
theorem sharp_events (x y : D) (hy : y ≠ x) (m : ℕ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ (el : Fin (m + 1) → D → ℝ) (ol : Fin 1 → D → ℝ)
      (er : Fin m → D → ℝ) (orr : Fin 0 → D → ℝ),
      HasEvents el ol er orr 1 s ∧
      (∃ σ : (Fin (m + 1) ⊕ Fin 0) ≃ (Fin m ⊕ Fin 1), ∀ i,
        dist (Sum.elim el orr i) (Sum.elim er ol (σ i)) ≤ 2 * (m : ℝ) + 1 + s) ∧
      (∀ σ : (Fin (m + 1) ⊕ Fin 0) ≃ (Fin m ⊕ Fin 1), ∃ i,
        2 * (m : ℝ) + 1 + s ≤ dist (Sum.elim el orr i) (Sum.elim er ol (σ i))) := by
  let el := left x m
  let ol := fun _ : Fin 1 => right x m s 0
  let er := fun i : Fin m => right x m s i.succ
  let orr : Fin 0 → D → ℝ := Fin.elim0
  have he : HasEvents el ol er orr 1 s :=
    fun p => projected_witness x m hs hs1 p 1 (fun _ => le_rfl)
  refine ⟨el, ol, er, orr, he, ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := he.matching hs hs1
    refine ⟨σ, fun i => ?_⟩
    have hi := hσ i
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_zero, Nat.cast_add,
      Nat.cast_one, mul_one] at hi
    linarith only [hi]
  · intro σ
    refine ⟨.inl 0, ?_⟩
    rcases σ (.inl 0) with j | j
    · exact forced_cost hy hs1 j.succ
    · exact forced_cost (m := m) hy hs1 0

end

#print axioms empty_count
#print axioms projected_witness
#print axioms sharp_events

end TensorTDA.Signed.Sharp

