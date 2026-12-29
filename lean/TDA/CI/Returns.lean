import TDA.CI.Square

/-!
# Return paths through the square completion

The lower inclusion in Section 4 of *No uniform weakening for constrained
invertibility*. A reciprocal entry in the rectangular graph gives the first
edge in each direction. Each further layer uses an auxiliary label in a
different copy, so neither direction needs a nonzero diagonal entry of D.
-/

namespace TDA

universe u

variable {𝕜 : Type u} [Field 𝕜] {X V : Type} [Fintype X] [DecidableEq V]

private theorem copy_sign_ne_zero (𝕜 : Type u) [Field 𝕜] (ρ : Fin 3) : sign 𝕜 ρ ≠ 0 := by
  unfold sign
  split <;> simp

/-- Changing the copy guarantees an off-diagonal entry, even if v = w.
Both P and D have nonzero entries here, over every field. -/
private theorem cross_entries (F : Matrix V X 𝕜) (G : Matrix X V 𝕜)
    {ρ σ : Fin 3} {v w : V} (hcopy : ρ ≠ σ) (h : (F * G) v w ≠ 0) :
    (tripleF F * tripleG G) (ρ, v) (σ, w) ≠ 0 ∧
    ((1 : Matrix (Fin 3 × V) (Fin 3 × V) 𝕜) - tripleF F * tripleG G) (ρ, v) (σ, w) ≠ 0 := by
  have hp : (tripleF F * tripleG G) (ρ, v) (σ, w) ≠ 0 := by
    have eq : (tripleF F * tripleG G) (ρ, v) (σ, w) = sign 𝕜 σ * (F * G) v w := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact mul_left_comm (F v x) (sign 𝕜 σ) (G x w)
    rw [eq]
    exact mul_ne_zero (copy_sign_ne_zero 𝕜 σ) h
  refine ⟨hp, ?_⟩
  have hpair : (ρ, v) ≠ (σ, w) := fun e => hcopy (congrArg Prod.fst e)
  change (1 : Matrix (Fin 3 × V) (Fin 3 × V) 𝕜) (ρ, v) (σ, w) -
    (tripleF F * tripleG G) (ρ, v) (σ, w) ≠ 0
  rw [Matrix.one_apply_ne hpair, zero_sub]
  exact neg_ne_zero.mpr hp

/-- Explicit walks of length 2j+1 in both directions, with the same endpoints.
The cross-entry hypothesis is used only when passing to a higher layer. -/
theorem lift_mutual_steps (l : ℕ) (F : Matrix V X 𝕜) (G : Matrix X V 𝕜) (x : X) (v : V)
    (directF : F v x ≠ 0) (directG : G x v ≠ 0)
    (cross : 0 < l → ∃ v', (F * G) v v' ≠ 0 ∧ (F * G) v' v ≠ 0)
    (j : Fin (l + 1)) (ρ : Fin 3) :
    Steps (support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G)))
      (2 * j.val + 1) (.inl (.inl x)) (.inr (.inr (j, ρ, v))) ∧
    Steps (support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G)))
      (2 * j.val + 1) (.inr (.inr (j, ρ, v))) (.inl (.inl x)) := by
  let R := support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G))
  induction j using Fin.induction with
  | zero =>
    constructor
    · apply Steps.single
      simpa [support, sqA, tripleF] using directF
    · apply Steps.single
      simpa [support, sqB, tripleG] using mul_ne_zero (copy_sign_ne_zero 𝕜 ρ) directG
  | succ i ih =>
    obtain ⟨w, hvw, hwv⟩ := cross (Nat.zero_lt_of_lt i.isLt)
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin 3, ρ ≠ σ := by
      by_cases h : ρ = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, h⟩
    obtain ⟨p₁, d₁⟩ := cross_entries F G hσ hvw
    obtain ⟨p₂, d₂⟩ := cross_entries F G hσ.symm hwv
    have riseD : R (.inr (.inr (i.castSucc, ρ, v))) (.inl (.inr (i.castSucc, σ, w))) := by
      simpa [R, support, sqB] using d₂
    have riseP : R (.inl (.inr (i.castSucc, σ, w))) (.inr (.inr (i.succ, ρ, v))) := by
      simpa [R, support, sqA] using p₁
    have fallP : R (.inr (.inr (i.succ, ρ, v))) (.inl (.inr (i.castSucc, σ, w))) := by
      simpa [R, support, sqB] using p₂
    have fallD : R (.inl (.inr (i.castSucc, σ, w))) (.inr (.inr (i.castSucc, ρ, v))) := by
      simpa [R, support, sqA] using d₁
    have length_eq : 2 * i.succ.val + 1 = 2 * i.castSucc.val + 1 + 1 + 1 := by
      change 2 * (i.val + 1) + 1 = 2 * i.val + 1 + 1 + 1
      omega
    rw [length_eq]
    exact ⟨(ih.1.snoc riseD).snoc riseP, .cons fallP (.cons fallD ih.2)⟩

/-- Every copy of this right label in every ordinary layer is a mutual neighbor. -/
theorem lift_mutual (l : ℕ) (F : Matrix V X 𝕜) (G : Matrix X V 𝕜) (x : X) (v : V)
    (directF : F v x ≠ 0) (directG : G x v ≠ 0)
    (cross : 0 < l → ∃ v', (F * G) v v' ≠ 0 ∧ (F * G) v' v ≠ 0)
    (j : Fin (l + 1)) (ρ : Fin 3) :
    Mutual (support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G)))
      (2 * l + 1) (.inl x) (.inr (j, ρ, v)) := by
  obtain ⟨p, q⟩ := lift_mutual_steps l F G x v directF directG cross j ρ
  have h : 2 * j.val + 1 ≤ 2 * l + 1 := by omega
  exact ⟨p.bound h, q.bound h⟩

end TDA
