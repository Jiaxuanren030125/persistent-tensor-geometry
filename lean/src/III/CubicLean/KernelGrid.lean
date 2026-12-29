import KernelLift

/-!
# Free covers of clamped kernel slices

These covers are constructed as actual commuting linear maps. The term to
their left in the exact sequence consists of the old source relations.
-/

namespace TensorTDA.Cubic.Presentation

open Module

section Cover

variable {K E P T : Type*} [Field K] [AddCommGroup E] [Module K E]
    [PartialOrder P] [DecidableEq P] [PartialOrder T]
    (F : Presentation K E T) {a b : P → T} (h : ∀ p, a p ≤ b p)
    (S : Splitting (fun p => F.Lift (a p) (b p)))

/-- The free term surjects onto the kernel. -/
noncomputable def cover (p : P) : S.Free p →ₗ[K] F.Kernel (h p) :=
  (F.descend (h p)).comp (S.realize p).toLinearMap

/-- Earlier relations are transported into coordinates of the free term. -/
noncomputable def old (p : P) : F.D (a p) →ₗ[K] S.Free p :=
  (S.realize p).symm.toLinearMap.comp (Submodule.inclusion (F.rel_le_lift (h p)))

theorem cover_short_exact (p : P) :
    Function.Injective (F.old h S p) ∧
    Function.Exact (F.old h S p) (F.cover h S p) ∧
    Function.Surjective (F.cover h S p) := by
  obtain ⟨hin, he, hsur⟩ := F.lift_short_exact (h p)
  refine ⟨(S.realize p).symm.injective.comp hin, ?_, hsur.comp (S.realize p).surjective⟩
  intro x
  change F.descend (h p) (S.realize p x) = 0 ↔ ∃ y, F.old h S p y = x
  rw [he]
  exact exists_congr fun y => ((S.realize p).symm_apply_eq).symm

theorem cover_natural (ha : Monotone a) (hb : Monotone b) {p q : P} (hpq : p ≤ q) :
    (F.kernelMap (h p) (h q) (ha hpq) (hb hpq)).comp (F.cover h S p) =
      (F.cover h S q).comp (S.extend hpq) := by
  unfold cover
  rw [LinearMap.comp_assoc, S.natural hpq, ← LinearMap.comp_assoc, F.descend_natural]
  exact LinearMap.comp_assoc _ _ _

theorem old_natural (ha : Monotone a) (hb : Monotone b) {p q : P} (hpq : p ≤ q) :
    (S.extend hpq).comp (F.old h S p) =
      (F.old h S q).comp (Submodule.inclusion (F.rel (ha hpq))) := by
  apply LinearMap.ext
  intro x
  apply (S.realize q).injective
  have ht := LinearMap.congr_fun (S.natural hpq) (F.old h S p x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at ht
  rw [LinearMap.comp_apply, ht]
  simp only [old, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (F.inclusion_natural (h p) (h q) (ha hpq) (hb hpq)) x

end Cover

section Coordinates

variable {K G I J T : Type*} [Field K] [Finite G]
    [LinearOrder I] [LinearOrder J] [SemilatticeInf T]
    (F : Presentation K (G → K) T) (s : G → T)

theorem lift_clamped (hU : F.U = active K s) (a b : T) :
    F.Lift (a ⊓ b) b = cut s (F.D b) a := by
  unfold Lift
  rw [hU]
  exact cut_clamp s (V := F.D b) (b := b) (by rw [← hU]; exact F.sub b) a

/-- Fix a target and a two-dimensional slice of the sources. -/
theorem clamped_split [Finite I] [Finite J] (hU : F.U = active K s) (b : T)
    (f : I × J → T) (hf : ∀ p q, f (p ⊓ q) = f p ⊓ f q) :
    Nonempty (Splitting (fun p => F.Lift (f p ⊓ b) b)) := by
  simp only [F.lift_clamped s hU]
  exact split_slice s (F.D b) f hf

/-- In two parameters the free cover has exactly `dim D(b)` generators,
including multiplicity, even if there are redundant relations. -/
theorem planar_count [Fintype I] [Fintype J] [OrderTop I] [OrderTop J]
    (M : Presentation K (G → K) (I × J)) (u : G → I × J)
    (hU : M.U = active K u) (b : I × J)
    (S : Splitting (fun p => M.Lift (p ⊓ b) b)) :
    ∑ p, finrank K (S.piece p) = finrank K (M.D b) := by
  rw [S.total_count, M.lift_clamped u hU, cut, active_top, inf_top_eq]

/-- All slices may use different targets and different embeddings. -/
theorem clamped_budget {H R : Type*} [Fintype H] [Fintype R]
    [Fintype I] [Fintype J] [OrderTop I] [OrderTop J]
    (M : Presentation K (H → K) T) (u : H → T) (hU : M.U = active K u)
    (b : R → T) (f : R → I × J → T)
    (hf : ∀ r p q, f r (p ⊓ q) = f r p ⊓ f r q) :
    ∃ S : ∀ r, Splitting (fun p => M.Lift (f r p ⊓ b r) (b r)),
      (∑ r, ∑ p, finrank K ((S r).piece p)) ≤ (∑ r, finrank K (M.D (b r))) ∧
      (∑ r, finrank K (M.D (b r))) ≤ Fintype.card R * Fintype.card H := by
  let S := fun r => (M.clamped_split u hU (b r) (f r) (hf r)).some
  refine ⟨S, Finset.sum_le_sum fun r _ => ?_, ?_⟩
  · rw [(S r).total_count]
    exact Submodule.finrank_mono (show M.Lift _ (b r) ≤ M.D (b r) from inf_le_left)
  · calc
      _ ≤ ∑ _r : R, Fintype.card H :=
        Finset.sum_le_sum fun r _ => (M.D (b r)).finrank_le.trans_eq (Module.finrank_pi K)
      _ = _ := by simp

end Coordinates

#print axioms cover_short_exact
#print axioms cover_natural
#print axioms old_natural
#print axioms lift_clamped
#print axioms clamped_split
#print axioms planar_count
#print axioms clamped_budget

end TensorTDA.Cubic.Presentation
