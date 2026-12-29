import SignedEvents
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Marking projected deaths from a change of presentation

At one event the map on free generators is injective. Every new
relation is a sum of an old relation and a combination of the newly
entering relations. The dimension of the kernel on the presented
spaces cannot exceed the number of entering relations.

This is a local linear algebra statement. Identification of the kernel
dimension with the number of barcode deaths and the Euler identity
are hypotheses when the result is applied to projected lists.
-/

namespace TensorTDA.Signed

noncomputable section

open scoped Classical

section Linear

variable {K X Y V W R T : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup R] [Module K R] [AddCommGroup T] [Module K T] [Module.Finite K T]

/-- The old generator space is `X`, the enlarged one is `Y`. The maps
`a` and `b` supply respectively the old and new relations. -/
theorem kernel_bound (p : X →ₗ[K] V) (q : Y →ₗ[K] W) (i : X →ₗ[K] Y) (f : V →ₗ[K] W)
    (a : R →ₗ[K] X) (b : T →ₗ[K] Y)
    (hp : Function.Surjective p) (hi : Function.Injective i)
    (hold : ∀ r, p (a r) = 0) (hsq : ∀ x, q (i x) = f (p x))
    (hrel : ∀ y, q y = 0 → ∃ r t, y = i (a r) + b t) :
    Module.finrank K (LinearMap.ker f) ≤ Module.finrank K T := by
  let g := p.comp (i.leftInverse.comp b)
  have he : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hsub : LinearMap.ker f ≤ LinearMap.range g := by
    intro v hv
    obtain ⟨x, rfl⟩ := hp v
    obtain ⟨r, t, h⟩ := hrel (i x) ((hsq x).trans (LinearMap.mem_ker.mp hv))
    have hx := congrArg (fun y => p (i.leftInverse y)) h
    simp only [LinearMap.leftInverse_apply_of_inj he, map_add, hold, zero_add] at hx
    exact ⟨t, hx.symm⟩
  exact (Submodule.finrank_mono hsub).trans g.finrank_range_le

end Linear

/-- Concrete local presentation data, in coordinates over any field.
`d` is the claimed number of deaths and `o` the number of odd entries
at the event. The number of newly entering relations may be smaller. -/
structure DeathStep (K : Type*) [Field K] (d o : ℕ) where
  oldG : ℕ
  newG : ℕ
  oldR : ℕ
  addR : ℕ
  oldDim : ℕ
  newDim : ℕ
  p : (Fin oldG → K) →ₗ[K] (Fin oldDim → K)
  q : (Fin newG → K) →ₗ[K] (Fin newDim → K)
  i : (Fin oldG → K) →ₗ[K] (Fin newG → K)
  f : (Fin oldDim → K) →ₗ[K] (Fin newDim → K)
  a : (Fin oldR → K) →ₗ[K] (Fin oldG → K)
  b : (Fin addR → K) →ₗ[K] (Fin newG → K)
  cover : Function.Surjective p
  inclusion : Function.Injective i
  old_zero : ∀ r, p (a r) = 0
  square : ∀ x, q (i x) = f (p x)
  relations : ∀ y, q y = 0 → ∃ r t, y = i (a r) + b t
  deaths : d = Module.finrank K (LinearMap.ker f)
  relation_count : addR ≤ o

theorem DeathStep.bound {K : Type*} [Field K] {d o : ℕ} (S : DeathStep K d o) :
    d ≤ o := by
  have hk := kernel_bound S.p S.q S.i S.f S.a S.b S.cover S.inclusion
    S.old_zero S.square S.relations
  rw [Module.finrank_pi, Fintype.card_fin] at hk
  exact S.deaths.trans_le (hk.trans S.relation_count)

variable {I J U V : Type*} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  {even : I → ℝ} {odd : J → ℝ} {birth : U → ℝ} {death : V → ℝ}

/-- Independent injections on the time fibres mark all deaths,
including several at precisely the same time. -/
theorem Projection.of_mult
    (he : ∀ t, lowerCount even t + lowerCount death t = lowerCount odd t + lowerCount birth t)
    (hm : ∀ t, mult death t ≤ mult odd t) : Projection even odd birth death := by
  let e (t : ℝ) : {i // death i = t} ↪ {j // odd j = t} :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hm t) |>.some
  let f (i : V) : J := (e (death i) ⟨i, rfl⟩).val
  have hf (i : V) : death i = odd (f i) := (e (death i) ⟨i, rfl⟩).property.symm
  refine ⟨he, f, ?_, hf⟩
  intro i j hij
  have h : death i = death j := (hf i).trans ((congrArg odd hij).trans (hf j).symm)
  have hval (k : V) (t : ℝ) (ht : death k = t) : f k = (e t ⟨k, ht⟩).val := by
    subst t
    rfl
  rw [hval i (death j) h, hval j (death j) rfl] at hij
  exact congrArg Subtype.val ((e (death j)).injective (Subtype.ext hij))

/-- Local changes of presentation are only needed at actual death times. -/
theorem Projection.of_steps (K : Type*) [Field K]
    (he : ∀ t, lowerCount even t + lowerCount death t = lowerCount odd t + lowerCount birth t)
    (hs : ∀ t, 0 < mult death t → Nonempty (DeathStep K (mult death t) (mult odd t))) :
    Projection even odd birth death := by
  refine Projection.of_mult he fun t => ?_
  by_cases h : 0 < mult death t
  · exact (hs t h).some.bound
  · omega

end

#print axioms kernel_bound
#print axioms DeathStep.bound
#print axioms Projection.of_mult
#print axioms Projection.of_steps

end TensorTDA.Signed

