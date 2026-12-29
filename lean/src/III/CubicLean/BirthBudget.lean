import Births

/-!
# Lower bounds by distinct windows

Any finite family of distinct windows is allowed, even in an infinite
ambient poset. The left hand side uses the full quotient multiplicities.
-/

namespace TensorTDA.Cubic

open Module

variable {K E P : Type*} [Field K] [AddCommGroup E] [Module K E] [Lattice P]
    {Z : Type*} [Fintype Z]

namespace Hooks

variable {A : Type*} (u v : A → P)

theorem distinct_counts [Finite A] (z : Z → Window P) (hz : Function.Injective z) :
    ∑ t, (starts u v (z t)).ncard ≤ {i | ∃ p, i ∈ live u v p}.ncard := by
  let pick : (Σ t, ↥(starts u v (z t))) → ↥({i | ∃ p, i ∈ live u v p} : Set A) :=
    fun w => ⟨w.2.val, (nonzero_iff u v _).mpr w.2.property.2⟩
  have hi : Function.Injective pick := by
    rintro ⟨t, i⟩ ⟨s, j⟩ h
    have he : i.val = j.val := congrArg Subtype.val h
    have hts : t = s := hz (i.property.1.symm.trans
      ((congrArg (birth u v) he).trans j.property.1))
    subst s
    rw [show i = j from Subtype.ext he]
  have h := Nat.card_le_card_of_injective pick hi
  rw [Nat.card_sigma] at h
  simpa only [Nat.card_coe_set_eq] using h

end Hooks

namespace Morphism

open Hooks

variable {A : Type*} [Finite A] {u v : A → P} {M : Presentation K E P}
    (π : Morphism (diagram K u v) M)

theorem sum_forced (hπ : π.LiftsKernels) (z : Z → Window P) (hz : Function.Injective z) :
    ∑ t, M.birthMultiplicity (z t) ≤ {i | ∃ p, i ∈ live u v p}.ncard :=
  (Finset.sum_le_sum fun t _ => π.forced_multiplicity hπ (z t)).trans
    (distinct_counts u v z hz)

end Morphism

namespace Presentation

variable (M : Presentation K E P)

/-- No source relations, a nonzero lifted kernel, and every nonzero vector
in it requires *both* endpoints. A one-dimensional hypothesis is unnecessary. -/
structure Exposed (z : Window P) : Prop where
  clear : M.D z.val.1 = ⊥
  nonzero : M.Lift z.val.1 z.val.2 ≠ ⊥
  needsSource : ∀ x ∈ M.Lift z.val.1 z.val.2, x ≠ 0 → ∀ p < z.val.1, x ∉ M.U p
  needsTarget : ∀ x ∈ M.Lift z.val.1 z.val.2, x ≠ 0 → ∀ q < z.val.2, x ∉ M.D q

variable {M} {z : Window P}

theorem Exposed.earlier_zero (hz : M.Exposed z) (w : Window P) (h : w < z) :
    M.Kernel w.property = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x, hx⟩ := M.descend_surjective w.property ⟨y, hy⟩
  have hm : x.val ∈ M.Lift z.val.1 z.val.2 := M.lift_mono h.le.1 h.le.2 x.property
  have h0 : x.val = 0 := by
    by_contra hx0
    have h' : w.val < z.val := h
    rcases Prod.lt_iff.mp h' with hs | ht
    · exact hz.needsSource x.val hm hx0 _ hs.1 x.property.2
    · exact hz.needsTarget x.val hm hx0 _ ht.2 x.property.1
  have hx0 : x = 0 := Subtype.ext h0
  rw [hx0, map_zero] at hx
  rw [Submodule.mem_bot]
  exact (congrArg Subtype.val hx).symm

theorem Exposed.multiplicity [FiniteDimensional K E] (hz : M.Exposed z) :
    M.birthMultiplicity z = finrank K (M.Lift z.val.1 z.val.2) := by
  rw [M.birth_of_minimal z hz.earlier_zero]
  exact (M.noRelationsEquiv z.property hz.clear).finrank_eq.symm

theorem Exposed.positive [FiniteDimensional K E] (hz : M.Exposed z) :
    1 ≤ M.birthMultiplicity z := by
  rw [hz.multiplicity]
  exact Submodule.one_le_finrank_iff.mpr hz.nonzero

end Presentation

namespace HookResolution

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] {u v : ∀ n, A n → P}
    {M : Presentation K E P}

theorem lower (R : HookResolution M u v) (z : Z → Window P) (hz : Function.Injective z)
    (degrees : Finset ℕ) (h0 : 0 ∈ degrees) :
    ∑ t, M.birthMultiplicity (z t) ≤ Hooks.size u v degrees := by
  apply (R.aug.sum_forced R.lifts z hz).trans
  exact Finset.single_le_sum (f := fun n => {i | ∃ p, i ∈ Hooks.live (u n) (v n) p}.ncard)
    (fun _ _ => Nat.zero_le _) h0

theorem exposed_lower [FiniteDimensional K E] (R : HookResolution M u v)
    (z : Z → Window P) (hz : Function.Injective z) (he : ∀ t, M.Exposed (z t)) :
    Fintype.card Z ≤ {i | ∃ p, i ∈ Hooks.live (u 0) (v 0) p}.ncard := by
  calc
    _ = ∑ _t : Z, 1 := by simp
    _ ≤ ∑ t, M.birthMultiplicity (z t) := Finset.sum_le_sum fun t _ => (he t).positive
    _ ≤ _ := R.aug.sum_forced R.lifts z hz

end HookResolution

#print axioms Hooks.distinct_counts
#print axioms Morphism.sum_forced
#print axioms Presentation.Exposed.earlier_zero
#print axioms Presentation.Exposed.multiplicity
#print axioms Presentation.Exposed.positive
#print axioms HookResolution.lower
#print axioms HookResolution.exposed_lower

end TensorTDA.Cubic
