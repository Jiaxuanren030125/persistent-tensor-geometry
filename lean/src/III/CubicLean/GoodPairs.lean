import BirthBudget

/-!
# A coordinate criterion for good pairs

Relations are columns of an injective linear map. An active dimension sum
larger than the generator count forces a nonzero intersection. Requiring a
nonzero boundary coordinate on every axis, both for generator vectors and for
relation coefficients, ensures that no earlier pair contributes to it.
-/

namespace TensorTDA.Cubic.GoodPairs

open Module

variable {K G H I C : Type*} [Field K] [Lattice C]

/-- A label on every boundary hyperplane has nonzero coefficient. -/
def touches (s : G → I → C) (a : I → C) (x : G → K) : Prop :=
  ∀ i, ∃ k, s k i = a i ∧ x k ≠ 0

theorem touches.need [Finite G] {s : G → I → C} {a p : I → C} {x : G → K}
    (h : touches s a x) (hx : x ∈ active K s p) : a ≤ p := by
  intro i
  obtain ⟨k, hi, hk⟩ := h i
  have hkp : s k ≤ p := by
    by_contra hn
    exact hk (mem_active.mp hx k hn)
  rw [← hi]
  exact hkp i

variable [Fintype G] [Finite H] (s : G → I → C) (t : H → I → C)
    (R : (H → K) →ₗ[K] (G → K))

/-- All generator grades precede all relation grades. No assumption on the
field or its cardinality is used here. -/
def diagram (hsep : ∀ g j, s g ≤ t j) : Presentation K (G → K) (I → C) where
  U := active K s
  D p := (active K t p).map R
  up := active_mono K _
  rel := fun _ _ h => Submodule.map_mono (active_mono K t h)
  sub p := by
    rintro _ ⟨y, hy, rfl⟩
    apply mem_active.mpr
    intro g hg
    have h0 : y = 0 := by
      funext j
      exact mem_active.mp hy j (fun hj => hg ((hsep g j).trans hj))
    rw [h0, map_zero]
    rfl

variable (hsep : ∀ g j, s g ≤ t j)

theorem source_clear (a : I → C) (ha : ∀ j, ¬ t j ≤ a) :
    (diagram s t R hsep).D a = ⊥ := by
  apply bot_unique
  rintro _ ⟨y, hy, rfl⟩
  have h0 : y = 0 := funext (fun j => mem_active.mp hy j (ha j))
  rw [h0, map_zero]
  exact Submodule.zero_mem _

/-- Dimension counting, before imposing any boundary condition. -/
theorem intersection_lower (hR : Function.Injective R) (a b : I → C) :
    {g | s g ≤ a}.ncard + {j | t j ≤ b}.ncard ≤ Fintype.card G +
      finrank K ((diagram s t R hsep).Lift a b) := by
  let U := active K s a
  let D := (active K t b).map R
  have hD : finrank K D = {j | t j ≤ b}.ncard :=
    (Submodule.equivMapOfInjective R hR (active K t b)).finrank_eq.symm.trans
      (Hooks.active_count K t b)
  have hU : finrank K U = {g | s g ≤ a}.ncard := Hooks.active_count K s a
  have hs : finrank K (D ⊔ U : Submodule K (G → K)) ≤ Fintype.card G :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi K)
  rw [← hU, ← hD, add_comm (finrank K U), ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right hs _

/-- These hypotheses apply separately to each window. They need no
independence assumptions between windows. -/
structure Good (z : Window (I → C)) : Prop where
  clear : ∀ j, ¬ t j ≤ z.val.1
  excess : Fintype.card G < {g | s g ≤ z.val.1}.ncard + {j | t j ≤ z.val.2}.ncard
  boundary : ∀ y ∈ active K t z.val.2, R y ∈ active K s z.val.1 → R y ≠ 0 →
    touches s z.val.1 (R y) ∧ touches t z.val.2 y

theorem exposed (hR : Function.Injective R) (z : Window (I → C)) (h : Good s t R z) :
    (diagram s t R hsep).Exposed z := by
  refine ⟨source_clear s t R hsep _ h.clear, ?_, ?_, ?_⟩
  · apply Submodule.one_le_finrank_iff.mp
    have hd := intersection_lower s t R hsep hR z.val.1 z.val.2
    have he := h.excess
    omega
  · intro x hx hn p hp hxp
    obtain ⟨y, hy, hxy⟩ := hx.1
    subst x
    exact hp.not_ge ((h.boundary y hy hx.2 hn).1.need hxp)
  · intro x hx hn q hq hxq
    obtain ⟨y, hy, hxy⟩ := hx.1
    subst x
    obtain ⟨y', hy', he⟩ := hxq
    have ha : y' = y := hR he
    subst y'
    exact hq.not_ge ((h.boundary y hy hx.2 hn).2.need hy')

theorem forced {Z : Type*} [Fintype Z] (hR : Function.Injective R)
    (z : Z → Window (I → C)) (hz : Function.Injective z) (hg : ∀ i, Good s t R (z i))
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {u v : ∀ n, A n → I → C}
    (L : HookResolution (diagram s t R hsep) u v) :
    Fintype.card Z ≤ {i | ∃ p, i ∈ Hooks.live (u 0) (v 0) p}.ncard :=
  L.exposed_lower z hz (fun i => exposed s t R hsep hR (z i) (hg i))

#print axioms touches.need
#print axioms diagram
#print axioms source_clear
#print axioms intersection_lower
#print axioms exposed
#print axioms forced

end TensorTDA.Cubic.GoodPairs
