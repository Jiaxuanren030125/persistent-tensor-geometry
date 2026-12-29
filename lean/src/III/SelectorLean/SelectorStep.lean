import SelectorBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Effect of one variable equation on nullity

We let the variable range over a dual space. This avoids choosing coordinates
and allows the image map to be singular, including the zero map.
-/

namespace TensorTDA.Selector

noncomputable section

open Module
open scoped Classical

variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

/-- Dimension in the rational coefficient field of the observations. -/
def dimQ (W : Submodule K V) : ℚ := finrank K W

theorem dimQ_bot : dimQ (⊥ : Submodule K V) = 0 := by
  simp [dimQ]

theorem dimQ_line {h : U} (hh : h ≠ 0) : dimQ (K ∙ h) = 1 := by
  simp [dimQ, finrank_span_singleton hh]

theorem proper_target {h : U} (hh : h ≠ 0) : (K ∙ h).dualAnnihilator ≠ ⊤ :=
  fun he => hh (Submodule.span_singleton_eq_bot.mp
    (Submodule.dualAnnihilator_eq_top_iff.mp he))

variable [FiniteDimensional K V]

theorem dimQ_rank_nullity (W : Submodule K V) (A : V →ₗ[K] U) :
    dimQ (W.map A) + dimQ (W ⊓ LinearMap.ker A) = dimQ W := by
  have he := (A.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at he
  unfold dimQ
  exact_mod_cast he

/-- For all W, even the zero space, the variable nullity is a constant
plus the indicator of the annihilator of the image. -/
theorem nullity_flag (W : Submodule K V) (A : V →ₗ[K] U) :
    (fun y : Dual K U => dimQ (W ⊓ LinearMap.ker (y.comp A))) =
      (fun _ => dimQ W - 1) + flag (W.map A).dualAnnihilator := by
  funext y
  have hz : y ∈ (W.map A).dualAnnihilator ↔ (y.comp A).domRestrict W = 0 := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro hy
      exact LinearMap.ext fun x => hy _ ⟨x.val, x.property, rfl⟩
    · rintro he _ ⟨x, hx, rfl⟩
      exact LinearMap.congr_fun he ⟨x, hx⟩
  have hr := dimQ_rank_nullity W (y.comp A)
  rw [← LinearMap.range_domRestrict] at hr
  rw [Pi.add_apply, flag, hz]
  split
  · next he =>
      rw [he, LinearMap.range_zero, dimQ_bot, zero_add] at hr
      rw [hr, sub_add_cancel]
  · next he =>
      rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr he)] at hr
      have hone : dimQ (⊤ : Submodule K K) = 1 := by
        simp [dimQ, finrank_top, finrank_self]
      rw [hone, add_comm] at hr
      rw [add_zero, eq_sub_iff_add_eq]
      exact hr

/-- Pulling back a line instead of zero gains exactly one dimension if
and only if the image of W contains the specified nonzero vector. -/
theorem line_gain (W : Submodule K V) (A : V →ₗ[K] U) {h : U} (hh : h ≠ 0) :
    dimQ (W ⊓ (K ∙ h).comap A) - dimQ (W ⊓ LinearMap.ker A) =
    if h ∈ W.map A then 1 else 0 := by
  have hr := dimQ_rank_nullity (W ⊓ (K ∙ h).comap A) A
  rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc,
    inf_eq_right.mpr (LinearMap.ker_le_comap A)] at hr
  rw [← hr, add_sub_cancel_right]
  split
  · next hm =>
      rw [inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem h _).mpr hm)]
      exact dimQ_line hh
  · next hm =>
      have hd : Disjoint (W.map A) (K ∙ h) :=
        Submodule.disjoint_span_singleton.mpr fun hmem => (hm hmem).elim
      rw [hd.eq_bot, dimQ_bot]

variable [Infinite K]

theorem select_nullity (W : Submodule K V) (A : V →ₗ[K] U) {h : U} (hh : h ≠ 0) :
    selector (K ∙ h).dualAnnihilator
      (fun y : Dual K U => dimQ (W ⊓ LinearMap.ker (y.comp A))) =
      if h ∈ W.map A then 1 else 0 := by
  rw [nullity_flag, map_add, selector_const (proper_target hh), zero_add, selector_flag]
  simp only [Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    Submodule.span_singleton_le_iff_mem]

theorem select_difference (W : Submodule K V) (A : V →ₗ[K] U) {h : U} (hh : h ≠ 0) :
    selector (K ∙ h).dualAnnihilator
      (fun y : Dual K U => dimQ (W ⊓ LinearMap.ker (y.comp A))) =
    dimQ (W ⊓ (K ∙ h).comap A) - dimQ (W ⊓ LinearMap.ker A) := by
  rw [select_nullity W A hh, line_gain W A hh]

end

#print axioms dimQ_bot
#print axioms dimQ_line
#print axioms proper_target
#print axioms dimQ_rank_nullity
#print axioms nullity_flag
#print axioms line_gain
#print axioms select_nullity
#print axioms select_difference

end TensorTDA.Selector
