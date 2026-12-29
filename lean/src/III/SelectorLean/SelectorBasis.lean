import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# Rational functionals on indicators of linear subspaces

The base field is infinite and has arbitrary characteristic. The space of
rational-valued functions uses pointwise addition and rational multiplication.
-/

namespace TensorTDA.Selector

noncomputable section

open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Rational indicator of a subspace, including the zero space and the whole space. -/
def flag (U : Submodule K V) (x : V) : ℚ := if x ∈ U then 1 else 0

variable [Infinite K]

/-- An inclusion-maximal member has a point in none of the other members. -/
theorem private_point (s : Finset (Submodule K V)) (U : Submodule K V)
    (hU : Maximal (· ∈ s) U) :
    ∃ x ∈ U, ∀ W ∈ s, W ≠ U → x ∉ W := by
  let p : ↥(s.erase U) → Submodule K U := fun i => i.val.comap U.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i hi
    have hle := Submodule.comap_subtype_eq_top.mp hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp i.property
    exact hne (le_antisymm (hU.2 hmem hle) hle)
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨x.val, x.property, fun W hw hn => hx ⟨W, Finset.mem_erase.mpr ⟨hn, hw⟩⟩⟩

/-- No restriction on the dimension or the number of subspaces is required. -/
theorem flag_independent :
    LinearIndependent ℚ (flag (K := K) (V := V)) := by
  refine linearIndependent_iff'.mpr ?_
  intro s c hrel T hT
  by_contra hne
  let t := s.filter fun U => c U ≠ 0
  have ht : t.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨hT, hne⟩⟩
  obtain ⟨U, hU⟩ := Finset.exists_maximal ht
  obtain ⟨hUs, hcU⟩ := Finset.mem_filter.mp hU.1
  obtain ⟨x, hx, hother⟩ := private_point t U hU
  have he := congrFun hrel x
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem U hUs] at he
  · exact hcU (by simpa [flag, hx] using he)
  · intro W hW hn
    by_cases h : c W = 0
    · simp [h]
    · have hno := hother W (Finset.mem_filter.mpr ⟨hW, h⟩) hn
      simp [flag, hno]

/-- Specify arbitrary values on the indicators and extend linearly.
The extension to all functions is chosen only to simplify composition. -/
theorem exists_functional (v : Submodule K V → ℚ) :
    ∃ L : (V → ℚ) →ₗ[ℚ] ℚ, ∀ U : Submodule K V, L (flag U) = v U := by
  have hi := flag_independent (K := K) (V := V)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp hi)
  refine ⟨(Finsupp.linearCombination ℚ v).comp g, fun U => ?_⟩
  have hv := LinearMap.congr_fun hg (Finsupp.single U 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single,
    one_smul, LinearMap.id_apply] at hv
  rw [LinearMap.comp_apply, hv, Finsupp.linearCombination_single, one_smul]

/-- A total rational-linear extension of the subspace selector for target T. -/
def selector (T : Submodule K V) : (V → ℚ) →ₗ[ℚ] ℚ :=
  (exists_functional (fun U => if U ≤ T then 1 else 0)).choose

theorem selector_flag (T U : Submodule K V) :
    selector T (flag U) = if U ≤ T then 1 else 0 :=
  (exists_functional (fun W => if W ≤ T then 1 else 0)).choose_spec U

theorem selector_const {T : Submodule K V} (ht : T ≠ ⊤) (c : ℚ) :
    selector T (fun _ => c) = 0 := by
  have hc : (fun _ : V => c) = c • flag (⊤ : Submodule K V) := by
    funext x
    simp [flag]
  rw [hc, map_smul, selector_flag]
  simp [ht]

end

#print axioms private_point
#print axioms flag_independent
#print axioms exists_functional
#print axioms selector_flag
#print axioms selector_const

end TensorTDA.Selector
