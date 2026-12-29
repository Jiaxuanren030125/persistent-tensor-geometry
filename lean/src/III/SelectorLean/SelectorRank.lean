import SelectorRows

/-!
# A linear selector for the rank function of a connected support

The operator acts on rational-valued functions of the edge array. Its
definition is independent of the tested summand, including its support.
-/

namespace TensorTDA.Thin.Pattern

noncomputable section

open Module TensorTDA.Selector
open scoped Classical

variable {K E R C : Type*} [Field K] [Infinite K] (G : Pattern R C E)

section Connected

variable [Fintype C] {h : E → K}

theorem iterate_nullity (hc : G.Connected) (hh : ∀ e, h e ≠ 0)
    (a : E → K) {s : List R} (hs : ∀ i, i ∈ s) (hn : s.Nodup) :
    iterate (G.rowDatum h) s (observation (G.rowImage a) ⊤ s) =
      fun _ => if G.Scales a h then 1 else 0 := by
  have hrow := G.rowDatum_nonzero hc hh
  by_cases ha : ∀ e, a e ≠ 0
  · have hz : ∀ x ∈ (⊤ : Submodule K (C → K)) ⊓ lines (G.rowImage a) (G.rowDatum h) s,
        ∀ i ∈ s, G.rowImage a i x = 0 → x = 0 :=
      fun _ hx i _ => G.zero_image hc ha hh hs hx.2 i
    rw [iterate_lines _ _ s hn hrow ⊤ hz, top_inf_eq, G.solution_dimension hc ha hh hs]
  · have hm : ∃ e, a e = 0 := by simpa only [not_forall, not_not] using ha
    obtain ⟨e, he⟩ := hm
    have hmiss := G.missing_row he (hh e)
    have hns : ¬ G.Scales a h := by
      rintro ⟨u, x, _, _, hf⟩
      exact hh e (by rw [hf e, he, mul_zero, zero_mul])
    rw [iterate_missing _ _ s hn hrow ⟨G.row e, hs _, hmiss⟩]
    simp only [if_neg hns]
    rfl

variable [Fintype E]

omit [Infinite K] in
theorem observation_rank (a : E → K) {s : List R} (hs : ∀ i, i ∈ s) :
    observation (G.rowImage a) ⊤ s =
      (fun _ => (Fintype.card C : ℚ)) - fun y => (G.rank a (G.coefficients y) : ℚ) := by
  funext y
  rw [observation, top_inf_eq, G.equations_kernel a y hs, dimQ, Pi.sub_apply]
  exact_mod_cast G.rank_nullity a (G.coefficients y)

end Connected

variable [Fintype R]

/-- Choose an order once and then use the same operator for every
candidate input rank function. The minus sign converts rank to nullity. -/
def rankSelector (h : E → K) : ((E → K) → ℚ) →ₗ[ℚ] ℚ :=
  -((LinearMap.proj (0 : R → Dual K (E → K))).comp
    ((iterate (G.rowDatum h) Finset.univ.toList).comp
      (LinearMap.funLeft ℚ ℚ G.coefficients)))

variable [Fintype C] [Fintype E]

/-- Exact detection on a connected graph. The input array may have zeros. -/
theorem rankSelector_apply {h : E → K} (hc : G.Connected) (hh : ∀ e, h e ≠ 0)
    (a : E → K) :
    G.rankSelector h (fun Y => (G.rank a Y : ℚ)) = if G.Scales a h then 1 else 0 := by
  let s : List R := Finset.univ.toList
  have hs : ∀ i, i ∈ s := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  have hn : s.Nodup := Finset.nodup_toList _
  have hne : s ≠ [] := by
    obtain ⟨e⟩ := hc.edge
    intro he
    simpa only [he, List.not_mem_nil] using hs (G.row e)
  have he := G.iterate_nullity hc hh a hs hn
  rw [G.observation_rank a hs, map_sub, iterate_const _ hne (G.rowDatum_nonzero hc hh),
    zero_sub] at he
  exact congrFun he 0

end

#print axioms iterate_nullity
#print axioms observation_rank
#print axioms rankSelector_apply

end TensorTDA.Thin.Pattern
