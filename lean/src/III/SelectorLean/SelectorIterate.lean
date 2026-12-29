import SelectorStep

/-!
# Iterating selectors on a list of equations

An operator updates one variable of the function before applying its
selector. The result remains a function on the original parameter space.
-/

namespace TensorTDA.Selector

noncomputable section

open Module
open scoped Classical

variable {K V U I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

/-- Impose all the equations with variable linear forms on their images. -/
def equations (A : I → V →ₗ[K] U) (s : List I) (y : I → Dual K U) : Submodule K V :=
  ⨅ i ∈ s, LinearMap.ker ((y i).comp (A i))

/-- Impose membership in the prescribed lines. -/
def lines (A : I → V →ₗ[K] U) (h : I → U) (s : List I) : Submodule K V :=
  ⨅ i ∈ s, (K ∙ h i).comap (A i)

variable (A : I → V →ₗ[K] U) (h : I → U)

theorem mem_equations {x : V} {s : List I} {y : I → Dual K U} :
    x ∈ equations A s y ↔ ∀ i ∈ s, y i (A i x) = 0 := by
  simp only [equations, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

theorem mem_lines {x : V} {s : List I} :
    x ∈ lines A h s ↔ ∀ i ∈ s, A i x ∈ K ∙ h i := by
  simp only [lines, Submodule.mem_iInf, Submodule.mem_comap]

theorem equations_update {j : I} {s : List I} (hj : j ∉ s)
    (y : I → Dual K U) (z : Dual K U) :
    equations A (j :: s) (Function.update y j z) =
      equations A s y ⊓ LinearMap.ker (z.comp (A j)) := by
  ext x
  rw [mem_equations, Submodule.mem_inf, mem_equations, LinearMap.mem_ker,
    LinearMap.comp_apply]
  constructor
  · intro hm
    refine ⟨fun i hi => ?_, ?_⟩
    · have hne : i ≠ j := by rintro rfl; exact hj hi
      simpa only [Function.update_of_ne hne] using hm i (List.mem_cons_of_mem _ hi)
    · simpa only [Function.update_self] using hm j (List.mem_cons_self ..)
  · rintro ⟨hm, hz⟩ i hi
    rcases List.mem_cons.mp hi with rfl | hin
    · rw [Function.update_self]
      exact hz
    · have hne : i ≠ j := by rintro rfl; exact hj hin
      rw [Function.update_of_ne hne]
      exact hm i hin

theorem lines_cons {j : I} {s : List I} (W : Submodule K V) :
    W ⊓ lines A h (j :: s) = W ⊓ (K ∙ h j).comap (A j) ⊓ lines A h s := by
  ext x
  simp only [Submodule.mem_inf, mem_lines, List.forall_mem_cons,
    Submodule.mem_comap, and_assoc]

/-- Nullity as a function of the entire family of variable linear forms. -/
def observation (W : Submodule K V) (s : List I) (y : I → Dual K U) : ℚ :=
  dimQ (W ⊓ equations A s y)

variable [Infinite K]

/-- Apply one selector pointwise in the remaining variables. -/
def step (j : I) : ((I → Dual K U) → ℚ) →ₗ[ℚ] ((I → Dual K U) → ℚ) where
  toFun f y := selector (K ∙ h j).dualAnnihilator (fun z => f (Function.update y j z))
  map_add' f g := by
    funext y
    exact map_add (selector (K ∙ h j).dualAnnihilator)
      (fun z => f (Function.update y j z)) (fun z => g (Function.update y j z))
  map_smul' c f := by
    funext y
    exact map_smul (selector (K ∙ h j).dualAnnihilator) c
      (fun z => f (Function.update y j z))

/-- Apply the selectors in the order specified by s. -/
def iterate : List I → ((I → Dual K U) → ℚ) →ₗ[ℚ] ((I → Dual K U) → ℚ)
  | [] => LinearMap.id
  | j :: s => (iterate s).comp (step h j)

theorem iterate_const {s : List I} (hs : s ≠ []) (hh : ∀ i, h i ≠ 0) (c : ℚ) :
    iterate (K := K) h s (fun _ => c) = 0 := by
  cases s with
  | nil => exact (hs rfl).elim
  | cons j s =>
    have he : step (K := K) h j (fun _ => c) = 0 := by
      funext y
      exact selector_const (proper_target (hh j)) c
    rw [iterate, LinearMap.comp_apply, he, map_zero]

variable [FiniteDimensional K V]

theorem step_observation (W : Submodule K V) {j : I} {s : List I}
    (hj : j ∉ s) (hh : h j ≠ 0) :
    step h j (observation A W (j :: s)) =
    observation A (W ⊓ (K ∙ h j).comap (A j)) s -
    observation A (W ⊓ LinearMap.ker (A j)) s := by
  funext y
  change selector (K ∙ h j).dualAnnihilator
    (fun z => observation A W (j :: s) (Function.update y j z)) = _
  simp only [observation, equations_update A hj, ← inf_assoc, Pi.sub_apply]
  rw [select_difference _ _ hh, inf_right_comm W (equations A s y),
    inf_right_comm W (equations A s y)]

/-- If a target falls outside the image of its map, it kills the entire
observation independently of the position of that equation. -/
theorem iterate_missing (s : List I) (hs : s.Nodup) (hh : ∀ i, h i ≠ 0)
    (hm : ∃ i ∈ s, h i ∉ LinearMap.range (A i)) (W : Submodule K V) :
    iterate h s (observation A W s) = 0 := by
  induction s generalizing W with
  | nil => simp at hm
  | cons j s ih =>
    obtain ⟨hj, hs'⟩ := List.nodup_cons.mp hs
    rw [iterate, LinearMap.comp_apply]
    obtain ⟨i, hi, hni⟩ := hm
    rcases List.mem_cons.mp hi with rfl | hi
    · have hz : step h i (observation A W (i :: s)) = 0 := by
        funext y
        change selector (K ∙ h i).dualAnnihilator
          (fun z => observation A W (i :: s) (Function.update y i z)) = 0
        simp only [observation, equations_update A hj, ← inf_assoc]
        rw [select_nullity _ _ (hh i), if_neg]
        rintro ⟨x, _, he⟩
        exact hni ⟨x, he⟩
      rw [hz, map_zero]
    · have ih' := ih hs' ⟨i, hi, hni⟩
      rw [step_observation A h W hj (hh j), map_sub, ih', ih', sub_zero]

/-- If a solution with even one vanishing image is zero, all the negative
branches of the successive differences vanish. -/
theorem iterate_lines (s : List I) (hs : s.Nodup) (hh : ∀ i, h i ≠ 0)
    (W : Submodule K V)
    (hz : ∀ x ∈ W ⊓ lines A h s, ∀ i ∈ s, A i x = 0 → x = 0) :
    iterate h s (observation A W s) = fun _ => dimQ (W ⊓ lines A h s) := by
  induction s generalizing W with
  | nil =>
    funext y
    simp [iterate, observation, lines, equations]
  | cons j s ih =>
    obtain ⟨hj, hs'⟩ := List.nodup_cons.mp hs
    rw [lines_cons A h W] at hz ⊢
    have hz' : ∀ x ∈ W ⊓ (K ∙ h j).comap (A j) ⊓ lines A h s,
        ∀ i ∈ s, A i x = 0 → x = 0 :=
      fun x hx i hi => hz x hx i (List.mem_cons_of_mem _ hi)
    have hbot : W ⊓ LinearMap.ker (A j) ⊓ lines A h s = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr ?_
      intro x hx
      have hx' : x ∈ W ⊓ (K ∙ h j).comap (A j) ⊓ lines A h s :=
        ⟨⟨hx.1.1, (A j).ker_le_comap hx.1.2⟩, hx.2⟩
      exact hz x hx' j (List.mem_cons_self ..) hx.1.2
    have hz'' : ∀ x ∈ W ⊓ LinearMap.ker (A j) ⊓ lines A h s,
        ∀ i ∈ s, A i x = 0 → x = 0 :=
      fun x hx _ _ _ => (Submodule.eq_bot_iff _).mp hbot x hx
    rw [iterate, LinearMap.comp_apply, step_observation A h W hj (hh j), map_sub,
      ih hs' _ hz', ih hs' _ hz'', hbot, dimQ_bot]
    funext y
    exact sub_zero _

end

#print axioms mem_equations
#print axioms mem_lines
#print axioms equations_update
#print axioms iterate_const
#print axioms step_observation
#print axioms iterate_missing
#print axioms lines_cons
#print axioms iterate_lines

end TensorTDA.Selector
