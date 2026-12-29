import FlagAmbient

/-!
# Cutting a step cannot lower the total first multiplicity

Work in a fixed tuple space. The new upper relations use either old
generators or tuples supported in the cut space. The modular law then
bounds the lost cycle classes by the lower homology.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]


def box (I : Type*) (V : Submodule K E) : Submodule K (I → E) where
  carrier := {v | ∀ i, v i ∈ V}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hu hv i => V.add_mem (hu i) (hv i)
  smul_mem' := fun a _ hv i => V.smul_mem a (hv i)

variable [DecidableEq I] {H U : I → Submodule K E} {V : Submodule K E}

theorem box_single (i : I) {x : E} (hx : x ∈ V) : Pi.single i x ∈ box I V := by
  intro j
  by_cases he : j = i
  · subst j
    rw [Pi.single_eq_same]
    exact hx
  rw [Pi.single_eq_of_ne he]
  exact zero_mem _

theorem relations_cut (h : ∀ i, U i ≤ H i ∨ U i ≤ V) :
    relations U ≤ relations H ⊔ box I V := by
  apply span_le.mpr
  rintro _ ⟨i, j, x, hi, hj, rfl⟩
  by_cases hx : x ∈ V
  · exact (show box I V ≤ relations H ⊔ box I V from le_sup_right)
      ((box I V).sub_mem (box_single i hx) (box_single j hx))
  have h1 := (h i).resolve_right (fun hv => hx (hv hi))
  have h2 := (h j).resolve_right (fun hv => hx (hv hj))
  exact (show relations H ≤ relations H ⊔ box I V from le_sup_left)
    (subset_span ⟨i, j, x, h1 hi, h2 hj, rfl⟩)

variable [Fintype I]

omit [DecidableEq I] in
theorem box_inf_cycles (V : Submodule K E) (H : I → Submodule K E) :
    box I V ⊓ cycles H = cycles (fun i => H i ⊓ V) := by
  ext v
  constructor
  · exact fun h => ⟨fun i => ⟨h.2.1 i, h.1 i⟩, h.2.2⟩
  exact fun h => ⟨fun i => (h.1 i).2, fun i => (h.1 i).1, h.2⟩

theorem lost_cycles (h : ∀ i, U i ≤ H i ∨ U i ≤ V) :
    relations U ⊓ cycles H ≤ relations H ⊔ cycles (fun i => H i ⊓ V) := by
  have hl := inf_le_inf (relations_cut h) (le_refl (cycles H))
  rw [sup_inf_assoc_of_le _ (relations_le H), box_inf_cycles] at hl
  exact hl

variable [FiniteDimensional K E]

theorem mass_split (hle : H ≤ U) (h : ∀ i, U i ≤ H i ∨ U i ≤ V) :
    mass H ≤ mass U + mass (fun i => H i ⊓ V) := by
  let L := fun i => H i ⊓ V
  have h1 : relations U ⊔ cycles H ≤ cycles U :=
    sup_le (relations_le U) (cycles_mono hle)
  have h2 : relations U ⊓ cycles H ≤ relations H ⊔ cycles L := lost_cycles h
  have h3 : relations L ≤ relations H ⊓ cycles L :=
    le_inf (relations_mono (fun i => show L i ≤ H i from inf_le_left)) (relations_le L)
  have := finrank_mono h1
  have := finrank_mono h2
  have := finrank_mono h3
  have := finrank_sup_add_finrank_inf_eq (relations U) (cycles H)
  have := finrank_sup_add_finrank_inf_eq (relations H) (cycles L)
  have := mass_add H
  have := mass_add U
  have := mass_add L
  change mass H ≤ mass U + mass L
  omega

theorem mass_zero (H : I → Submodule K E) (i : I) (hi : ∀ j, H j ≤ H i) :
    mass H = 0 := by
  rw [mass_eq]
  exact homology_zero_of_maximal H i hi

#print axioms lost_cycles
#print axioms mass_split

end
end TensorTDA.Flag
