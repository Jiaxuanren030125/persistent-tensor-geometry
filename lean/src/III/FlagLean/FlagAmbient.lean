import FlagCube

/-!
# The cube inside a fixed ambient tuple space

This model puts cycles and boundaries for all possible fibres inside
`I → E`. It allows dimension comparisons when a coarse flag step is split.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

variable (H : I → Submodule K E) [DecidableEq I] [Fintype I]

def cycles : Submodule K (I → E) where
  carrier := {v | (∀ i, v i ∈ H i) ∧ ∑ i, v i = 0}
  zero_mem' := ⟨fun i => zero_mem _, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, hsu⟩ ⟨hv, hsv⟩
    exact ⟨fun i => (H i).add_mem (hu i) (hv i), by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsu, hsv, add_zero]⟩
  smul_mem' := by
    rintro a u ⟨hu, hsu⟩
    exact ⟨fun i => (H i).smul_mem a (hu i), by
      simp only [Pi.smul_apply, ← Finset.smul_sum, hsu, smul_zero]⟩

def relations : Submodule K (I → E) :=
  span K {z | ∃ i j x, x ∈ H i ∧ x ∈ H j ∧ z = Pi.single i x - Pi.single j x}

def tupleMap : Chains H →ₗ[K] (I → E) where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] [Fintype I] in
theorem tupleMap_injective : Function.Injective (tupleMap H) :=
  fun _ _ he => funext fun i => Subtype.ext (congrFun he i)

omit [Fintype I] in
theorem tupleMap_unit (i : I) (x : H i) :
    tupleMap H (unitAt H i x) = Pi.single i x.val := by
  funext j
  change ((Pi.single i x : Chains H) j).val = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
  rfl

omit [Fintype I] in
theorem image_relations : (boundaries H).map (tupleMap H) = relations H := by
  rw [boundaries, Submodule.map_span, relations]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨i, j, x, hi, hj, rfl⟩, rfl⟩
    exact ⟨i, j, x, hi, hj, by rw [map_sub, tupleMap_unit, tupleMap_unit]⟩
  rintro ⟨i, j, x, hi, hj, rfl⟩
  exact ⟨_, ⟨i, j, x, hi, hj, rfl⟩, by rw [map_sub, tupleMap_unit, tupleMap_unit]⟩

theorem image_cycles : (ker (differential H)).map (tupleMap H) = cycles H := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, mem_ker, differential_apply] at hu
    exact ⟨fun i => (u i).property, hu⟩
  rintro ⟨hv, hsum⟩
  refine ⟨fun i => ⟨v i, hv i⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, mem_ker, differential_apply]
  exact hsum

theorem relations_le : relations H ≤ cycles H := by
  rw [← image_relations, ← image_cycles]
  exact Submodule.map_mono (boundaries_le_cycles H)

def mass : ℕ := finrank K (cycles H) - finrank K (relations H)

variable [FiniteDimensional K E]

theorem mass_add : mass H + finrank K (relations H) = finrank K (cycles H) :=
  Nat.sub_add_cancel (finrank_mono (relations_le H))

theorem mass_eq : mass H = finrank K (Homology H) := by
  have h := ((boundaries H).submoduleOf (ker (differential H))).finrank_quotient_add_finrank
  rw [(submoduleOfEquivOfLe (boundaries_le_cycles H)).finrank_eq,
    (equivMapOfInjective _ (tupleMap_injective H) (boundaries H)).finrank_eq,
    image_relations, (equivMapOfInjective _ (tupleMap_injective H) (ker (differential H))).finrank_eq,
    image_cycles] at h
  unfold mass
  exact (Nat.sub_eq_of_eq_add h.symm)

omit [FiniteDimensional K E] [DecidableEq I] in
theorem cycles_mono {A B : I → Submodule K E} (h : A ≤ B) :
    cycles A ≤ cycles B := fun _ hv => ⟨fun i => h i (hv.1 i), hv.2⟩

omit [FiniteDimensional K E] [Fintype I] in
theorem relations_mono {A B : I → Submodule K E} (h : A ≤ B) :
    relations A ≤ relations B := by
  apply Submodule.span_mono
  rintro _ ⟨i, j, x, hi, hj, rfl⟩
  exact ⟨i, j, x, h i hi, h j hj, rfl⟩

def expand (U : Submodule K E) : (I → U) →ₗ[K] (I → E) where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional K E] [Fintype I] [DecidableEq I] in
theorem expand_injective (U : Submodule K E) : Function.Injective (expand (I := I) U) :=
  fun _ _ he => funext fun i => Subtype.ext (congrFun he i)

omit [FiniteDimensional K E] [Fintype I] in
theorem expand_single (U : Submodule K E) (i : I) (x : U) :
    expand U (Pi.single i x) = Pi.single i x.val := by
  funext j
  change ((Pi.single i x : I → U) j).val = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
  rfl

omit [FiniteDimensional K E] [Fintype I] in
theorem expand_relations (U : Submodule K E) (h : ∀ i, H i ≤ U) :
    (relations fun i => (H i).submoduleOf U).map (expand U) = relations H := by
  rw [relations, Submodule.map_span, relations]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨i, j, x, hi, hj, rfl⟩, rfl⟩
    exact ⟨i, j, x.val, hi, hj, by rw [map_sub, expand_single, expand_single]⟩
  rintro ⟨i, j, x, hi, hj, rfl⟩
  exact ⟨_, ⟨i, j, ⟨x, h i hi⟩, hi, hj, rfl⟩, by rw [map_sub, expand_single, expand_single]⟩

omit [FiniteDimensional K E] [DecidableEq I] in
theorem expand_cycles (U : Submodule K E) (h : ∀ i, H i ≤ U) :
    (cycles fun i => (H i).submoduleOf U).map (expand U) = cycles H := by
  ext v
  constructor
  · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
    refine ⟨hw, ?_⟩
    change ∑ i, U.subtype (w i) = 0
    rw [← map_sum, hs, map_zero]
  rintro ⟨hv, hs⟩
  let w : I → U := fun i => ⟨v i, h i (hv i)⟩
  refine ⟨w, ⟨hv, ?_⟩, rfl⟩
  apply U.injective_subtype
  rw [map_sum, map_zero]
  exact hs

omit [FiniteDimensional K E] in
theorem mass_restrict (U : Submodule K E) (h : ∀ i, H i ≤ U) :
    mass (fun i => (H i).submoduleOf U) = mass H := by
  unfold mass
  rw [(equivMapOfInjective _ (expand_injective U) (cycles _)).finrank_eq,
    expand_cycles H U h, (equivMapOfInjective _ (expand_injective U) (relations _)).finrank_eq,
    expand_relations H U h]

#print axioms mass_restrict
#print axioms image_cycles
#print axioms image_relations
#print axioms mass_eq

end
end TensorTDA.Flag
