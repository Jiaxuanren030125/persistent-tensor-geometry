import FlagAmbient

/-!
# Image cubes and a correction in one source slot

A cycle of images can be lifted component by component. Its sum lies in
the kernel and can be subtracted from the distinguished slot. This gives
surjectivity on cycles. Relations always map into relations.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

variable {V : Type*} [AddCommGroup V] [Module K V]

def onTuples (I : Type*) (A : E →ₗ[K] V) : (I → E) →ₗ[K] (I → V) where
  toFun x i := A (x i)
  map_add' x y := funext fun i => map_add A (x i) (y i)
  map_smul' a x := funext fun i => map_smul A a (x i)

variable (A : E →ₗ[K] V) (H : I → Submodule K E) [DecidableEq I]

theorem onTuples_single (i : I) (x : E) :
    onTuples I A (Pi.single i x) = Pi.single i (A x) := by
  funext j
  change A ((Pi.single i x : I → E) j) = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

theorem map_relations_le :
    (relations H).map (onTuples I A) ≤ relations (fun i => (H i).map A) := by
  rw [relations, Submodule.map_span]
  apply span_le.mpr
  rintro _ ⟨_, ⟨i, j, x, hi, hj, rfl⟩, rfl⟩
  rw [map_sub, onTuples_single, onTuples_single]
  exact subset_span ⟨i, j, A x, ⟨x, hi, rfl⟩, ⟨x, hj, rfl⟩, rfl⟩

variable [Fintype I]

theorem map_cycles (W : Submodule K E) (d : I) (hW : ∀ i, H i ≤ W)
    (hd : W ⊓ ker A ≤ H d) :
    (cycles H).map (onTuples I A) = cycles (fun i => (H i).map A) := by
  ext v
  constructor
  · rintro ⟨u, ⟨hu, hs⟩, rfl⟩
    refine ⟨fun i => ⟨u i, hu i, rfl⟩, ?_⟩
    change ∑ i, A (u i) = 0
    rw [← map_sum, hs, map_zero]
  rintro ⟨hv, hs⟩
  choose u hu he using fun i => (Submodule.mem_map.mp (hv i))
  let s := ∑ i, u i
  have hzero : A s = 0 := by
    unfold s
    rw [map_sum]
    simp only [he, hs]
  have hsd : s ∈ H d := hd ⟨W.sum_mem (fun i _ => hW i (hu i)), hzero⟩
  have hsingle : ∀ i, (Pi.single d s : I → E) i ∈ H i := by
    intro i
    by_cases h : i = d
    · subst i
      rw [Pi.single_eq_same]
      exact hsd
    rw [Pi.single_eq_of_ne h]
    exact zero_mem _
  refine ⟨u - Pi.single d s, ⟨fun i => (H i).sub_mem (hu i) (hsingle i), ?_⟩, ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true, s, sub_self]
  rw [map_sub, onTuples_single, hzero, Pi.single_zero, sub_zero]
  exact funext he

variable [FiniteDimensional K E]

omit [Fintype I] [DecidableEq I] in
theorem map_nullity (S : Submodule K E) :
    finrank K (S.map A) + finrank K (S ⊓ ker A : Submodule K E) = finrank K S := by
  have he : ker (A.domRestrict S) = (S ⊓ ker A).submoduleOf S := by
    ext x
    exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
  have h := (A.domRestrict S).finrank_range_add_finrank_ker
  have hle : S ⊓ ker A ≤ S := inf_le_left
  rw [LinearMap.range_domRestrict, he, (submoduleOfEquivOfLe hle).finrank_eq] at h
  exact h

/-- The pair corners are supplied separately. In an image cube, an intersection
of two images can be larger than the image of their intersection. -/
def cornerRelations (P : I → I → Submodule K V) : Submodule K (I → V) :=
  span K {z | ∃ i j x, x ∈ P i j ∧ z = Pi.single i x - Pi.single j x}

abbrev CornerHomology (S : I → Submodule K V) (P : I → I → Submodule K V) :=
  (cycles S) ⧸ ((cornerRelations P).submoduleOf (cycles S))

omit [FiniteDimensional K E] [Fintype I] in
theorem map_relations_exact :
    (relations H).map (onTuples I A) =
      cornerRelations (fun i j => (H i ⊓ H j).map A) := by
  rw [relations, Submodule.map_span, cornerRelations]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨i, j, x, hi, hj, rfl⟩, rfl⟩
    exact ⟨i, j, A x, ⟨x, ⟨hi, hj⟩, rfl⟩, by rw [map_sub, onTuples_single, onTuples_single]⟩
  rintro ⟨i, j, _, ⟨x, ⟨hi, hj⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨i, j, x, hi, hj, rfl⟩, by rw [map_sub, onTuples_single, onTuples_single]⟩

omit [FiniteDimensional K E] in
theorem kernel_cycles (W : Submodule K E) (d : I)
    (hW : ∀ i, H i ≤ W) (hd : W ⊓ ker A ≤ H d) :
    cycles H ⊓ ker (onTuples I A) = relations H ⊓ ker (onTuples I A) := by
  apply le_antisymm _ (inf_le_inf (relations_le H) le_rfl)
  rintro u ⟨⟨hu, hs⟩, hz⟩
  refine ⟨?_, hz⟩
  have hd' : ∀ i, u i ∈ H d := fun i =>
    hd ⟨hW i (hu i), congrFun (mem_ker.mp hz) i⟩
  have hm : ∑ i, (Pi.single i (u i) - Pi.single d (u i) : I → E) ∈ relations H :=
    (relations H).sum_mem fun i _ => subset_span ⟨i, d, u i, hu i, hd' i, rfl⟩
  have he : (∑ i, (Pi.single d (u i) : I → E)) = 0 := by
    change (∑ i, LinearMap.single K (fun _ : I => E) d (u i)) = 0
    rw [← map_sum, hs, map_zero]
  rw [Finset.sum_sub_distrib, Finset.univ_sum_single, he, sub_zero] at hm
  exact hm

theorem image_homology_eq [FiniteDimensional K V] (W : Submodule K E) (d : I)
    (hW : ∀ i, H i ≤ W) (hd : W ⊓ ker A ≤ H d) :
    finrank K (CornerHomology (fun i => (H i).map A)
      (fun i j => (H i ⊓ H j).map A)) = mass H := by
  have hc := map_nullity (onTuples I A) (cycles H)
  rw [kernel_cycles A H W d hW hd, map_cycles A H W d hW hd] at hc
  have hr := map_nullity (onTuples I A) (relations H)
  rw [map_relations_exact] at hr
  have hle : cornerRelations (fun i j => (H i ⊓ H j).map A) ≤
      cycles (fun i => (H i).map A) := by
    rw [← map_relations_exact, ← map_cycles A H W d hW hd]
    exact Submodule.map_mono (relations_le H)
  have hq := ((cornerRelations (fun i j => (H i ⊓ H j).map A)).submoduleOf
    (cycles (fun i => (H i).map A))).finrank_quotient_add_finrank
  rw [(submoduleOfEquivOfLe hle).finrank_eq] at hq
  have := mass_add H
  unfold CornerHomology
  omega

#print axioms map_relations_exact
#print axioms map_cycles
#print axioms kernel_cycles
#print axioms image_homology_eq

end
end TensorTDA.Flag
