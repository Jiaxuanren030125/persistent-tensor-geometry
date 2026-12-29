import Resolution

/-!
# Forced kernel births, with multiplicities

At each ordered pair take the quotient of the kernel by the sum of images
from strictly earlier pairs. Every surjection on kernels from a hook sum
must contain at least this many labels with exactly these endpoints.
-/

namespace TensorTDA.Cubic

open Module

variable {K E E' P : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [Lattice P]

namespace Presentation

variable (M : Presentation K E P)

/-- The subspace inherited from strictly earlier windows. -/
def inherited (z : Window P) : Submodule K (M.Kernel z.property) :=
  ⨆ w : Window P, ⨆ h : w < z,
    LinearMap.range (M.kernelMap w.property z.property h.le.1 h.le.2)

abbrev New (z : Window P) := M.Kernel z.property ⧸ M.inherited z

noncomputable def birthMultiplicity (z : Window P) := finrank K (M.New z)

theorem earlier_zero {w z : Window P} (h : w < z) (x : M.Kernel w.property) :
    (M.inherited z).mkQ (M.kernelMap w.property z.property h.le.1 h.le.2 x) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hr : LinearMap.range (M.kernelMap w.property z.property h.le.1 h.le.2) ≤ M.inherited z :=
    le_iSup₂_of_le w h le_rfl
  exact hr ⟨x, rfl⟩

theorem birth_of_minimal [FiniteDimensional K E] (z : Window P)
    (he : ∀ w : Window P, w < z → M.Kernel w.property = ⊥) :
    M.birthMultiplicity z = finrank K (M.Kernel z.property) := by
  have hbot : M.inherited z = ⊥ := by
    apply bot_unique
    refine iSup₂_le fun w h => ?_
    rintro _ ⟨x, rfl⟩
    have hx := (he w h).le x.property
    rw [Submodule.mem_bot] at hx
    have hz : x = 0 := Subtype.ext hx
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  unfold birthMultiplicity New
  rw [hbot]
  have ht := (⊥ : Submodule K (M.Kernel z.property)).finrank_quotient_add_finrank
  rwa [finrank_bot, add_zero] at ht

end Presentation

namespace Morphism

variable {F : Presentation K E P} {G : Presentation K E' P} (f : Morphism F G)

/-- The map induced by a natural transformation on the lifted source. -/
def onLift (z : Window P) : F.windows.U z →ₗ[K] G.Kernel z.property :=
  ((f.linear z.val.1).restrict (by
    intro x hx
    rw [LinearMap.mem_ker, ← f.natural, LinearMap.mem_ker.mp hx, map_zero])).comp
      (F.descend z.property)

theorem onLift_natural {w z : Window P} (h : w ≤ z) (x : F.windows.U w) :
    f.onLift z (F.step h x) = G.kernelMap w.property z.property h.1 h.2 (f.onLift w x) := by
  apply Subtype.ext
  exact f.natural h.1 (F.descend w.property x)

theorem onLift_surjective (hf : f.LiftsKernels) (z : Window P) :
    Function.Surjective (f.onLift z) := by
  intro y
  obtain ⟨x, hx, he⟩ := hf z.property y.val y.property
  obtain ⟨w, hw⟩ := F.descend_surjective z.property ⟨x, hx⟩
  refine ⟨w, Subtype.ext ?_⟩
  change f.linear z.val.1 (F.descend z.property w) = y.val
  rw [hw]
  exact he

def onBirth (z : Window P) : F.windows.U z →ₗ[K] G.New z :=
  (G.inherited z).mkQ.comp (f.onLift z)

theorem onBirth_surjective (hf : f.LiftsKernels) (z : Window P) :
    Function.Surjective (f.onBirth z) :=
  (G.inherited z).mkQ_surjective.comp (f.onLift_surjective hf z)

theorem onBirth_earlier {w z : Window P} (h : w < z) (x : F.windows.U w) :
    f.onBirth z (F.step h.le x) = 0 := by
  rw [onBirth, LinearMap.comp_apply, f.onLift_natural, G.earlier_zero h]

end Morphism

namespace Hooks

variable {A : Type*} (u v : A → P)

/-- The effective pair after restriction, allowing a zero hook. -/
def birth (i : A) : Window P := ⟨(u i, u i ⊔ v i), le_sup_left⟩

def starts (z : Window P) : Set A := {i | birth u v i = z ∧ ¬ v i ≤ u i}

variable [Finite A] (K : Type*) [Field K]

noncomputable def unitAt (z : Window P) (i : A) (h : birth u v i ≤ z) :
    (diagram K u v).windows.U z :=
  ⟨Pi.basisFun K A i, by
    rw [principal_eq]
    exact Submodule.subset_span ⟨i, (restrict_principal u v z i).mpr h, rfl⟩⟩

/-- The live principal coordinate vectors span every lifted window. -/
theorem units_span (z : Window P) :
    ⊤ ≤ Submodule.span K (Set.range (fun i : {i // birth u v i ≤ z} =>
      unitAt u v K z i.val i.property)) := by
  let L := Submodule.span K (Set.range (fun i : {i // birth u v i ≤ z} =>
    unitAt u v K z i.val i.property))
  let U := (diagram K u v).windows.U z
  have ht : U ≤ L.map U.subtype := by
    change (diagram K u v).windows.U z ≤ _
    rw [principal_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hb : birth u v i ≤ z := (restrict_principal u v z i).mp hi
    exact ⟨unitAt u v K z i hb, Submodule.subset_span ⟨⟨i, hb⟩, rfl⟩, rfl⟩
  intro x _
  obtain ⟨y, hy, he⟩ := ht x.property
  exact (Subtype.ext he : y = x) ▸ hy

end Hooks

namespace Morphism

open Hooks

variable {A : Type*} [Finite A] {u v : A → P} {M : Presentation K E P}
    (π : Morphism (diagram K u v) M)

theorem obsolete_zero (z : Window P) (i : A) (h : birth u v i ≤ z)
    (hi : i ∉ starts u v z) : π.onBirth z (unitAt u v K z i h) = 0 := by
  rcases h.lt_or_eq with hlt | he
  · exact π.onBirth_earlier hlt (unitAt u v K (birth u v i) i le_rfl)
  · subst z
    have hv : v i ≤ u i := by
      by_contra hv
      exact hi ⟨rfl, hv⟩
    have hz : (diagram K u v).descend (birth u v i).property
        (unitAt u v K (birth u v i) i h) = 0 := by
      apply (Presentation.descend_zero_iff _ _ _).mpr
      exact Submodule.subset_span ⟨i, sup_le le_rfl hv, rfl⟩
    unfold onBirth onLift
    erw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero, map_zero]

/-- Every positive-dimensional quotient at `z` costs that many distinct
nonzero hook labels with first and effective second endpoints exactly `z`. -/
theorem forced_multiplicity (hπ : π.LiftsKernels) (z : Window P) :
    M.birthMultiplicity z ≤ (starts u v z).ncard := by
  letI := Fintype.ofFinite (starts u v z)
  let b : starts u v z → M.New z := fun i =>
    π.onBirth z (unitAt u v K z i.val i.property.1.le)
  let L := Submodule.span K (Set.range b)
  have hu : ⊤ ≤ L.comap (π.onBirth z) := by
    apply (units_span u v K z).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change π.onBirth z (unitAt u v K z i.val i.property) ∈ L
    by_cases hi : i.val ∈ starts u v z
    · exact Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
    · rw [π.obsolete_zero z _ _ hi]
      exact L.zero_mem
  have hs : Submodule.span K (Set.range b) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨w, rfl⟩ := π.onBirth_surjective hπ z x
    exact hu (Submodule.mem_top (x := w))
  have ht := finrank_le_of_span_eq_top hs
  rwa [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at ht

end Morphism

#print axioms Presentation.earlier_zero
#print axioms Presentation.birth_of_minimal
#print axioms Morphism.onLift_natural
#print axioms Morphism.onBirth_surjective
#print axioms Morphism.onBirth_earlier
#print axioms Hooks.units_span
#print axioms Morphism.obsolete_zero
#print axioms Morphism.forced_multiplicity

end TensorTDA.Cubic
