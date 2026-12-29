import CellResult

/-!
# From a free presentation to the homogeneous matrix

Only the first two ordinary free terms are needed. At a real point
the presentation is exact. At the formal terminal point the augmentation
is the zero map onto the zero fibre. No grid, relation basis or dimension
bound is part of the input.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic

variable {K E G H : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype G] [Fintype H]
    {M : Presentation K E Plane} {s : G → ℝ × ℝ} {t : H → ℝ × ℝ}

abbrev standard (K : Type*) [Field K] (s : G → ℝ × ℝ) (x : Plane) :=
  active K (finiteGrade s) x

/-- The ordinary first differential and augmentation, in standard
coordinates on the free summands. -/
structure FreePresentation (M : Presentation K E Plane)
    (s : G → ℝ × ℝ) (t : H → ℝ × ℝ) where
  d : ∀ p : ℝ × ℝ, standard K t ↑p →ₗ[K] standard K s ↑p
  d_natural : ∀ {p q : ℝ × ℝ} (h : p ≤ q) x,
    d q (Submodule.inclusion (active_mono K (finiteGrade t) (WithTop.coe_le_coe.mpr h)) x) =
      Submodule.inclusion (active_mono K (finiteGrade s) (WithTop.coe_le_coe.mpr h)) (d p x)
  aug : ∀ p, standard K s p →ₗ[K] M.Fiber p
  natural : ∀ {p q} (h : p ≤ q) x,
    aug q (Submodule.inclusion (active_mono K (finiteGrade s) h) x) = M.arrow h (aug p x)
  onto : ∀ p, Function.Surjective (aug p)
  exact : ∀ p : ℝ × ℝ, Function.Exact (d p) (aug ↑p)
  terminal : ∀ x, aug ⊤ x = 0

namespace FreePresentation

variable (F : FreePresentation M s t)

noncomputable def unit (K : Type*) [Field K] (t : H → ℝ × ℝ) (j : H) :
    standard K t ↑(t j) :=
  ⟨Pi.basisFun K H j,Submodule.subset_span ⟨j,show finiteGrade t j ≤ (↑(t j) : Plane) from le_refl _,rfl⟩⟩

noncomputable def columns (j : H) : G → K := (F.d (t j) (unit K t j)).val

theorem homogeneous (F : FreePresentation M s t) : Homogeneous s t F.columns :=
  fun j => (F.d (t j) (unit K t j)).property

noncomputable def model := matrix s t F.columns F.homogeneous

theorem d_unit {p : ℝ × ℝ} (j : H) (h : t j ≤ p) :
    (F.d p (Submodule.inclusion
      (active_mono K (finiteGrade t) (WithTop.coe_le_coe.mpr h)) (unit K t j))).val =
      F.columns j :=
  congrArg Subtype.val (F.d_natural h (unit K t j))

theorem d_mem (p : ℝ × ℝ) (x : standard K t ↑p) : (F.d p x).val ∈ F.model.D ↑p := by
  let V := F.model.D ↑p
  obtain ⟨x,hx⟩ := x
  change x ∈ Submodule.span K (Pi.basisFun K H '' {j | finiteGrade t j ≤ (↑p : Plane)}) at hx
  refine Submodule.span_induction (p := fun x hx => (F.d p ⟨x,hx⟩).val ∈ V) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j,hj,rfl⟩
    have hj' : t j ≤ p := WithTop.coe_le_coe.mp hj
    change (F.d p (Submodule.inclusion
      (active_mono K (finiteGrade t) (WithTop.coe_le_coe.mpr hj')) (unit K t j))).val ∈
        (matrix s t F.columns F.homogeneous).D ↑p
    rw [F.d_unit j hj',matrix_image]
    exact Submodule.subset_span ⟨j,hj',rfl⟩
  · change (F.d p 0).val ∈ V
    rw [map_zero]
    exact V.zero_mem
  · intro a b ha hb ha' hb'
    change (F.d p (⟨a,ha⟩ + ⟨b,hb⟩)).val ∈ V
    rw [map_add]
    exact V.add_mem ha' hb'
  · intro c a ha ha'
    change (F.d p (c • ⟨a,ha⟩)).val ∈ V
    rw [map_smul]
    exact V.smul_mem c ha'

theorem image (p : ℝ × ℝ) : F.model.D ↑p =
    LinearMap.range ((standard K s ↑p).subtype.comp (F.d p)) := by
  apply le_antisymm
  · unfold model
    rw [matrix_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨_, F.d_unit j hj⟩
  · rintro _ ⟨x,rfl⟩
    exact F.d_mem p x

theorem aug_zero (p : Plane) (x : standard K s p) : F.aug p x = 0 ↔ x.val ∈ F.model.D p := by
  cases p using WithTop.recTopCoe with
  | top =>
    change F.aug ⊤ x = 0 ↔ x.val ∈ relations t F.columns ⊤
    rw [F.terminal, relations_top]
    simp
  | coe p =>
    rw [F.exact, F.image]
    exact ⟨by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩,
      by rintro ⟨y,h⟩; exact ⟨y,Subtype.ext h⟩⟩

noncomputable def toTarget : Morphism F.model M where
  linear p := (F.model.relations p).liftQ (F.aug p)
    (fun x hx => LinearMap.mem_ker.mpr ((F.aug_zero p x).mpr hx))
  natural := by
    intro p q h x
    obtain ⟨x,rfl⟩ := F.model.project_surjective p x
    exact F.natural h x

theorem toTarget_project (p : Plane) (x : standard K s p) :
    F.toTarget.linear p (F.model.project p x) = F.aug p x := rfl

theorem toTarget_bijective (p : Plane) : Function.Bijective (F.toTarget.linear p) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨x,rfl⟩ := F.model.project_surjective p x
    exact (F.model.project_zero_iff p x).mpr ((F.aug_zero p x).mp hx)
  · intro y
    obtain ⟨x,hx⟩ := F.onto p y
    exact ⟨F.model.project p x,hx⟩

noncomputable def fromTarget : Morphism M F.model where
  linear p := (LinearEquiv.ofBijective _ (F.toTarget_bijective p)).symm.toLinearMap
  natural := by
    intro p q h x
    apply (F.toTarget_bijective q).injective
    rw [F.toTarget.natural]
    change (LinearEquiv.ofBijective _ (F.toTarget_bijective q))
      ((LinearEquiv.ofBijective _ (F.toTarget_bijective q)).symm _) =
        M.arrow h ((LinearEquiv.ofBijective _ (F.toTarget_bijective p))
          ((LinearEquiv.ofBijective _ (F.toTarget_bijective p)).symm _))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem cancel (p : Plane) (x : M.Fiber p) :
    F.toTarget.linear p (F.fromTarget.linear p x) = x :=
  (LinearEquiv.ofBijective _ (F.toTarget_bijective p)).apply_symm_apply x

end FreePresentation

#print axioms FreePresentation.homogeneous
#print axioms FreePresentation.d_unit
#print axioms FreePresentation.d_mem
#print axioms FreePresentation.image
#print axioms FreePresentation.aug_zero
#print axioms FreePresentation.toTarget
#print axioms FreePresentation.toTarget_bijective
#print axioms FreePresentation.fromTarget
#print axioms FreePresentation.cancel

end TensorTDA.Cell
