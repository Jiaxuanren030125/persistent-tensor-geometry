import WindowMaps

/-!
# Diagonal images and descent of maps

The lifted terms of the restricted resolution have injective arrows.
The augmentation has quotient-valued targets and is treated separately.
-/

namespace TensorTDA.Cubic

variable {K E E' P : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [PartialOrder P]

theorem diag_le (z : Window P) : diag z.val.1 ≤ z := ⟨le_rfl, z.property⟩

namespace Presentation

variable (F : Presentation K E P)

/-- The unquotiented structure maps. -/
abbrev step {z w : Window P} (h : z ≤ w) : F.windows.U z →ₗ[K] F.windows.U w :=
  Submodule.inclusion (F.windows.up h)

theorem step_injective {z w : Window P} (h : z ≤ w) : Function.Injective (F.step h) :=
  Submodule.inclusion_injective _

theorem step_project {z w : Window P} (h : z ≤ w) (x : F.windows.U z) :
    F.windows.project w (F.step h x) = F.windows.arrow h (F.windows.project z x) :=
  rfl

/-- The diagonal subspace is exactly the kernel of projection. -/
theorem project_zero_diag_iff (z : Window P) (x : F.windows.U z) :
    F.windows.project z x = 0 ↔ ∃ y, F.step (diag_le z) y = x := by
  rw [F.windows.project_zero_iff, F.windows_diagonal]
  exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

theorem diagonal_zero (p : P) (x : F.windows.Fiber (diag p)) : x = 0 := by
  obtain ⟨x, rfl⟩ := F.windows.project_surjective (diag p) x
  exact (F.project_zero_diag_iff (diag p) x).mpr ⟨x, rfl⟩

end Presentation

/-- A map of restricted principal terms before dividing out the diagonal. -/
structure LiftMap (F : Presentation K E P) (G : Presentation K E' P) where
  linear : ∀ z, F.windows.U z →ₗ[K] G.windows.U z
  natural : ∀ {z w} (h : z ≤ w) (x : F.windows.U z),
    linear w (F.step h x) = G.step h (linear z x)

/-- A map from a restricted principal term to a kernel diagram. -/
structure Augment (F : Presentation K E P) (G : Presentation K E' P) where
  linear : ∀ z, F.windows.U z →ₗ[K] G.windows.Fiber z
  natural : ∀ {z w} (h : z ≤ w) (x : F.windows.U z),
    linear w (F.step h x) = G.windows.arrow h (linear z x)

variable {F : Presentation K E P} {G : Presentation K E' P}

namespace Augment

variable (d : Augment F G)

theorem kills_diagonal (z : Window P) :
    F.windows.relations z ≤ LinearMap.ker (d.linear z) := by
  intro x hx
  have hz := (F.windows.project_zero_iff z x).mpr hx
  obtain ⟨y, rfl⟩ := (F.project_zero_diag_iff z x).mp hz
  rw [LinearMap.mem_ker, d.natural, G.diagonal_zero z.val.1 (d.linear _ y), map_zero]

/-- The augmentation factors through the quotient by naturality at the diagonal. -/
def quotient : WindowMap F G where
  atWindow z := (F.windows.relations z).liftQ (d.linear z) (d.kills_diagonal z)
  commutes := by
    intro z w h x
    obtain ⟨x, rfl⟩ := F.windows.project_surjective z x
    exact d.natural h x

theorem project (z : Window P) (x : F.windows.U z) :
    d.quotient.atWindow z (F.windows.project z x) = d.linear z x :=
  rfl

theorem quotient_surjective (z : Window P) (hs : Function.Surjective (d.linear z)) :
    Function.Surjective (d.quotient.atWindow z) := by
  intro y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨F.windows.project z x, hx⟩

end Augment

namespace LiftMap

variable (d : LiftMap F G)

def projectTarget : Augment F G where
  linear z := (G.windows.project z).comp (d.linear z)
  natural := by
    intro z w h x
    rw [LinearMap.comp_apply, d.natural, G.step_project, LinearMap.comp_apply]

def quotient : WindowMap F G := d.projectTarget.quotient

theorem project (z : Window P) (x : F.windows.U z) :
    d.quotient.atWindow z (F.windows.project z x) = G.windows.project z (d.linear z x) :=
  rfl

/-- A monomorphism of the lifted terms stays injective provided every element of
its range coming from the diagonal has a diagonal preimage. -/
theorem quotient_injective (z : Window P) (hin : Function.Injective (d.linear z))
    (hs : ∀ x, G.windows.project z (d.linear z x) = 0 →
      ∃ y, F.windows.project z y = 0 ∧ d.linear z y = d.linear z x) :
    Function.Injective (d.quotient.atWindow z) := by
  intro x y hxy
  obtain ⟨w, hw⟩ := F.windows.project_surjective z (x - y)
  have hz : d.quotient.atWindow z (F.windows.project z w) = 0 := by
    rw [hw, map_sub, hxy, sub_self]
  obtain ⟨w', hw', h⟩ := hs w hz
  exact sub_eq_zero.mp (hw.symm.trans (by rw [← hin h]; exact hw'))

end LiftMap

#print axioms Presentation.step_injective
#print axioms Presentation.project_zero_diag_iff
#print axioms Presentation.diagonal_zero
#print axioms Augment.kills_diagonal
#print axioms Augment.quotient
#print axioms Augment.quotient_surjective
#print axioms LiftMap.quotient
#print axioms LiftMap.project
#print axioms LiftMap.quotient_injective

end TensorTDA.Cubic
