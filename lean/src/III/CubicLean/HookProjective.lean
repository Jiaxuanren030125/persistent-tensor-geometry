import Hooks

/-!
# Maps out of hook sums and their lifting property

A natural map out of a finite sum of hooks corresponds to one vector in
the relevant structure-map kernel for each label. This includes the case
of a zero hook. The description yields the relative lifting property.
-/

namespace TensorTDA.Cubic

variable {K E E' E'' P : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  [AddCommGroup E''] [Module K E''] [Lattice P]

structure Morphism (F : Presentation K E P) (G : Presentation K E' P) where
  linear : ∀ p, F.Fiber p →ₗ[K] G.Fiber p
  natural : ∀ {p q} (h : p ≤ q) (x : F.Fiber p), linear q (F.arrow h x) = G.arrow h (linear p x)

namespace Morphism

variable {F : Presentation K E P} {G : Presentation K E' P} {H : Presentation K E'' P}

theorem ext {f g : Morphism F G} (h : ∀ p, f.linear p = g.linear p) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def comp (g : Morphism G H) (f : Morphism F G) : Morphism F H where
  linear p := (g.linear p).comp (f.linear p)
  natural := by
    intro p q h x
    rw [LinearMap.comp_apply, f.natural, g.natural, LinearMap.comp_apply]

/-- Surjectivity on every kernel. At a terminal zero target this includes
surjectivity on the source fibre. -/
def LiftsKernels (f : Morphism F G) : Prop :=
  ∀ {p q} (h : p ≤ q) (y : G.Fiber p), G.arrow h y = 0 →
    ∃ x, F.arrow h x = 0 ∧ f.linear p x = y

end Morphism

namespace Hooks

variable {A : Type*} [Finite A] (u v : A → P) (F : Presentation K E P)

abbrev Values := ∀ i, F.Kernel (show u i ≤ u i ⊔ v i from le_sup_left)

/-- Evaluate each hook at its birth. -/
noncomputable def evaluate (f : Morphism (diagram K u v) F) : Values u v F :=
  fun i => ⟨f.linear (u i) (generator K u v (u i) i le_rfl), by
    rw [LinearMap.mem_ker, ← f.natural, generator_arrow,
      (generator_zero K u v _ i _).mpr le_sup_right, map_zero]⟩

/-- Extend the chosen values linearly on the basis of live hooks. -/
noncomputable def extendValues (x : Values u v F) (p : P) :
    (diagram K u v).Fiber p →ₗ[K] F.Fiber p :=
  (basis K u v p).constr K fun i => F.arrow i.property.1 (x i.val)

theorem extend_generator (x : Values u v F) (p : P) (i : A) (hi : u i ≤ p) :
    extendValues u v F x p (generator K u v p i hi) = F.arrow hi (x i) := by
  by_cases hv : v i ≤ p
  · rw [(generator_zero K u v p i hi).mpr hv, map_zero]
    have he := F.arrow_comp (show u i ≤ u i ⊔ v i from le_sup_left) (sup_le hi hv)
    rw [← he, LinearMap.comp_apply, LinearMap.mem_ker.mp (x i).property, map_zero]
  · let j : live u v p := ⟨i, (mem_live u v p i).mpr ⟨hi, hv⟩⟩
    have he : basis K u v p j = generator K u v p i hi := basis_apply K u v p j
    rw [← he, extendValues, Module.Basis.constr_basis]

noncomputable def fromValues (x : Values u v F) : Morphism (diagram K u v) F where
  linear := extendValues u v F x
  natural := by
    intro p q h w
    suffices (extendValues u v F x q).comp ((diagram K u v).arrow h) =
        (F.arrow h).comp (extendValues u v F x p) from LinearMap.congr_fun this w
    apply (basis K u v p).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, basis_apply, generator_arrow,
      extend_generator, extend_generator, ← LinearMap.comp_apply, F.arrow_comp]

theorem evaluate_fromValues (x : Values u v F) :
    evaluate u v F (fromValues u v F x) = x := by
  funext i
  apply Subtype.ext
  change extendValues u v F x (u i) (generator K u v (u i) i le_rfl) = _
  rw [extend_generator, F.arrow_refl, LinearMap.id_apply]

theorem fromValues_evaluate (f : Morphism (diagram K u v) F) :
    fromValues u v F (evaluate u v F f) = f := by
  apply Morphism.ext
  intro p
  apply (basis K u v p).ext
  intro i
  rw [basis_apply]
  change extendValues u v F _ p _ = _
  rw [extend_generator]
  change F.arrow i.property.1 (f.linear (u i.val) (generator K u v (u i.val) i.val le_rfl)) = _
  rw [← f.natural, generator_arrow]

/-- A bijection on actual families of linear natural maps. -/
noncomputable def homEquiv : Morphism (diagram K u v) F ≃ Values u v F where
  toFun := evaluate u v F
  invFun := fromValues u v F
  left_inv := fromValues_evaluate u v F
  right_inv := evaluate_fromValues u v F

/-- A sum of hooks is projective for every map surjective on kernels. -/
theorem projective {G : Presentation K E' P} (π : Morphism F G)
    (hπ : π.LiftsKernels) (f : Morphism (diagram K u v) G) :
    ∃ g : Morphism (diagram K u v) F, π.comp g = f := by
  choose x hx he using fun i =>
    hπ (show u i ≤ u i ⊔ v i from le_sup_left)
      (evaluate u v G f i).val (evaluate u v G f i).property
  let w : Values u v F := fun i => ⟨x i, hx i⟩
  refine ⟨fromValues u v F w, (homEquiv u v G).injective ?_⟩
  funext i
  apply Subtype.ext
  change π.linear (u i) (evaluate u v F (fromValues u v F w) i) = _
  rw [evaluate_fromValues]
  exact he i

#print axioms evaluate
#print axioms extend_generator
#print axioms fromValues
#print axioms evaluate_fromValues
#print axioms fromValues_evaluate
#print axioms homEquiv
#print axioms projective

end Hooks

end TensorTDA.Cubic
