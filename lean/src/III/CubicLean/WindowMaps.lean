import WindowQuotient

/-!
# Recovering maps of diagrams from maps of windows

With a terminal zero fibre, the window ending at the new top recovers the
original module. An arbitrary natural map of windows is the restriction of
its action on these top-ending windows to every structure-map kernel.
-/

namespace TensorTDA.Cubic

variable {K E E' E'' P : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  [AddCommGroup E''] [Module K E''] [PartialOrder P] [OrderTop P]

def ray (p : P) : Window P := ⟨(p, ⊤), le_top⟩

theorem ray_mono {p q : P} (h : p ≤ q) : ray p ≤ ray q := ⟨h, le_rfl⟩

theorem le_ray (z : Window P) : z ≤ ray z.val.1 := ⟨le_rfl, le_top⟩

namespace Presentation

variable (F : Presentation K E P) (ht : F.D ⊤ = F.U ⊤)

theorem kernel_top (ht : F.D ⊤ = F.U ⊤) (p : P) :
    F.Kernel (show p ≤ ⊤ from le_top) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨x, rfl⟩ := F.project_surjective p x
  rw [LinearMap.mem_ker, F.arrow_project, F.project_zero_iff, ht]
  exact (Submodule.inclusion (F.up le_top) x).property

/-- Evaluating the kernel diagram at the new greatest target. -/
noncomputable def recover (ht : F.D ⊤ = F.U ⊤) (p : P) :
    F.windows.Fiber (ray p) ≃ₗ[K] F.Fiber p :=
  (F.kernelEquiv (ray p)).trans
    ((LinearEquiv.ofEq _ _ (F.kernel_top ht p)).trans Submodule.topEquiv)

theorem recover_apply (ht : F.D ⊤ = F.U ⊤) (p : P) (x : F.windows.Fiber (ray p)) :
    F.recover ht p x = (F.kernelEquiv (ray p) x).val := rfl

theorem recover_natural (ht : F.D ⊤ = F.U ⊤) {p q : P} (h : p ≤ q)
    (x : F.windows.Fiber (ray p)) :
    F.recover ht q (F.windows.arrow (ray_mono h) x) = F.arrow h (F.recover ht p x) := by
  exact congrArg Subtype.val (LinearMap.congr_fun (F.kernelEquiv_natural (ray_mono h)) x).symm

theorem recover_inclusion (ht : F.D ⊤ = F.U ⊤) (z : Window P) (x : F.windows.Fiber z) :
    F.recover ht z.val.1 (F.windows.arrow (le_ray z) x) =
      (F.kernelEquiv z x : F.Fiber z.val.1) := by
  have he := congrArg Subtype.val (LinearMap.congr_fun (F.kernelEquiv_natural (le_ray z)) x).symm
  refine he.trans ?_
  change F.arrow (le_refl z.val.1) (F.kernelEquiv z x) = _
  rw [F.arrow_refl, LinearMap.id_apply]

end Presentation

/-- Naturality in the product order on the ordered-pair poset. -/
structure WindowMap (F : Presentation K E P) (G : Presentation K E' P) where
  atWindow : ∀ z, F.windows.Fiber z →ₗ[K] G.windows.Fiber z
  commutes : ∀ {z w} (h : z ≤ w) (x : F.windows.Fiber z),
    atWindow w (F.windows.arrow h x) = G.windows.arrow h (atWindow z x)

namespace WindowMap

variable {F : Presentation K E P} {G : Presentation K E' P}
    (η : WindowMap F G) (hF : F.D ⊤ = F.U ⊤) (hG : G.D ⊤ = G.U ⊤)

/-- Transport along recovery at the new top. -/
noncomputable def atGrade (p : P) : F.Fiber p →ₗ[K] G.Fiber p :=
  (G.recover hG p).toLinearMap.comp
    ((η.atWindow (ray p)).comp (F.recover hF p).symm.toLinearMap)

theorem atGrade_recover (p : P) (x : F.windows.Fiber (ray p)) :
    η.atGrade hF hG p (F.recover hF p x) = G.recover hG p (η.atWindow (ray p) x) := by
  simp only [atGrade, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem atGrade_natural {p q : P} (h : p ≤ q) (x : F.Fiber p) :
    η.atGrade hF hG q (F.arrow h x) = G.arrow h (η.atGrade hF hG p x) := by
  obtain ⟨x, rfl⟩ := (F.recover hF p).surjective x
  rw [← F.recover_natural hF, η.atGrade_recover, η.atGrade_recover, η.commutes,
    G.recover_natural]

/-- The map at every finite target agrees with the restriction of the
recovered map. No hypothesis about choices of bases is needed. -/
theorem atGrade_kernel (z : Window P) (x : F.windows.Fiber z) :
    η.atGrade hF hG z.val.1 (F.kernelEquiv z x) =
      (G.kernelEquiv z (η.atWindow z x) : G.Fiber z.val.1) := by
  rw [← F.recover_inclusion hF, η.atGrade_recover, η.commutes, G.recover_inclusion]

variable {H : Presentation K E'' P} (θ : WindowMap G H) (hH : H.D ⊤ = H.U ⊤)

/-- Transport exactness along the recovered isomorphisms. -/
theorem exact_at_grade (he : ∀ z, Function.Exact (η.atWindow z) (θ.atWindow z)) (p : P) :
    Function.Exact (η.atGrade hF hG p) (θ.atGrade hG hH p) := by
  intro y
  obtain ⟨y, rfl⟩ := (G.recover hG p).surjective y
  rw [θ.atGrade_recover, map_eq_zero_iff _ (H.recover hH p).injective, he]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨F.recover hF p x, η.atGrade_recover hF hG p x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (F.recover hF p).surjective x
    rw [η.atGrade_recover] at hx
    exact ⟨x, (G.recover hG p).injective hx⟩

/-- Every cycle lying in a structure-map kernel lifts inside that kernel. -/
theorem lift_kernel (he : ∀ z, Function.Exact (η.atWindow z) (θ.atWindow z))
    {p q : P} (h : p ≤ q) (y : G.Fiber p) (hy : G.arrow h y = 0)
    (hc : θ.atGrade hG hH p y = 0) :
    ∃ x, F.arrow h x = 0 ∧ η.atGrade hF hG p x = y := by
  let z : Window P := ⟨(p, q), h⟩
  obtain ⟨w, hw⟩ := (G.kernelEquiv z).surjective ⟨y, hy⟩
  have hw' : (G.kernelEquiv z w : G.Fiber p) = y := congrArg Subtype.val hw
  have hθ : θ.atWindow z w = 0 := by
    apply (H.kernelEquiv z).injective
    rw [map_zero]
    apply Subtype.ext
    rw [← θ.atGrade_kernel hG hH, hw']
    exact hc
  obtain ⟨v, hv⟩ := (he z w).mp hθ
  refine ⟨(F.kernelEquiv z v).val, (F.kernelEquiv z v).property, ?_⟩
  exact (η.atGrade_kernel hF hG z v).trans (by rw [hv]; exact hw')

end WindowMap

#print axioms Presentation.recover
#print axioms Presentation.recover_natural
#print axioms Presentation.recover_inclusion
#print axioms WindowMap.atGrade_natural
#print axioms WindowMap.atGrade_kernel
#print axioms WindowMap.exact_at_grade
#print axioms WindowMap.lift_kernel

end TensorTDA.Cubic
