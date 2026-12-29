import HookProjective
import DiagonalExact

/-!
# Endpoint and augmentation of a recovered resolution

At the last term the quotient is the resolved module itself. Pointwise
surjectivity on the windows implies both ordinary surjectivity and lifting
of all structure-map kernels.
-/

namespace TensorTDA.Cubic

open Module

variable {K E E' P : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [Lattice P]

namespace Hooks

theorem top_eq [OrderTop P] {A : Type*} [Finite A] (K : Type*) [Field K] (u v : A → P) :
    (diagram K u v).D ⊤ = (diagram K u v).U ⊤ :=
  (active_top K _).trans (active_top K _).symm

theorem nonzero_iff {A : Type*} (u v : A → P) (i : A) :
    (∃ p, i ∈ live u v p) ↔ ¬ v i ≤ u i := by
  constructor
  · rintro ⟨p, hp⟩ hv
    exact ((mem_live u v p i).mp hp).2 (hv.trans hp.1)
  · intro hv
    exact ⟨u i, (mem_live u v _ i).mpr ⟨le_rfl, hv⟩⟩

end Hooks

namespace WindowMap

variable [OrderTop P] {F : Presentation K E P} {G : Presentation K E' P}
  (η : WindowMap F G) (hF : F.D ⊤ = F.U ⊤) (hG : G.D ⊤ = G.U ⊤)

/-- The recovered maps, as a single natural transformation. -/
noncomputable def recover : Morphism F G where
  linear := η.atGrade hF hG
  natural := η.atGrade_natural hF hG

theorem recover_surjective (hs : ∀ z, Function.Surjective (η.atWindow z)) (p : P) :
    Function.Surjective (η.atGrade hF hG p) := by
  intro y
  obtain ⟨w, rfl⟩ := (G.recover hG p).surjective y
  obtain ⟨x, rfl⟩ := hs (ray p) w
  exact ⟨F.recover hF p x, η.atGrade_recover hF hG p x⟩

theorem recover_lifts (hs : ∀ z, Function.Surjective (η.atWindow z)) :
    (η.recover hF hG).LiftsKernels := by
  intro p q h y hy
  let z : Window P := ⟨(p, q), h⟩
  obtain ⟨w, hw⟩ := (G.kernelEquiv z).surjective ⟨y, hy⟩
  obtain ⟨v, rfl⟩ := hs z w
  exact ⟨(F.kernelEquiv z v).val, (F.kernelEquiv z v).property,
    (η.atGrade_kernel hF hG z v).trans (congrArg Subtype.val hw)⟩

theorem rank_terminal [FiniteDimensional K E] [FiniteDimensional K E']
    (hs : ∀ z, Function.Surjective (η.atWindow z)) {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (F.arrow h)) =
      finrank K (LinearMap.range (η.syzygy hF hG h)) +
      finrank K (LinearMap.range (G.arrow h)) := by
  let g : G.Fiber p →ₗ[K] G.Fiber p := 0
  have he : Function.Exact (η.atGrade hF hG p) g := by
    intro y
    exact ⟨fun _ => η.recover_surjective hF hG hs p y, fun _ => rfl⟩
  have hb : ∀ y ∈ g.ker, G.arrow h y ∈ (⊤ : Submodule K (G.Fiber q)) :=
    fun _ _ => Submodule.mem_top
  have heq := (rank_add_iff_lift _ g he (F.arrow h) (G.arrow h) _ _
    (η.preserves_ker hF hG h) hb (by
      intro x hx
      rw [← η.atGrade_natural hF hG, hx, map_zero])).mpr
        (fun y hy _ => η.recover_lifts hF hG hs h y hy)
  have htop : g.ker = ⊤ := LinearMap.ker_zero
  have h₁ : finrank K (g.ker ⊓ (G.arrow h).ker : Submodule K (G.Fiber p)) =
      finrank K (G.arrow h).ker := by rw [htop, top_inf_eq]
  have h₂ : finrank K g.ker = finrank K (G.Fiber p) := by rw [htop, finrank_top]
  have h₃ := restrict_count (G.arrow h) _ _ hb
  rw [h₁, h₂] at h₃
  have hr := Nat.add_right_cancel (h₃.trans (G.arrow h).finrank_range_add_finrank_ker.symm)
  rw [hr] at heq
  exact heq

end WindowMap

#print axioms Hooks.top_eq
#print axioms Hooks.nonzero_iff
#print axioms WindowMap.recover
#print axioms WindowMap.recover_surjective
#print axioms WindowMap.recover_lifts
#print axioms WindowMap.rank_terminal

end TensorTDA.Cubic
