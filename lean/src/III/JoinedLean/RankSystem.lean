import OneStep
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Projecting a system and restricting its main variable

The restrictions use an ambient map T. For the corner eRf, take T(x) = exf.
This leaves zero or dependent columns in the matrix. In particular the
domain stays fixed, even for coincident or zero summands.
-/

set_option autoImplicit false
noncomputable section
open Module PTG08
open LinearMap (ker range)

namespace PTG.Joined

variable {K V U Z M : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup Z] [Module K Z] [AddCommGroup M] [Module K M]

/-- Dimension of the image. -/
def rk {K V M : Type*} [Field K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid M] [Module K M] (f : V →ₗ[K] M) : ℕ := finrank K (range f)

/-- Conversion to an actual matrix in any pair of ambient bases. -/
theorem matrix_rank {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (b : Basis ι K V) (c : Basis κ K M) (f : V →ₗ[K] M) :
    (LinearMap.toMatrix b c f).rank = rk f := by
  rw [Matrix.rank_eq_finrank_range_toLin _ c b, Matrix.toLin_toMatrix]
  rfl

/-- Main coordinates admitted by the full system, with arbitrary witnesses. -/
def projected (D : V × Z →ₗ[K] M) : Submodule K V :=
  (ker D).map (LinearMap.fst K V Z)

theorem mem_projected (D : V × Z →ₗ[K] M) (x : V) :
    x ∈ projected D ↔ ∃ z, D (x,z) = 0 := by
  constructor
  · rintro ⟨⟨u,z⟩,hz,hu⟩
    change u = x at hu
    subst u
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨(x,z),hz,rfl⟩

/-- Projection eliminates the witness columns by a single rank difference. -/
theorem projected_count [FiniteDimensional K V] [FiniteDimensional K Z]
    (D : V × Z →ₗ[K] M) :
    rk D + finrank K (projected D) =
      finrank K V + rk (D.comp (LinearMap.inr K V Z)) := by
  let i := LinearMap.inr K V Z
  have hi : Function.Injective i := LinearMap.inr_injective
  have h := ((LinearMap.fst K V Z).domRestrict (ker D)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq (ker D),
    LinearMap.ker_domRestrict, Submodule.map_comap_subtype, LinearMap.ker_fst,
    inf_comm, ← Submodule.map_comap_eq, ← LinearMap.ker_comp,
    ← (Submodule.equivMapOfInjective i hi (ker (D.comp i))).finrank_eq] at h
  have hd := D.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hd
  have ha := (D.comp i).finrank_range_add_finrank_ker
  unfold i at h ha
  unfold rk projected
  omega

/-- Rank-nullity for a preimage, without surjectivity of the ambient map. -/
theorem comap_count [FiniteDimensional K V] (T : V →ₗ[K] U) (p : Submodule K U) :
    finrank K (p.comap T) =
      finrank K (range T ⊓ p : Submodule K U) + finrank K (ker T) := by
  have h := (T.domRestrict (p.comap T)).finrank_range_add_finrank_ker
  have hs : ker T ≤ p.comap T := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq,
    ← Submodule.finrank_map_subtype_eq (p.comap T), LinearMap.ker_domRestrict,
    Submodule.map_comap_subtype, inf_eq_right.mpr hs] at h
  exact h.symm

/-- Once the nullities of the same ambient parameterization have been
cancelled, this also applies to a genuine coordinate inclusion. -/
theorem rank_identity [FiniteDimensional K V] [FiniteDimensional K Z]
    (T : V →ₗ[K] U) (L : U →ₗ[K] M) {N : Type*} [AddCommGroup N] [Module K N]
    (D : U × Z →ₗ[K] N) :
    (rk (D.comp (T.prodMap LinearMap.id)) : ℤ) - rk (D.comp (LinearMap.inr K U Z)) -
      rk (L.comp T) =
    (finrank K (range T ⊓ ker L : Submodule K U) : ℤ) -
      finrank K (range T ⊓ projected D : Submodule K U) := by
  have hp : projected (D.comp (T.prodMap LinearMap.id)) = (projected D).comap T := by
    ext x
    rw [mem_projected, Submodule.mem_comap, mem_projected]
    rfl
  have hz : (T.prodMap (LinearMap.id : Z →ₗ[K] Z)).comp (LinearMap.inr K V Z) =
      LinearMap.inr K U Z := by
    ext z <;> simp
  have hs := projected_count (D.comp (T.prodMap (LinearMap.id : Z →ₗ[K] Z)))
  rw [hp, comap_count, LinearMap.comp_assoc, hz] at hs
  have hl := (L.comp T).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, comap_count] at hl
  unfold rk at hs ⊢
  omega

/-- Ranks of simultaneous independent systems add. -/
theorem rk_prodMap [FiniteDimensional K V] [FiniteDimensional K Z]
    (f : V →ₗ[K] U) (g : Z →ₗ[K] M) :
    rk (f.prodMap g) = rk f + rk g := by
  let e : (range f).prod (range g) ≃ₗ[K] range f × range g :=
    { toFun := fun x ↦ (⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
      invFun := fun x ↦ ⟨(x.1.1,x.2.1),x.1.2,x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  unfold rk
  rw [LinearMap.range_prodMap, e.finrank_eq, Module.finrank_prod]

section Corners
variable {A R : Type*} [Ring A] [Algebra K A] [Ring R] [Algebra K R]

/-- Idempotent corners are the fixed points of x ↦ exf. -/
theorem corner_fixed {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (x : A) : x ∈ corner K e f ↔ e * x * f = x := by
  rw [mem_corner]
  constructor
  · rintro ⟨z,rfl⟩
    rw [← mul_assoc, ← mul_assoc, he.eq, mul_assoc, hf.eq]
  · exact fun h ↦ ⟨x,h⟩

theorem corner_comap (j : A →ₐ[K] R) (hj : Function.Injective j)
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (corner K (j e) (j f)).comap j.toLinearMap = corner K e f := by
  ext x
  rw [Submodule.mem_comap, corner_fixed (he.map j) (hf.map j), corner_fixed he hf]
  change j e * j x * j f = j x ↔ _
  rw [← map_mul, ← map_mul, hj.eq_iff]

/-- Restrict only the tested element, keeping every auxiliary column. -/
def cutD (D : R × Z →ₗ[K] M) (e f : R) : R × Z →ₗ[K] M :=
  D.comp ((LinearMap.mulLeftRight K (e,f)).prodMap LinearMap.id)

def cutL (L : R →ₗ[K] U) (e f : R) : R →ₗ[K] U :=
  L.comp (LinearMap.mulLeftRight K (e,f))

/-- Exact rank identity for the corner. The right side of the formula can
be evaluated without a basis of A, the radical, or any quotient. -/
theorem corner_rank [FiniteDimensional K R] [FiniteDimensional K Z]
    (L : R →ₗ[K] U) (D : R × Z →ₗ[K] M)
    (j : A →ₐ[K] R) (hj : Function.Injective j)
    (hL : range j.toLinearMap = ker L) (hD : projected D = (rad K A).map j.toLinearMap)
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    measured K e f =
      (rk (cutD D (j e) (j f)) : ℤ) - rk (D.comp (LinearMap.inr K R Z)) -
        rk (cutL L (j e) (j f)) := by
  rw [cutD, cutL, rank_identity]
  have hc := corner_comap j hj he hf
  change _ = (finrank K (corner K (j e) (j f) ⊓ ker L : Submodule K R) : ℤ) -
    finrank K (corner K (j e) (j f) ⊓ projected D : Submodule K R)
  rw [← hL, hD, inf_comm _ (range _), ← Submodule.map_comap_eq, hc,
    inf_comm _ (Submodule.map _ _), Submodule.map_inf_eq_map_inf_comap, hc, inf_comm (rad K A),
    ← (Submodule.equivMapOfInjective j.toLinearMap hj (corner K e f)).finrank_eq,
    ← (Submodule.equivMapOfInjective j.toLinearMap hj (corner K e f ⊓ rad K A)).finrank_eq]
  rfl

end Corners

#print axioms matrix_rank
#print axioms projected_count
#print axioms rank_identity
#print axioms rk_prodMap
#print axioms corner_rank

end PTG.Joined
