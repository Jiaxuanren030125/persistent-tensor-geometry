import Coordinates

/-!
# Structure-map kernels from a presentation in a common ambient space

For two increasing families `D ≤ U` the diagram is `U(p)/D(p)`. The preimage
of the kernel at `p ≤ q` is `D(q) ⊓ U(p)`. The difference between the lifted
kernel and the kernel itself is precisely `D(p)`.
-/

namespace TensorTDA.Cubic

open Module

/-- A quotient of nested filtrations. The ambient space may have any dimension. -/
structure Presentation (K E P : Type*) [Field K] [AddCommGroup E] [Module K E]
    [PartialOrder P] where
  U : P → Submodule K E
  D : P → Submodule K E
  up : Monotone U
  rel : Monotone D
  sub : ∀ p, D p ≤ U p

namespace Presentation

variable {K E P : Type*} [Field K] [AddCommGroup E] [Module K E] [PartialOrder P]
    (F : Presentation K E P) {p q r s : P}

abbrev relations (p : P) : Submodule K (F.U p) := (F.D p).comap (F.U p).subtype

abbrev Fiber (p : P) := F.U p ⧸ F.relations p

abbrev project (p : P) : F.U p →ₗ[K] F.Fiber p := (F.relations p).mkQ

theorem project_zero_iff (p : P) (x : F.U p) :
    F.project p x = 0 ↔ (x : E) ∈ F.D p :=
  Submodule.Quotient.mk_eq_zero (F.relations p)

theorem project_surjective (p : P) : Function.Surjective (F.project p) :=
  Submodule.mkQ_surjective _

/-- A structure map induced by the inclusion of active generator spaces. -/
def arrow (h : p ≤ q) : F.Fiber p →ₗ[K] F.Fiber q :=
  (F.relations p).mapQ (F.relations q) (Submodule.inclusion (F.up h))
    (fun _ hx => F.rel h hx)

theorem arrow_project (h : p ≤ q) (x : F.U p) :
    F.arrow h (F.project p x) = F.project q (Submodule.inclusion (F.up h) x) :=
  rfl

theorem arrow_refl (p : P) : F.arrow (le_refl p) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := F.project_surjective p x
  rfl

theorem arrow_comp (h : p ≤ q) (g : q ≤ r) :
    (F.arrow g).comp (F.arrow h) = F.arrow (h.trans g) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := F.project_surjective p x
  rfl

/-- Before quotienting by the source relations. -/
def Lift (p q : P) : Submodule K E := F.D q ⊓ F.U p

theorem lift_mono (hp : p ≤ r) (hq : q ≤ s) : F.Lift p q ≤ F.Lift r s :=
  inf_le_inf (F.rel hq) (F.up hp)

theorem rel_le_lift (h : p ≤ q) : F.D p ≤ F.Lift p q :=
  le_inf (F.rel h) (F.sub p)

abbrev Kernel (h : p ≤ q) := LinearMap.ker (F.arrow h)

/-- The canonical map from the lifted intersection to the actual kernel. -/
def descend (h : p ≤ q) : F.Lift p q →ₗ[K] F.Kernel h :=
  LinearMap.codRestrict _
    ((F.project p).comp (Submodule.inclusion (show F.Lift p q ≤ F.U p from inf_le_right)))
    (by
      intro x
      rw [LinearMap.mem_ker, LinearMap.comp_apply, F.arrow_project, F.project_zero_iff]
      exact x.property.1)

theorem descend_coe (h : p ≤ q) (x : F.Lift p q) :
    (F.descend h x : F.Fiber p) = F.project p ⟨x.val, x.property.2⟩ :=
  rfl

theorem descend_surjective (h : p ≤ q) : Function.Surjective (F.descend h) := by
  intro y
  obtain ⟨x, hx⟩ := F.project_surjective p y.val
  have h0 := y.property
  rw [LinearMap.mem_ker, ← hx, F.arrow_project, F.project_zero_iff] at h0
  exact ⟨⟨x.val, h0, x.property⟩, Subtype.ext hx⟩

theorem descend_zero_iff (h : p ≤ q) (x : F.Lift p q) :
    F.descend h x = 0 ↔ x.val ∈ F.D p := by
  rw [← Subtype.val_inj, F.descend_coe]
  exact F.project_zero_iff p _

/-- Objectwise short exact sequence with the full source relation space. -/
theorem lift_short_exact (h : p ≤ q) :
    Function.Injective (Submodule.inclusion (F.rel_le_lift h)) ∧
    Function.Exact (Submodule.inclusion (F.rel_le_lift h)) (F.descend h) ∧
    Function.Surjective (F.descend h) := by
  refine ⟨Submodule.inclusion_injective _, ?_, F.descend_surjective h⟩
  intro x
  rw [F.descend_zero_iff]
  exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

/-- Passing to kernels along any commutative comparison of ordered pairs. -/
def kernelMap (h : p ≤ q) (g : r ≤ s) (hp : p ≤ r) (hq : q ≤ s) :
    F.Kernel h →ₗ[K] F.Kernel g :=
  (F.arrow hp).restrict (by
    intro x hx
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, F.arrow_comp,
      ← F.arrow_comp h hq, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero])

theorem descend_natural (h : p ≤ q) (g : r ≤ s) (hp : p ≤ r) (hq : q ≤ s) :
    (F.kernelMap h g hp hq).comp (F.descend h) =
      (F.descend g).comp (Submodule.inclusion (F.lift_mono hp hq)) := by
  apply LinearMap.ext
  intro x
  rfl

theorem inclusion_natural (h : p ≤ q) (g : r ≤ s) (hp : p ≤ r) (hq : q ≤ s) :
    (Submodule.inclusion (F.lift_mono hp hq)).comp (Submodule.inclusion (F.rel_le_lift h)) =
      (Submodule.inclusion (F.rel_le_lift g)).comp (Submodule.inclusion (F.rel hp)) := by
  apply LinearMap.ext
  intro x
  rfl

/-- The dimension lost by quotienting is the source relation dimension. -/
theorem kernel_count [FiniteDimensional K E] (h : p ≤ q) :
    finrank K (F.Kernel h) + finrank K (F.D p) = finrank K (F.Lift p q) := by
  obtain ⟨hin, he, hsur⟩ := F.lift_short_exact h
  have ht := (F.descend h).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, he.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hin] at ht
  exact ht

/-- When no relation is present by `p`, lifting introduces no kernel. -/
noncomputable def noRelationsEquiv (h : p ≤ q) (hp : F.D p = ⊥) :
    F.Lift p q ≃ₗ[K] F.Kernel h :=
  LinearEquiv.ofBijective (F.descend h) ⟨by
    intro x y hxy
    have hx : F.descend h (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hx' := (F.descend_zero_iff h (x - y)).mp hx
    rw [hp, Submodule.mem_bot] at hx'
    exact sub_eq_zero.mp (Subtype.ext hx'), F.descend_surjective h⟩

end Presentation

#print axioms Presentation.arrow_comp
#print axioms Presentation.lift_short_exact
#print axioms Presentation.descend_natural
#print axioms Presentation.inclusion_natural
#print axioms Presentation.kernel_count
#print axioms Presentation.noRelationsEquiv

end TensorTDA.Cubic
