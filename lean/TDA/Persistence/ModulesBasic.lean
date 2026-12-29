import TDA.Persistence.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# The persistence module of a family of upsets

The ambient coordinate space records summand labels. At grade p, a vector
can be nonzero in coordinate i exactly when p belongs to the i-th upset.
Every structure map is the inclusion of these coordinate subspaces.
-/
namespace TDA
noncomputable section

universe u

variable {I J : Type} (𝕜 : Type u) [Field 𝕜]

/-- The fiber of a sum of upset indicators, in common coordinates. -/
def Fiber (U : I → Upset) (p : Plane) : Submodule 𝕜 (I → 𝕜) where
  carrier := {x | ∀ i, p ∉ U i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    exact (Pi.add_apply x y i).trans (by rw [hx i hi, hy i hi, add_zero])
  smul_mem' := by
    intro c x hx i hi
    exact (Pi.smul_apply c x i).trans (by rw [hx i hi, smul_zero])

/-- A vector belongs to the fiber precisely when each inactive coordinate vanishes. -/
theorem mem_fiber (U : I → Upset) (p : Plane) (x : I → 𝕜) :
    x ∈ Fiber 𝕜 U p ↔ ∀ i, p ∉ U i → x i = 0 := Iff.rfl

/-- Moving upward in the plane preserves every active coordinate. -/
theorem fiber_mono (U : I → Upset) {p q : Plane} (h : p ≤ q) :
    Fiber 𝕜 U p ≤ Fiber 𝕜 U q :=
  fun _ hx i hi => hx i (fun hp => hi ((U i).upper h hp))

/-- Structure map on comparable grades. -/
def fiberMap (U : I → Upset) {p q : Plane} (h : p ≤ q) :
    Fiber 𝕜 U p →ₗ[𝕜] Fiber 𝕜 U q :=
  Submodule.inclusion (fiber_mono 𝕜 U h)

/-- The structure map leaves the underlying coordinate vector unchanged. -/
@[simp] theorem fiberMap_val (U : I → Upset) {p q : Plane} (h : p ≤ q)
    (x : Fiber 𝕜 U p) : (fiberMap 𝕜 U h x).val = x.val := rfl

/-- The structure map from a grade to itself is the identity. -/
theorem fiberMap_id (U : I → Upset) (p : Plane) :
    fiberMap 𝕜 U (le_refl p) = LinearMap.id := rfl

/-- Structure maps compose along chains of comparable grades. -/
theorem fiberMap_comp (U : I → Upset) {p q r : Plane} (h : p ≤ q) (k : q ≤ r) :
    (fiberMap 𝕜 U k).comp (fiberMap 𝕜 U h) = fiberMap 𝕜 U (h.trans k) := rfl

/-- Every fiber of a finite family of indicators is finite-dimensional. -/
theorem fiber_finiteDimensional [Finite I] (U : I → Upset) (p : Plane) :
    FiniteDimensional 𝕜 (Fiber 𝕜 U p) := by infer_instance

/-- The number of labels bounds the dimension of each fiber. -/
theorem fiber_finrank_le [Fintype I] (U : I → Upset) (p : Plane) :
    Module.finrank 𝕜 (Fiber 𝕜 U p) ≤ Fintype.card I := by
  simpa only [Module.finrank_pi] using (Fiber 𝕜 U p).finrank_le

/-- Naturality is stated after injection into the target ambient space. -/
structure Natural (U : I → Upset) (V : J → Upset) (t : ℝ) where
  /-- The linear map from the fiber at `p` to the target fiber at `shift p t`. -/
  app : ∀ p, Fiber 𝕜 U p →ₗ[𝕜] Fiber 𝕜 V (shift p t)
  /-- The two routes around each naturality square give the same ambient vector. -/
  comm : ∀ {p q} (h : p ≤ q) (x : Fiber 𝕜 U p),
    (app q (fiberMap 𝕜 U h x)).val = (app p x).val

/-- An equivalent form of the commutative square with both structure maps visible. -/
theorem Natural.naturality {U : I → Upset} {V : J → Upset} {t : ℝ}
    (f : Natural 𝕜 U V t) {p q : Plane} (h : p ≤ q) :
    (f.app q).comp (fiberMap 𝕜 U h) =
      (fiberMap 𝕜 V (shift_mono h t)).comp (f.app p) :=
  LinearMap.ext fun x => Subtype.ext (f.comm h x)

/-- At a nonnegative scale both composites must agree with the structure
maps from p to p + (2t,2t). Here inclusion preserves the ambient vector. -/
def GradeInterleaved (U : I → Upset) (V : J → Upset) (t : ℝ) : Prop :=
  ∃ (f : Natural 𝕜 U V t) (g : Natural 𝕜 V U t),
    (∀ p x, (g.app (shift p t) (f.app p x)).val = x.val) ∧
    (∀ p y, (f.app (shift p t) (g.app p y)).val = y.val)

/-- At nonnegative `t`, the vector equations express equality with the shift-`2t` maps. -/
theorem grade_iff_composites (U : I → Upset) (V : J → Upset) {t : ℝ} (ht : 0 ≤ t) :
    GradeInterleaved 𝕜 U V t ↔
      ∃ (f : Natural 𝕜 U V t) (g : Natural 𝕜 V U t),
        (∀ p, (g.app (shift p t)).comp (f.app p) =
          fiberMap 𝕜 U ((le_shift p ht).trans (le_shift _ ht))) ∧
        (∀ p, (f.app (shift p t)).comp (g.app p) =
          fiberMap 𝕜 V ((le_shift p ht).trans (le_shift _ ht))) := by
  constructor
  · rintro ⟨f, g, h, k⟩
    exact ⟨f, g, fun p => LinearMap.ext (fun x => Subtype.ext (h p x)),
      fun p => LinearMap.ext (fun y => Subtype.ext (k p y))⟩
  · rintro ⟨f, g, h, k⟩
    exact ⟨f, g, fun p x => congrArg Subtype.val (DFunLike.congr_fun (h p) x),
      fun p y => congrArg Subtype.val (DFunLike.congr_fun (k p) y)⟩

end
end TDA
