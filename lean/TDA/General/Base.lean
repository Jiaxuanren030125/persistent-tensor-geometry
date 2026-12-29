import TDA.Persistence.Erosion
import TDA.Persistence.IndicatorImages

/-!
# Arbitrary diagrams on the ordered real plane

No restrictions on the supports or structure maps occur in these definitions.
For the counterexamples we will identify *every* possible choice of indecomposable
decomposition with the one in the paper.
-/
namespace TDA.General
open Erosion Erosion.Diagram

universe u
variable {𝕜 : Type u} [Field 𝕜]

/-- Unshifted natural linear map. -/
structure Map (X Y : Diagram.{u,u} 𝕜) where
  /-- The linear map between the two fibers at grade `p`. -/
  app : ∀ p, X.obj p →ₗ[𝕜] Y.obj p
  /-- The component maps commute with every structure map. -/
  comm : ∀ {p q} (h : p ≤ q) (x : X.obj p), app q (X.map h x) = Y.map h (app p x)

/-- A specified retract exhibits X as a direct summand of M. -/
structure Split (X M : Diagram.{u,u} 𝕜) where
  /-- The inclusion of the chosen summand into the ambient diagram. -/
  inc : Map X M
  /-- The retraction from the ambient diagram to the chosen summand. -/
  proj : Map M X
  /-- Projection after inclusion fixes every vector of the summand. -/
  leftInv : ∀ p x, proj.app p (inc.app p x) = x

/-- Nonzero with only trivial idempotent endomorphisms. -/
def Indecomp (X : Diagram.{u,u} 𝕜) : Prop :=
  (∃ p, ∃ x : X.obj p, x ≠ 0) ∧
    ∀ f : Map X X, (∀ p x, f.app p (f.app p x) = f.app p x) →
      (∀ p x, f.app p x = 0) ∨ (∀ p x, f.app p x = x)

/-- Indexed summands, including multiplicities. No prior finiteness of J. -/
def Barcode {J : Type} (M : Diagram.{u,u} 𝕜) (X : J → Diagram.{u,u} 𝕜) : Prop :=
  (∀ j, Indecomp (X j)) ∧ Iso M (sum X)

/-- Every fiber is a finite-dimensional vector space over the given field. -/
def PFD (M : Diagram.{u,u} 𝕜) : Prop :=
  ∀ p, FiniteDimensional 𝕜 (M.obj p)

/-- Fiber dimensions attained by indecomposable direct summands, measured by `finrank`. -/
def ranks (M : Diagram.{u,u} 𝕜) : Set ℕ :=
  {n | ∃ X : Diagram.{u,u} 𝕜, Indecomp X ∧ Nonempty (Split X M) ∧
    ∃ p, Module.finrank 𝕜 (X.obj p) = n}

/-- Shifted morphism between arbitrary planar persistence modules. -/
structure ShiftMap (X Y : Diagram.{u,u} 𝕜) (t : ℝ) where
  /-- The linear map from the source at `p` to the target at `shift p t`. -/
  app : ∀ p, X.obj p →ₗ[𝕜] Y.obj (shift p t)
  /-- The component maps commute with the source and shifted target structure maps. -/
  comm : ∀ {p q} (h : p ≤ q) (x : X.obj p),
    app q (X.map h x) = Y.map (shift_mono h t) (app p x)

/-- Two maps of shift `t` whose composites are the structure maps of shift `2t`. -/
def Interleaving (M N : Diagram.{u,u} 𝕜) {t : ℝ} (ht : 0 ≤ t) : Prop :=
  ∃ (f : ShiftMap M N t) (g : ShiftMap N M t),
    (∀ p x, g.app (shift p t) (f.app p x) = M.map ((le_shift p ht).trans (le_shift _ ht)) x) ∧
    (∀ p y, f.app (shift p t) (g.app p y) = N.map ((le_shift p ht).trans (le_shift _ ht)) y)

/-- For upset families, diagram interleavings agree with the fiberwise equations. -/
theorem interleaving_family_iff (𝕜 : Type u) [Field 𝕜] {I J : Type}
    (U : I → Upset) (V : J → Upset) {t : ℝ} (ht : 0 ≤ t) :
    Interleaving (family 𝕜 U) (family 𝕜 V) ht ↔ GradeInterleaved 𝕜 U V t := by
  constructor
  · rintro ⟨f, g, h, k⟩
    exact ⟨⟨f.app, fun a x => congrArg Subtype.val (f.comm a x)⟩,
      ⟨g.app, fun a y => congrArg Subtype.val (g.comm a y)⟩,
      fun p x => congrArg Subtype.val (h p x), fun p y => congrArg Subtype.val (k p y)⟩
  · rintro ⟨f, g, h, k⟩
    exact ⟨⟨f.app, fun a x => Subtype.ext (f.comm a x)⟩,
      ⟨g.app, fun a y => Subtype.ext (g.comm a y)⟩,
      fun p x => Subtype.ext (h p x), fun p y => Subtype.ext (k p y)⟩

end TDA.General
