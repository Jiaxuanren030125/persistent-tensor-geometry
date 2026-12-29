import TDA.Persistence.IndicatorSummands
import Mathlib.LinearAlgebra.Projection

/-!
# Primitive projections and genuine indecomposable images

A natural endomorphism of a projection image extends by zero on the
complement. Conversely every subprojection restricts to the image.
These two operations identify primitivity with the absence of a
nontrivial idempotent of the nonzero image module. This equivalence
does not require incomparability of the supports.
-/

namespace TDA.Summand
noncomputable section
universe u

variable {I J : Type} {𝕜 : Type u} [Field 𝕜] {U : I → Upset}

/-- Indecomposability of the actual image, quantified over endomorphisms
of its own grade spaces and their inclusion maps. -/
def ImageIndecomposable (f : Natural 𝕜 U U 0) : Prop :=
  (∃ p, ∃ x : image f p, x.val ≠ 0) ∧
  ∀ u : ∀ p, image f p →ₗ[𝕜] image f p,
    (∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : image f p),
      (u q (Submodule.inclusion (image_mono f h) x)).val = (u p x).val) →
    (∀ p x, u p (u p x) = u p x) →
    (∀ p x, u p x = 0) ∨ (∀ p x, u p x = x)

private def atGrade (f : Natural 𝕜 U U 0) (p : Plane) :
    Fiber 𝕜 U p →ₗ[𝕜] Fiber 𝕜 U p :=
  (fiberMap 𝕜 U (shift_zero p).le).comp (f.app p)

private theorem comp_iff (f g h : Natural 𝕜 U U 0) :
    (∀ p x, (f.app (shift p 0) (g.app p x)).val = (h.app p x).val) ↔
      ∀ p x, atGrade f p (atGrade g p x) = atGrade h p x := by
  constructor
  · intro k p x
    exact Subtype.ext ((f.comm (shift_zero p).le (g.app p x)).trans (k p x))
  · intro k p x
    exact (f.comm (shift_zero p).le (g.app p x)).symm.trans
      (congrArg (fun z : Fiber 𝕜 U p => z.val) (k p x))

/-- Projection of the ambient fiber onto the image fiber. -/
def project (f : Natural 𝕜 U U 0) (p : Plane) :
    Fiber 𝕜 U p →ₗ[𝕜] image f p :=
  ((Fiber 𝕜 U (shift p 0)).subtype.comp (f.app p)).rangeRestrict

/-- Inclusion of the image fiber into the ambient fiber. -/
def includeImage (f : Natural 𝕜 U U 0) (p : Plane) :
    image f p →ₗ[𝕜] Fiber 𝕜 U p :=
  Submodule.inclusion (by
    rintro _ ⟨x, rfl⟩
    exact (atGrade f p x).property)

variable {f : Natural 𝕜 U U 0}

/-- A natural idempotent is a retraction onto its image. -/
theorem Projection.retract (hf : Projection f) (p : Plane) (x : image f p) :
    project f p (includeImage f p x) = x := by
  obtain ⟨_, y, rfl⟩ := x
  exact Subtype.ext (congrArg (fun z : Fiber 𝕜 U p => z.val) ((comp_iff f f f).mp hf p y))

private theorem nonzero_iff :
    (∃ p, ∃ x : image f p, x.val ≠ 0) ↔ (∃ p x, (f.app p x).val ≠ 0) := by
  constructor
  · rintro ⟨p, ⟨_, y, rfl⟩, h⟩
    exact ⟨p, y, h⟩
  · rintro ⟨p, x, h⟩
    exact ⟨p, project f p x, h⟩

/-- Restriction of a subprojection to the image detects its triviality. -/
theorem ImageIndecomposable.primitive (h : ImageIndecomposable f) (hf : Projection f) :
    Primitive f := by
  refine ⟨hf, nonzero_iff.mp h.1, ?_⟩
  intro g hg hfg hgf
  have gg := (comp_iff g g g).mp hg
  have fg := (comp_iff f g g).mp hfg
  have gf := (comp_iff g f g).mp hgf
  let u (p : Plane) : image f p →ₗ[𝕜] image f p :=
    (project f p).comp ((atGrade g p).comp (includeImage f p))
  have hu (p : Plane) (x : image f p) :
      includeImage f p (u p x) = atGrade g p (includeImage f p x) :=
    fg p (includeImage f p x)
  have comm : ∀ ⦃p q : Plane⦄ (k : p ≤ q) (x : image f p),
      (u q (Submodule.inclusion (image_mono f k) x)).val = (u p x).val := by
    intro p q k x
    change (includeImage f q (u q _)).val = (includeImage f p (u p x)).val
    rw [hu, hu]
    exact g.comm k (includeImage f p x)
  have idem : ∀ p x, u p (u p x) = u p x := by
    intro p x
    apply Subtype.ext
    change (includeImage f p (u p (u p x))).val = (includeImage f p (u p x)).val
    rw [hu, hu, gg]
  have lift (p : Plane) (x : Fiber 𝕜 U p) : (u p (project f p x)).val = (g.app p x).val :=
    congrArg Subtype.val ((hu p (project f p x)).trans (gf p x))
  rcases h.2 u comm idem with hz | ho
  · left
    intro p x
    rw [← lift, hz]
    rfl
  · right
    intro p x
    rw [← lift, ho]
    rfl

/-- Extend an idempotent of the image by zero on the complementary
summand. The extension is a subprojection of the original idempotent. -/
theorem Primitive.image_indecomposable (h : Primitive f) : ImageIndecomposable f := by
  refine ⟨nonzero_iff.mpr h.2.1, ?_⟩
  intro u comm idem
  let g : Natural 𝕜 U U 0 :=
    { app := fun p => (fiberMap 𝕜 U (shift_zero p).ge).comp
        ((includeImage f p).comp ((u p).comp (project f p)))
      comm := by
        intro p q k x
        change (u q (project f q (fiberMap 𝕜 U k x))).val = (u p (project f p x)).val
        rw [show project f q (fiberMap 𝕜 U k x) =
            Submodule.inclusion (image_mono f k) (project f p x) from Subtype.ext (f.comm k x)]
        exact comm k _ }
  have fg : ∀ p x, atGrade f p (atGrade g p x) = atGrade g p x := by
    intro p x
    change includeImage f p (project f p (includeImage f p (u p (project f p x)))) =
      includeImage f p (u p (project f p x))
    rw [h.1.retract]
  have gf : ∀ p x, atGrade g p (atGrade f p x) = atGrade g p x := by
    intro p x
    change includeImage f p (u p (project f p (includeImage f p (project f p x)))) =
      includeImage f p (u p (project f p x))
    rw [h.1.retract]
  have gg : ∀ p x, atGrade g p (atGrade g p x) = atGrade g p x := by
    intro p x
    change includeImage f p (u p (project f p (includeImage f p (u p (project f p x))))) =
      includeImage f p (u p (project f p x))
    rw [h.1.retract, idem]
  rcases h.2.2 g ((comp_iff g g g).mpr gg) ((comp_iff f g g).mpr fg)
      ((comp_iff g f g).mpr gf) with hz | ho
  · left
    rintro p ⟨_, x, rfl⟩
    exact Subtype.ext (hz p x)
  · right
    rintro p ⟨_, x, rfl⟩
    exact Subtype.ext (ho p x)

/-- A projection is primitive exactly when its image is nonzero and has only
trivial idempotent endomorphisms. -/
theorem primitive_iff_image_indecomposable (hf : Projection f) :
    Primitive f ↔ ImageIndecomposable f :=
  ⟨Primitive.image_indecomposable, fun h => h.primitive hf⟩

/-- The rank parameter with the indecomposability test performed directly
on the projection images is exactly the same set of numbers. -/
theorem ranks_eq_image_ranks (𝕜 : Type u) [Field 𝕜] (U : I → Upset) :
    summandRanks 𝕜 U = {n | ∃ f : Natural 𝕜 U U 0, Projection f ∧ ImageIndecomposable f ∧
      ∃ p, Module.finrank 𝕜 (image f p) = n} := by
  ext n
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg.1, hg.image_indecomposable, h⟩
  · rintro ⟨g, hg, hi, h⟩
    exact ⟨g, hi.primitive hg, h⟩

/-- The images of a complete orthogonal family of projections with
indecomposable nonzero images recover precisely the original summands. -/
theorem recover_images [Fintype I] (hU : Separated U) (P : J → Natural 𝕜 U U 0)
    (hp : ∀ j, Projection (P j)) (hi : ∀ j, ImageIndecomposable (P j))
    (ho : ∀ j k, j ≠ k → ∀ p x, ((P j).app (shift p 0) ((P k).app p x)).val = 0)
    (hs : ∀ p (x : Fiber 𝕜 U p), ∃ s : Finset J, ∑ j ∈ s, ((P j).app p x).val = x.val) :
    ∃ e : J ≃ I, ∀ j, ImageIso (P j) (U (e j)) :=
  Decomposition.recovery (P := P) ⟨fun j => (hi j).primitive (hp j), ho, hs⟩ hU

/-- A submodule at each grade, preserved by every structure map. -/
def Stable (f : Natural 𝕜 U U 0) (A : ∀ p, Submodule 𝕜 (image f p)) : Prop :=
  ∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : image f p), x ∈ A p →
    Submodule.inclusion (image_mono f h) x ∈ A q

/-- The image is nonzero and admits no internal direct sum decomposition
into two nonzero persistence submodules. -/
def Unsplit (f : Natural 𝕜 U U 0) : Prop :=
  (∃ p, ∃ x : image f p, x.val ≠ 0) ∧
  ∀ A B : ∀ p, Submodule 𝕜 (image f p),
    Stable f A → Stable f B → (∀ p, IsCompl (A p) (B p)) →
      (∀ p, A p = ⊥) ∨ (∀ p, B p = ⊥)

/-- Projection onto a stable summand along its stable complement is a
natural idempotent. -/
theorem ImageIndecomposable.unsplit (h : ImageIndecomposable f) : Unsplit f := by
  refine ⟨h.1, ?_⟩
  intro A B hA hB hc
  let u (p : Plane) := (A p).projection (B p) (hc p)
  have comm : ∀ ⦃p q : Plane⦄ (k : p ≤ q) (x : image f p),
      (u q (Submodule.inclusion (image_mono f k) x)).val = (u p x).val := by
    intro p q k z
    obtain ⟨x, y, hxy, _⟩ := Submodule.existsUnique_add_of_isCompl (hc p) z
    unfold u
    rw [← hxy, map_add, map_add, map_add,
      Submodule.projection_apply_of_mem_left (hc q) (hA k _ x.property),
      Submodule.projection_apply_of_mem_right (hc q) (hB k _ y.property),
      Submodule.projection_apply_left (hc p), Submodule.projection_apply_right (hc p),
      add_zero, add_zero]
    rfl
  have idem : ∀ p x, u p (u p x) = u p x :=
    fun p x => Submodule.projection_apply_of_mem_left (hc p)
      (Submodule.projection_apply_mem (hc p) x)
  rcases h.2 u comm idem with hz | ho
  · left
    intro p
    apply bot_unique
    intro x hx
    change x = 0
    exact (Submodule.projection_apply_of_mem_left (hc p) hx).symm.trans (hz p x)
  · right
    intro p
    apply bot_unique
    intro x hx
    change x = 0
    exact (ho p x).symm.trans (Submodule.projection_apply_of_mem_right (hc p) hx)

/-- Conversely the range and kernel of a natural idempotent form stable,
complementary submodules at every grade. -/
theorem Unsplit.image_indecomposable (h : Unsplit f) : ImageIndecomposable f := by
  refine ⟨h.1, ?_⟩
  intro u comm idem
  have hA : Stable f (fun p => LinearMap.range (u p)) := by
    rintro p q k _ ⟨x, rfl⟩
    exact ⟨Submodule.inclusion (image_mono f k) x, Subtype.ext (comm k x)⟩
  have hB : Stable f (fun p => LinearMap.ker (u p)) := by
    intro p q k x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [comm k x, LinearMap.mem_ker.mp hx]
    rfl
  have hc (p : Plane) : IsCompl (LinearMap.range (u p)) (LinearMap.ker (u p)) := by
    have hp : LinearMap.IsProj (LinearMap.range (u p)) (u p) := by
      refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact idem p x
    exact hp.isCompl
  rcases h.2 _ _ hA hB hc with hz | ho
  · left
    intro p x
    have hx : u p x ∈ LinearMap.range (u p) := ⟨x, rfl⟩
    rw [hz p] at hx
    exact hx
  · right
    intro p x
    have hx : u p x - x ∈ LinearMap.ker (u p) := by
      rw [LinearMap.mem_ker, map_sub, idem, sub_self]
    rw [ho p] at hx
    exact sub_eq_zero.mp hx

/-- A projection is primitive exactly when its image is nonzero and has no
decomposition into two nonzero submodules. -/
theorem primitive_iff_unsplit (hf : Projection f) :
    Primitive f ↔ Unsplit f :=
  ⟨fun h => h.image_indecomposable.unsplit,
    fun h => h.image_indecomposable.primitive hf⟩

/-- Rank via all nonzero unsplittable direct summands agrees with rank
via primitive projections. -/
theorem ranks_eq_unsplit (𝕜 : Type u) [Field 𝕜] (U : I → Upset) :
    summandRanks 𝕜 U = {n | ∃ f : Natural 𝕜 U U 0, Projection f ∧ Unsplit f ∧
      ∃ p, Module.finrank 𝕜 (image f p) = n} := by
  ext n
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg.1, (primitive_iff_unsplit hg.1).mp hg, h⟩
  · rintro ⟨g, hg, hi, h⟩
    exact ⟨g, (primitive_iff_unsplit hg).mpr hi, h⟩

/-- Any orthogonal decomposition into nonzero, unsplittable image modules
recovers the original indicators up to a bijection and natural isomorphisms. -/
theorem recover_unsplit [Fintype I] (hU : Separated U) (P : J → Natural 𝕜 U U 0)
    (hp : ∀ j, Projection (P j)) (hi : ∀ j, Unsplit (P j))
    (ho : ∀ j k, j ≠ k → ∀ p x, ((P j).app (shift p 0) ((P k).app p x)).val = 0)
    (hs : ∀ p (x : Fiber 𝕜 U p), ∃ s : Finset J, ∑ j ∈ s, ((P j).app p x).val = x.val) :
    ∃ e : J ≃ I, ∀ j, ImageIso (P j) (U (e j)) :=
  recover_images hU P hp (fun j => (hi j).image_indecomposable) ho hs

/-- Stability of a family of subspaces in the ambient module. -/
def FiberStable (U : I → Upset) (A : ∀ p, Submodule 𝕜 (Fiber 𝕜 U p)) : Prop :=
  ∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : Fiber 𝕜 U p), x ∈ A p → fiberMap 𝕜 U h x ∈ A q

/-- An internal direct summand, defined by a choice of stable complement.
No projection or matrix data appear in this definition. -/
def InternalSummand (U : I → Upset) (S : Plane → Submodule 𝕜 (I → 𝕜)) : Prop :=
  ∃ A B : ∀ p, Submodule 𝕜 (Fiber 𝕜 U p),
    FiberStable U A ∧ FiberStable U B ∧ (∀ p, IsCompl (A p) (B p)) ∧
    S = fun p => (A p).map (Fiber 𝕜 U p).subtype

/-- A family of subspaces is an internal direct summand exactly when it is the
image of a natural projection. -/
theorem internal_iff_projection (U : I → Upset) (S : Plane → Submodule 𝕜 (I → 𝕜)) :
    InternalSummand U S ↔ ∃ g : Natural 𝕜 U U 0, Projection g ∧ S = image g := by
  constructor
  · rintro ⟨A, B, hA, hB, hc, rfl⟩
    let u (p : Plane) := (A p).projection (B p) (hc p)
    have comm : ∀ ⦃p q : Plane⦄ (k : p ≤ q) (x : Fiber 𝕜 U p),
        (u q (fiberMap 𝕜 U k x)).val = (u p x).val := by
      intro p q k z
      obtain ⟨x, y, hxy, _⟩ := Submodule.existsUnique_add_of_isCompl (hc p) z
      unfold u
      rw [← hxy, map_add, map_add, map_add,
        Submodule.projection_apply_of_mem_left (hc q) (hA k _ x.property),
        Submodule.projection_apply_of_mem_right (hc q) (hB k _ y.property),
        Submodule.projection_apply_left (hc p), Submodule.projection_apply_right (hc p),
        add_zero, add_zero]
      rfl
    let g : Natural 𝕜 U U 0 :=
      { app := fun p => (fiberMap 𝕜 U (shift_zero p).ge).comp (u p)
        comm := fun k x => comm k x }
    refine ⟨g, (comp_iff g g g).mpr ?_, ?_⟩
    · intro p x
      exact Submodule.projection_apply_of_mem_left (hc p)
        (Submodule.projection_apply_mem (hc p) x)
    · funext p
      change (A p).map (Fiber 𝕜 U p).subtype =
        LinearMap.range ((Fiber 𝕜 U p).subtype.comp (u p))
      rw [LinearMap.range_comp, show LinearMap.range (u p) = A p from
        Submodule.range_projection (hc p)]
  · rintro ⟨g, hg, rfl⟩
    have hid := (comp_iff g g g).mp hg
    refine ⟨fun p => LinearMap.range (atGrade g p), fun p => LinearMap.ker (atGrade g p),
      ?_, ?_, ?_, ?_⟩
    · rintro p q k _ ⟨x, rfl⟩
      exact ⟨fiberMap 𝕜 U k x, Subtype.ext (g.comm k x)⟩
    · intro p q k x hx
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact (g.comm k x).trans (congrArg (fun y : Fiber 𝕜 U p => y.val)
        (LinearMap.mem_ker.mp hx))
    · intro p
      have hp : LinearMap.IsProj (LinearMap.range (atGrade g p)) (atGrade g p) := by
        refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact hid p x
      exact hp.isCompl
    · funext p
      change LinearMap.range ((Fiber 𝕜 U p).subtype.comp (atGrade g p)) = _
      rw [LinearMap.range_comp]

/-- The same splitting test on an arbitrary increasing family of subspaces. -/
def UnsplitFamily (S : Plane → Submodule 𝕜 (I → 𝕜)) : Prop :=
  ∃ hS : Monotone S, (∃ p, ∃ x : S p, x.val ≠ 0) ∧
    ∀ A B : ∀ p, Submodule 𝕜 (S p),
      (∀ ⦃p q : Plane⦄ (k : p ≤ q) (x : S p), x ∈ A p → Submodule.inclusion (hS k) x ∈ A q) →
      (∀ ⦃p q : Plane⦄ (k : p ≤ q) (x : S p), x ∈ B p → Submodule.inclusion (hS k) x ∈ B q) →
      (∀ p, IsCompl (A p) (B p)) → (∀ p, A p = ⊥) ∨ (∀ p, B p = ⊥)

/-- Thus the rank parameter can be read literally over all nonzero
indecomposable internal direct summands, without mentioning idempotents. -/
theorem ranks_eq_internal (𝕜 : Type u) [Field 𝕜] (U : I → Upset) :
    summandRanks 𝕜 U = {n | ∃ S : Plane → Submodule 𝕜 (I → 𝕜),
      InternalSummand U S ∧ UnsplitFamily S ∧ ∃ p, Module.finrank 𝕜 (S p) = n} := by
  rw [ranks_eq_unsplit]
  ext n
  constructor
  · rintro ⟨g, hg, hi, h⟩
    exact ⟨image g, (internal_iff_projection _ _).mpr ⟨g, hg, rfl⟩, ⟨image_mono g, hi⟩, h⟩
  · rintro ⟨S, hS, hi, h⟩
    obtain ⟨g, hg, rfl⟩ := (internal_iff_projection U S).mp hS
    obtain ⟨_, hu⟩ := hi
    exact ⟨g, hg, hu, h⟩

/-- For a nonempty finite separated family, the largest fiber dimension among
all indecomposable internal direct summands is one. -/
theorem internal_rank_one [Fintype I] [Nonempty I] (𝕜 : Type u) [Field 𝕜]
    (hU : Separated U) :
    IsGreatest {n | ∃ S : Plane → Submodule 𝕜 (I → 𝕜), InternalSummand U S ∧
      UnsplitFamily S ∧ ∃ p, Module.finrank 𝕜 (S p) = n} 1 := by
  rw [← ranks_eq_internal]
  exact ranks_max 𝕜 hU

end
end TDA.Summand
