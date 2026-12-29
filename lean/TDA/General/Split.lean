import TDA.General.Base

/-!
# Arbitrary direct summands of a family of planar indicators

A chosen inclusion and retraction give a natural projection on the given
family. Its actual image is naturally isomorphic to the arbitrary diagram
we started with. This identifies the full rank parameter with the rank
computed using primitive projections.
-/

namespace TDA.General
noncomputable section
open Erosion Erosion.Diagram

universe u
variable {𝕜 : Type u} [Field 𝕜] {I : Type} {U : I → Upset}
  {X : Diagram.{u,u} 𝕜}

namespace Split

variable (s : Split X (family 𝕜 U))

/-- The ambient projection, regarded as a shift-by-zero natural map. -/
def asNatural : Natural 𝕜 U U 0 where
  app p := (fiberMap 𝕜 U (shift_zero p).ge).comp ((s.inc.app p).comp (s.proj.app p))
  comm := by
    intro p q h x
    change (s.inc.app q (s.proj.app q ((family 𝕜 U).map h x))).val =
      (s.inc.app p (s.proj.app p x)).val
    rw [s.proj.comm, s.inc.comm]
    rfl

/-- At each grade the split projection first retracts to the summand, then includes it. -/
@[simp] theorem asNatural_apply (p : Plane) (x : Fiber 𝕜 U p) :
    (s.asNatural.app p x).val = (s.inc.app p (s.proj.app p x)).val := rfl

/-- The retraction identity makes the ambient natural map idempotent. -/
theorem projection : Summand.Projection s.asNatural := by
  intro p x
  have e := s.asNatural.comm (shift_zero p).le (s.asNatural.app p x)
  refine e.symm.trans ?_
  change (s.inc.app p (s.proj.app p (s.inc.app p (s.proj.app p x)))).val = _
  rw [s.leftInv]
  rfl

/-- Send an element into the image of the split projection. -/
def imageEquiv (p : Plane) : X.obj p ≃ₗ[𝕜] Summand.image s.asNatural p where
  toFun x := ⟨(s.inc.app p x).val, by
    refine ⟨s.inc.app p x, ?_⟩
    change (s.inc.app p (s.proj.app p (s.inc.app p x))).val = _
    rw [s.leftInv]⟩
  invFun y := s.proj.app p (Summand.includeImage s.asNatural p y)
  left_inv x := s.leftInv p x
  right_inv := by
    rintro ⟨_, y, rfl⟩
    apply Subtype.ext
    change (s.inc.app p (s.proj.app p (s.inc.app p (s.proj.app p y)))).val = _
    rw [s.leftInv]
    rfl
  map_add' x y := Subtype.ext (congrArg (fun z : Fiber 𝕜 U p => z.val) (map_add (s.inc.app p) x y))
  map_smul' a x := Subtype.ext (congrArg (fun z : Fiber 𝕜 U p => z.val) (map_smul (s.inc.app p) a x))

/-- The fiberwise identification with the projection image commutes with structure maps. -/
theorem imageEquiv_comm {p q : Plane} (h : p ≤ q) (x : X.obj p) :
    s.imageEquiv q (X.map h x) =
      Submodule.inclusion (Summand.image_mono s.asNatural h) (s.imageEquiv p x) :=
  Subtype.ext (congrArg (fun z : Fiber 𝕜 U q => z.val) (s.inc.comm h x))

/-- The chosen summand is an indicator as soon as its projection is a
coordinate projection. -/
theorem iso_of_coordinate {i : I} (h : Summand.Coordinate s.asNatural i) :
    Iso X (family 𝕜 (indicator (U i))) := by
  obtain ⟨e, he⟩ := h.imageIso
  refine ⟨fun p => (s.imageEquiv p).trans (e p), ?_⟩
  intro p q k x
  simp only [LinearEquiv.trans_apply, s.imageEquiv_comm]
  exact he k _

/-- An idempotent on the image conjugates to one on the original diagram.
No restriction on the summand's own structure maps is needed. -/
theorem primitive (h : Indecomp X) : Summand.Primitive s.asNatural := by
  apply Summand.ImageIndecomposable.primitive _ s.projection
  refine ⟨?_, ?_⟩
  · obtain ⟨p, x, hx⟩ := h.1
    refine ⟨p, s.imageEquiv p x, ?_⟩
    intro hz
    exact hx ((s.imageEquiv p).injective
      ((show s.imageEquiv p x = 0 from Subtype.ext hz).trans (map_zero _).symm))
  intro u comm idem
  let g : Map X X :=
    { app := fun p => (s.imageEquiv p).symm.toLinearMap.comp
        ((u p).comp (s.imageEquiv p).toLinearMap)
      comm := by
        intro p q k x
        apply (s.imageEquiv q).injective
        change s.imageEquiv q ((s.imageEquiv q).symm (u q (s.imageEquiv q (X.map k x)))) =
          s.imageEquiv q (X.map k ((s.imageEquiv p).symm (u p (s.imageEquiv p x))))
        rw [LinearEquiv.apply_symm_apply, s.imageEquiv_comm, s.imageEquiv_comm,
          LinearEquiv.apply_symm_apply]
        exact Subtype.ext (comm k _) }
  have he (p : Plane) (x : X.obj p) :
      s.imageEquiv p (g.app p x) = u p (s.imageEquiv p x) :=
    LinearEquiv.apply_symm_apply _ _
  have hg (p : Plane) (x : X.obj p) : g.app p (g.app p x) = g.app p x := by
    apply (s.imageEquiv p).injective
    rw [he, he, idem]
  rcases h.2 g hg with hz | ho
  · left
    intro p y
    obtain ⟨x, rfl⟩ := (s.imageEquiv p).surjective y
    rw [← he, hz, map_zero]
  · right
    intro p y
    obtain ⟨x, rfl⟩ := (s.imageEquiv p).surjective y
    rw [← he, ho]

end Split

/-- The familiar singleton result is intrinsic to the underlying arbitrary
diagram as well. -/
theorem indicator_indecomp (𝕜 : Type u) [Field 𝕜] (U : Upset) :
    Indecomp (family 𝕜 (indicator U)) := by
  obtain ⟨⟨p, x, hx⟩, h⟩ := indicator_indecomposable 𝕜 U
  refine ⟨⟨p, x, fun hz => hx (congrArg Subtype.val hz)⟩, ?_⟩
  intro f hf
  let g : Natural 𝕜 (indicator U) (indicator U) 0 :=
    { app := fun p => (fiberMap 𝕜 (indicator U) (shift_zero p).ge).comp (f.app p)
      comm := fun k x => congrArg Subtype.val (f.comm k x) }
  have hg : Summand.Projection g := by
    intro q y
    exact (g.comm (shift_zero q).le (g.app q y)).symm.trans
      (congrArg (fun z : Fiber 𝕜 (indicator U) q => z.val) (hf q y))
  rcases h g hg with hz | ho
  · exact Or.inl (fun q y => Subtype.ext (hz q y))
  · exact Or.inr (fun q y => Subtype.ext (ho q y))

/-- The projection image regarded as a diagram in its own right. -/
def projectedDiagram (f : Natural 𝕜 U U 0) : Diagram.{u,u} 𝕜 where
  obj p := Summand.image f p
  map h := Submodule.inclusion (Summand.image_mono f h)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A natural idempotent exhibits its image diagram as a direct summand of the family. -/
def projectedSplit {f : Natural 𝕜 U U 0} (hf : Summand.Projection f) :
    Split (projectedDiagram f) (family 𝕜 U) where
  inc := ⟨Summand.includeImage f, fun _ _ => rfl⟩
  proj := ⟨Summand.project f, fun h x => Subtype.ext (f.comm h x)⟩
  leftInv := hf.retract

/-- The diagram formed by the image of a primitive projection is indecomposable. -/
theorem projected_indecomp {f : Natural 𝕜 U U 0} (hf : Summand.Primitive f) :
    Indecomp (projectedDiagram f) := by
  obtain ⟨⟨p, x, hx⟩, h⟩ := hf.image_indecomposable
  refine ⟨⟨p, x, fun hz => hx (congrArg Subtype.val hz)⟩, ?_⟩
  intro g hg
  exact h g.app (fun _ _ k y => congrArg Subtype.val (g.comm k y)) hg

/-- Direct summands presented by arbitrary diagrams give precisely the
same fiber dimensions as the intrinsic idempotent calculation. -/
theorem family_ranks_eq (𝕜 : Type u) [Field 𝕜] (U : I → Upset) :
    ranks (family 𝕜 U) = Summand.summandRanks 𝕜 U := by
  ext n
  constructor
  · rintro ⟨Y, hY, ⟨s⟩, p, rfl⟩
    exact ⟨s.asNatural, s.primitive hY, p, (s.imageEquiv p).finrank_eq.symm⟩
  · rintro ⟨f, hf, p, rfl⟩
    exact ⟨projectedDiagram f, projected_indecomp hf, ⟨projectedSplit hf.1⟩, p, rfl⟩

/-- For the separated families in the construction, the maximum rank is
one over all indecomposable summands, in any presentation. -/
theorem family_ranks (𝕜 : Type u) [Field 𝕜] {I : Type} [Fintype I] [Nonempty I]
    {U : I → Upset} (hU : Summand.Separated U) :
    IsGreatest (ranks (family 𝕜 U)) 1 := by
  rw [family_ranks_eq]
  exact Summand.ranks_max 𝕜 hU

end
end TDA.General
