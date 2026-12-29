import ArraySpace
import Bridge

/-!
# Reading the group naturally by lifting loops in the array covering
-/

noncomputable section
open CategoryTheory Topology
open TensorTDA.R3.Bridge
namespace TensorTDA.R3.ArrayModel

variable {G H : Type} [Group G] [Group H]

abbrev first (G : Type) [Group G] : (proj (G := G)) ⁻¹' {pt G} :=
  ⟨vertex (1 : G), rfl⟩

def read (γ : Path.Homotopic.Quotient (pt G) (pt G)) : G :=
  (cover.fundamentalGroupToMulOpposite (first G) γ).unop

lemma read_smul (γ : Path.Homotopic.Quotient (pt G) (pt G)) :
    read γ • vertex (1 : G) = (cover.isCoveringMap.monodromy γ (first G)).val :=
  cover.unop_fundamentalGroupToMulOpposite_smul

/-- Mathlib multiplies endomorphisms in reverse traversal order.
The opposite from the covering action cancels this reversal exactly. -/
def readEquiv (G : Type) [Group G] :
    (FundamentalGroupoid.mk (pt G) ⟶ FundamentalGroupoid.mk (pt G)) ≃* G where
  toFun := read
  invFun g := (cover.fundamentalGroupEquiv (first G)).symm (MulOpposite.op g)
  left_inv x := (cover.fundamentalGroupEquiv (first G)).symm_apply_apply x
  right_inv g := congrArg MulOpposite.unop
    ((cover.fundamentalGroupEquiv (first G)).apply_symm_apply (MulOpposite.op g))
  map_mul' a b := congrArg MulOpposite.unop
    ((cover.fundamentalGroupToMulOpposite (first G)).map_mul b a)

lemma read_natural (f : G →* H) (γ : Path.Homotopic.Quotient (pt G) (pt G)) :
    read ((γ.map (projectMap f)).cast (projectMap_pt f).symm (projectMap_pt f).symm) =
      f (read γ) := by
  let δ := (γ.map (projectMap f)).cast (projectMap_pt f).symm (projectMap_pt f).symm
  let a := cover.isCoveringMap.monodromy γ (first G)
  let b : (proj (G := H)) ⁻¹' {pt H} :=
    ⟨push f a.val, (congrArg (projectMap f) a.property).trans (projectMap_pt f)⟩
  let c : (proj (G := H)) ⁻¹' {pt H} := ⟨push f (vertex 1), projectMap_pt f⟩
  have hc : c = first H := by
    apply Subtype.ext
    change push f (vertex 1) = vertex 1
    rw [push_vertex, map_one]
  let L : C(E G, E H) := ⟨push f, continuous_push f⟩
  let α := cover.isCoveringMap.liftPathQuotient γ (first G)
  have hδ : cover.isCoveringMap.monodromy δ c = b := by
    apply cover.isCoveringMap.monodromy_eq_of_map_eq (α.map L)
    rw [← Path.Homotopic.Quotient.map_comp]
    change α.map ((projectMap f).comp ⟨proj, cover.continuous⟩) = _
    rw [Path.Homotopic.Quotient.map_comp]
    have he := cover.isCoveringMap.map_liftPathQuotient γ (first G)
    dsimp only [α, δ]
    rw [he, Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
    rfl
  rw [hc] at hδ
  apply cover.isCancelSMul.right_cancel _ _ (vertex (1 : H))
  change read δ • vertex (1 : H) = _
  rw [read_smul, hδ]
  change push f a.val = f (read γ) • vertex (1 : H)
  have he : read γ • vertex (1 : G) = a.val := read_smul γ
  rw [← he, push_smul, push_vertex, map_one]

variable {J : Type} [Preorder J]

def chosen (A : J ⥤ GrpCat.{0}) : Base (paths (A ⋙ model)) where
  pt i := FundamentalGroupoid.mk (pt (A.obj i))
  nat d := congrArg FundamentalGroupoid.mk (projectMap_pt (A.map d).hom)

lemma read_move (f : G →* H) (γ : FundamentalGroupoid.mk (pt G) ⟶ FundamentalGroupoid.mk (pt G)) :
    readEquiv H (move (piG.map (TopCat.ofHom (projectMap f)))
      (congrArg FundamentalGroupoid.mk (projectMap_pt f))
      (congrArg FundamentalGroupoid.mk (projectMap_pt f)) γ) = f (readEquiv G γ) := by
  have he : move (piG.map (TopCat.ofHom (projectMap f)))
      (congrArg FundamentalGroupoid.mk (projectMap_pt f))
      (congrArg FundamentalGroupoid.mk (projectMap_pt f)) γ =
      FundamentalGroup.mapOfEq (projectMap f) (projectMap_pt f) γ := by
    unfold move
    rfl
  rw [he]
  exact (congrArg read (FundamentalGroup.mapOfEq_apply (projectMap f) (projectMap_pt f) γ)).trans
    (read_natural f γ)

def iso (A : J ⥤ GrpCat.{0}) : (chosen A).π₁ ≅ A :=
  NatIso.ofComponents (fun i => MulEquiv.toGrpIso (X := (chosen A).π₁.obj i) (Y := A.obj i)
    (readEquiv (A.obj i)))
    (fun d => GrpCat.ext fun γ => read_move (A.map d).hom γ)

end TensorTDA.R3.ArrayModel
end

