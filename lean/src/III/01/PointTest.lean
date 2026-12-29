import Comparison

/-!
# A degree-one obstruction in the localization of individual spaces

When the intermediate target has trivial fundamental group and is path
connected, all probes there have the same value. Applied to a factorization
of a model map in the localization, this kills the underlying group map.
-/

open CategoryTheory CategoryTheory.Functor
open TensorTDA.R3.Bridge

noncomputable section
namespace TensorTDA.R3.ArrayModel

open Localization.Construction

abbrev constSpace (X : TopCat.{0}) := (Functor.const ℕ).obj X

def root (A : GrpCat.{0}) : Base (paths (constSpace (model.obj A))) where
  pt _ := FundamentalGroupoid.mk (pt A)
  nat _ := rfl

variable {K : ℕ ⥤ GrpCat.{0}}

def zeroLeg (A D : ℕ ⥤ GrpCat.{0}) : A ⟶ D where
  app i := GrpCat.ofHom (1 : A.obj i →* D.obj i)
  naturality i j d := by
    apply GrpCat.ext
    intro v
    exact ((D.map d).hom.map_one).symm

lemma zero_comp {A D H : ℕ ⥤ GrpCat.{0}} (F : D ⟶ H) : zeroLeg A D ≫ F = zeroLeg A H := by
  apply NatTrans.ext
  funext i
  exact GrpCat.ext fun _ => (F.app i).hom.map_one

def localProbe (K : ℕ ⥤ GrpCat.{0}) := (Functor.const ℕ) ⋙ probes K

lemma localProbe_inverts (K : ℕ ⥤ GrpCat.{0}) : weakSpaces.IsInvertedBy (localProbe K) :=
  fun _ _ f hf => probes_invert K ((Functor.const ℕ).map f) (fun _ => hf)

def onHo (K : ℕ ⥤ GrpCat.{0}) := lift (localProbe K) (localProbe_inverts K)

lemma onHo_map (K : ℕ ⥤ GrpCat.{0}) {U V : TopCat.{0}} (f : U ⟶ V) :
    (onHo K).map (loc.map f) = (test K).map (onPaths ((Functor.const ℕ).map f)) := by
  have h := Functor.congr_hom (fac (localProbe K) (localProbe_inverts K)) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

lemma singleton_probe (K : ℕ ⥤ GrpCat.{0}) (D : GrpCat.{0}) (h : Subsingleton D) :
    Subsingleton ((onHo K).obj (loc.obj (model.obj D))) := by
  haveI : PathConnectedSpace (model.obj D) := inferInstanceAs (PathConnectedSpace (B D))
  have hu (a : Rep K (paths (constSpace (model.obj D)))) :
      Rep.Rel a ⟨root D, zeroLeg K (root D).π₁⟩ := by
    obtain ⟨l, hl⟩ := a.align (root D) (connected (model.obj D))
    have he : l = zeroLeg K (root D).π₁ := by
      apply NatTrans.ext
      funext i
      apply GrpCat.ext
      intro x
      exact (readEquiv D).injective (h.elim _ _)
    rwa [he] at hl
  change Subsingleton (Orbit K (paths (constSpace (model.obj D))))
  constructor
  rintro ⟨a⟩ ⟨b⟩
  exact (Quotient.sound (hu a)).trans (Quotient.sound (hu b)).symm

/-- No choice of representatives of these two localized arrows is required. -/
theorem kills {A D H : GrpCat.{0}} (d : Subsingleton D) (r : A ⟶ H)
    (f : loc.obj (model.obj A) ⟶ loc.obj (model.obj D))
    (g : loc.obj (model.obj D) ⟶ loc.obj (model.obj H))
    (h : f ≫ g = loc.map (model.map r)) (x : A) : r x = 1 := by
  let p := root A
  let l := onPaths ((Functor.const ℕ).map (model.map r))
  let a : Rep p.π₁ (paths (constSpace (model.obj A))) := ⟨p, 𝟙 _⟩
  let b : Rep p.π₁ (paths (constSpace (model.obj A))) := ⟨p, zeroLeg _ _⟩
  have he : (onHo p.π₁).map (loc.map (model.map r)) (Quotient.mk _ b) =
      (onHo p.π₁).map (loc.map (model.map r)) (Quotient.mk _ a) := by
    erw [← h, Functor.map_comp]
    exact congrArg ((onHo p.π₁).map g) ((singleton_probe p.π₁ D d).elim _ _)
  erw [onHo_map] at he
  have hr : Rep.Rel (b.push l) (a.push l) := Quotient.exact he
  obtain ⟨u, hu⟩ := hr
  change (zeroLeg _ _ ≫ p.induced l) ≫ u.changeBase = 𝟙 _ ≫ p.induced l at hu
  rw [zero_comp, zero_comp, Category.id_comp] at hu
  obtain ⟨z, rfl⟩ := (readEquiv A).surjective x
  let F := piG.map (model.map r)
  let y := FundamentalGroupoid.mk (pt A)
  have hz : F.map z = 𝟙 (F.obj y) :=
    congrArg (fun (k : p.π₁ ⟶ (p.push l).π₁) => k.app 0 z) hu.symm
  let hx := congrArg FundamentalGroupoid.mk (projectMap_pt r.hom)
  have hw : move F hx hx z = 𝟙 _ := by
    unfold move
    erw [hz, Category.id_comp, eqToHom_trans]
    rfl
  have key : readEquiv H (move F hx hx z) = r (readEquiv A z) := read_move r.hom z
  rw [← key, hw]
  exact (readEquiv H).map_one

end TensorTDA.R3.ArrayModel
end

