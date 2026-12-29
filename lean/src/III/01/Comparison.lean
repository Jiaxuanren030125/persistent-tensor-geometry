import Replacements
import ArrayPi

/-!
# Comparisons in the two homotopy categories

The quotient functor for individual spaces is distinct from Q for diagrams.
The cylinder calculation below makes the free homotopies of ArraySpace usable
as morphism equalities in the first localization.
-/
noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace TensorTDA.R3.Bridge

def weakSpaces : MorphismProperty TopCat.{0} := fun _ _ f => Weak f
abbrev loc := weakSpaces.Q

namespace Cylinder

variable (X : TopCat.{0})

def space := TopCat.of (unitInterval × X)
def pr : space X ⟶ X := TopCat.ofHom ContinuousMap.snd
def ins (t : unitInterval) : X ⟶ space X :=
  TopCat.ofHom ((ContinuousMap.const _ t).prodMk (ContinuousMap.id X))

lemma comp_inv (a : ZerothHomotopy (space X)) :
    components (ins X 0) (components (pr X) a) = a := by
  obtain ⟨⟨t, x⟩, rfl⟩ := ZerothHomotopy.mk_surjective a
  let p : Path (0 : unitInterval) t := ⟨⟨Set.Icc.convexComb 0 t,
    Set.Icc.continuous_convexComb _ _⟩, Set.Icc.convexComb_zero _ _, Set.Icc.convexComb_one _ _⟩
  exact ZerothHomotopy.sound (p.prod (Path.refl x))

lemma cube_inv (x : space X) (n : ℕ) (a : HomotopyGroup.Pi n (space X) x) :
    cubes (ins X x.1) x.2 n (cubes (pr X) x n a) = a := by
  obtain ⟨p⟩ := a
  apply Quotient.sound
  refine ⟨{
    toFun := fun z => (Set.Icc.convexComb x.1 (p z.2).1 z.1, (p z.2).2)
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · have hc := p.val.continuous.comp (continuous_snd (X := unitInterval))
    exact (Set.Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk (hc.fst.prodMk continuous_fst))).prodMk hc.snd
  · intro y
    exact Prod.ext (Set.Icc.convexComb_zero _ _) rfl
  · intro y
    exact Prod.ext (Set.Icc.convexComb_one _ _) rfl
  · intro t y hy
    exact Prod.ext (by change Set.Icc.convexComb x.1 (p.val y).1 t = x.1
                       rw [p.property y hy, Set.Icc.convexComb_eq]) rfl

lemma weak_pr : Weak (pr X) := by
  constructor
  · refine Function.bijective_iff_has_inverse.mpr ⟨components (ins X 0), comp_inv X, ?_⟩
    intro a
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    rfl
  · intro x n
    refine Function.bijective_iff_has_inverse.mpr ⟨cubes (ins X x.1) x.2 (n+1),
      cube_inv X x (n+1), ?_⟩
    rintro ⟨p⟩
    rfl

lemma endpoints : loc.map (ins X 0) = loc.map (ins X 1) := by
  haveI := weakSpaces.Q_inverts (pr X) (weak_pr X)
  apply (cancel_mono (loc.map (pr X))).mp
  rw [← loc.map_comp, ← loc.map_comp]
  rfl

theorem equal_of_homotopic {Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) : loc.map f = loc.map g := by
  obtain ⟨H⟩ := h
  let m : space X ⟶ Y := TopCat.ofHom H.toContinuousMap
  have ha : ins X 0 ≫ m = f := TopCat.ext (fun x => H.apply_zero x)
  have hb : ins X 1 ≫ m = g := TopCat.ext (fun x => H.apply_one x)
  rw [← ha, ← hb, loc.map_comp, loc.map_comp, endpoints]

end Cylinder

variable {I : Type} [Preorder I]

namespace Delay

def HC (s : Delay I) (U V : Spaces I) := s.Strict (U ⋙ loc) (V ⋙ loc)

variable {s : Delay I} {U V : Spaces I}

theorem Strict.whole (h : s.Strict U V) : s.Whole U V := by
  obtain ⟨f, g, hf, hg⟩ := h
  refine ⟨(Q I).map f, (Q I).map g, ?_, ?_⟩
  · erw [reindex_map, ← Functor.map_comp, hf]
  · erw [reindex_map, ← Functor.map_comp, hg]

theorem Strict.hi (h : s.Strict U V) : s.HI U V :=
  ⟨U, V, .refl U, .refl V, h⟩

lemma Strict.post {C D : Type*} [Category* C] [Category* D]
    {A B : I ⥤ C} (h : s.Strict A B) (P : C ⥤ D) :
    s.Strict (A ⋙ P) (B ⋙ P) := by
  obtain ⟨f, g, hf, hg⟩ := h
  refine ⟨whiskerRight f P, whiskerRight g P, ?_, ?_⟩
  · exact (whiskerRight_comp f (whiskerLeft s.T g) P).symm.trans
      (congrArg (fun w => whiskerRight w P) hf)
  · exact (whiskerRight_comp g (whiskerLeft s.T f) P).symm.trans
      (congrArg (fun w => whiskerRight w P) hg)

end Delay

section Loc

open Localization.Construction

variable {U V : Spaces I} {s : Delay I}

lemma Zig.iso (h : Zig U V) : Nonempty ((Q I).obj U ≅ (Q I).obj V) := by
  induction h with
  | rel X Y h =>
    obtain ⟨f, hf⟩ := h
    exact ⟨wIso f hf⟩
  | refl _ => exact ⟨Iso.refl _⟩
  | symm _ _ _ h => exact h.map Iso.symm
  | trans _ _ _ _ _ h k => exact h.map2 Iso.trans k

def locReturn (s : Delay I) :
    𝟭 (Ho I) ⟶ reindex s.T ⋙ reindex s.T :=
  natTransExtension {
    app U := (Q I).map (s.ret U)
    naturality := by
      intro X Y f
      have e : f ≫ s.ret Y = s.ret X ≫ whiskerLeft s.T (whiskerLeft s.T f) := by
        apply NatTrans.ext
        funext i
        exact (f.naturality (s.arrow i)).symm
      change (Q I).map f ≫ (Q I).map (s.ret Y) = (Q I).map (s.ret X) ≫
        (reindex s.T).map ((reindex s.T).map ((Q I).map f))
      erw [reindex_map s.T f, reindex_map s.T (whiskerLeft s.T f), ← Functor.map_comp, ← Functor.map_comp, e] }

lemma locReturn_app (s : Delay I) (U : Spaces I) :
    (locReturn s).app ((Q I).obj U) = (Q I).map (s.ret U) := by
  unfold locReturn
  rw [natTransExtension_app, NatTransExtension.app_eq]
  rfl

private lemma transportReturn {C : Type*} [Category* C] (L : C ⥤ C)
    (η : 𝟭 C ⟶ L ⋙ L) {X Y P R : C} (e : X ≅ P) (d : Y ≅ R)
    (f : P ⟶ L.obj R) (g : R ⟶ L.obj P)
    (h : f ≫ L.map g = η.app P) :
    (e.hom ≫ f ≫ L.map d.inv) ≫ L.map (d.hom ≫ g ≫ L.map e.inv) = η.app X := by
  rw [L.map_comp, L.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc (L.map d.inv), ← L.map_comp, d.inv_hom_id, L.map_id, Category.id_comp,
    ← Category.assoc f, h]
  have k : e.hom ≫ η.app P = η.app X ≫ L.map (L.map e.hom) := η.naturality e.hom
  erw [← Category.assoc, k, Category.assoc, ← L.map_comp, ← L.map_comp, e.hom_inv_id,
    L.map_id, L.map_id, Category.comp_id]

theorem Delay.HI.whole (h : s.HI U V) : s.Whole U V := by
  obtain ⟨P, R, zu, zv, hs⟩ := h
  obtain ⟨e⟩ := zu.iso
  obtain ⟨d⟩ := zv.iso
  obtain ⟨f, g, hf, hg⟩ := hs.whole
  let L := reindex s.T
  refine ⟨e.hom ≫ f ≫ L.map d.inv, d.hom ≫ g ≫ L.map e.inv, ?_, ?_⟩
  · exact (transportReturn L (locReturn s) e d f g (hf.trans (locReturn_app s P).symm)).trans
      (locReturn_app s U)
  · exact (transportReturn L (locReturn s) d e g f (hg.trans (locReturn_app s R).symm)).trans
      (locReturn_app s V)

end Loc

end TensorTDA.R3.Bridge
end

