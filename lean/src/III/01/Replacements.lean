import StrictBridge

/-!
# Passing the strict comparison across arbitrary weak replacements
-/

open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace TensorTDA.R3.Bridge

universe u
variable {I : Type u} [Preorder I]

/-- Unbounded finite zigzags, with arrows in either direction. -/
abbrev Zig (U V : Spaces I) :=
  Relation.EqvGen (fun A B : Spaces I => ∃ f : A ⟶ B, W I f) U V

variable {U V : Spaces I}

lemma Weak.pc_iff {S T : TopCat.{u}} {f : S ⟶ T} (h : Weak f) :
    PathConnectedSpace S ↔ PathConnectedSpace T := by
  let e := Equiv.ofBijective (components f) h.1
  rw [pathConnectedSpace_iff_zerothHomotopy, pathConnectedSpace_iff_zerothHomotopy]
  exact and_congr e.nonempty_congr e.subsingleton_congr

lemma Zig.pc_iff (h : Zig U V) (i : I) :
    PathConnectedSpace (U.obj i) ↔ PathConnectedSpace (V.obj i) := by
  induction h with
  | rel _ _ h => obtain ⟨f, hf⟩ := h; exact (hf i).pc_iff
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

def someBase (U : Spaces I) [OrderBot I] (h : PathConnectedSpace (U.obj ⊥)) :
    Base (paths U) :=
  Base.atRoot _ (FundamentalGroupoid.mk (Classical.choice h.nonempty))

theorem Zig.groups [OrderBot I] (h : Zig U V)
    (p : Base (paths U)) (q : Base (paths V)) (hc : PathConnectedSpace (U.obj ⊥)) :
    Nonempty (p.π₁ ≅ q.π₁) := by
  induction h with
  | rel U V h =>
    obtain ⟨f, hf⟩ := h
    haveI := (Weak.pc_iff (hf ⊥)).mp hc
    obtain ⟨v⟩ := connected (V.obj ⊥) ((p.push (onPaths f)).pt ⊥) (q.pt ⊥)
    haveI := p.induced_iso (f := onPaths f) (fun i => (hf i).paths)
    exact ⟨asIso (p.induced (onPaths f)) ≪≫
      (Base.Track.propagate (p := p.push (onPaths f)) (q := q) v).iso⟩
  | refl U =>
    obtain ⟨v⟩ := connected (U.obj ⊥) (p.pt ⊥) (q.pt ⊥)
    exact ⟨(Base.Track.propagate (p := p) (q := q) v).iso⟩
  | symm U V h ih =>
    obtain ⟨e⟩ := ih q p ((Zig.pc_iff h ⊥).mpr hc)
    exact ⟨e.symm⟩
  | trans U V Z h _ ih ik =>
    have hv := (Zig.pc_iff h ⊥).mp hc
    obtain ⟨e⟩ := ih p (someBase V hv) hc
    obtain ⟨d⟩ := ik (someBase V hv) q hv
    exact ⟨e ≪≫ d⟩

namespace Delay

variable {s : Delay I}

/-- Feasibility in the strongest comparison of the two manuscripts. -/
def HI (s : Delay I) (U V : Spaces I) : Prop :=
  ∃ U' V' : Spaces I, Zig U U' ∧ Zig V V' ∧ s.Strict U' V'

variable [OrderBot I] {A B A' B' : I ⥤ GrpCat.{u}}

lemma conjugates.transfer_iso
    {F : A ⟶ s.T ⋙ B} {G : B ⟶ s.T ⋙ A} {a : A.obj (s.twice.obj ⊥)}
    (h : s.conjugates F G a) (e : A ≅ A') (d : B ≅ B') :
    s.conjugates (transfer e d F) (transfer d e G) (e.hom.app (s.twice.obj ⊥) a) := by
  intro i v
  refine (transfer_return e d F G i v).trans ?_
  let z := s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i))
  erw [h i (e.inv.app i v), map_mul, map_mul, _root_.map_inv,
    e.hom.naturality_apply z, e.hom.naturality_apply (s.arrow i)]
  rw [show e.hom.app i (e.inv.app i v) = v from ConcreteCategory.congr_hom (e.inv_hom_id_app i) v]

lemma transport_element {F : A ⟶ s.T ⋙ B}
    {a : A.obj (s.twice.obj ⊥)} {b : B.obj (s.twice.obj ⊥)}
    (h : F.app (s.twice.obj ⊥) a =
      B.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ s.T.obj ⊥))) b)
    (e : A ≅ A') (d : B ≅ B') :
    (transfer e d F).app (s.twice.obj ⊥) (e.hom.app (s.twice.obj ⊥) a) =
      B'.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ s.T.obj ⊥)))
        (d.hom.app (s.twice.obj ⊥) b) := by
  let i := s.twice.obj ⊥
  change d.hom.app (s.T.obj i) (F.app i (e.inv.app i (e.hom.app i a))) = _
  erw [show e.inv.app i (e.hom.app i a) = a from
    ConcreteCategory.congr_hom (e.hom_inv_id_app i) a, h]
  exact d.hom.naturality_apply _ _

theorem Compatible.congr (h : s.Compatible A B) (e : A ≅ A') (d : B ≅ B') :
    s.Compatible A' B' := by
  obtain ⟨F, G, a, b, hF, hG, ha, hb⟩ := h
  exact ⟨transfer e d F, transfer d e G,
    e.hom.app (s.twice.obj ⊥) a, d.hom.app (s.twice.obj ⊥) b,
    hF.transfer_iso e d, hG.transfer_iso d e,
    transport_element (s := s) (F := F) (a := a) (b := b) ha e d,
    transport_element (s := s) (F := G) (a := b) (b := a) hb d e⟩

/-- Necessity in Triple (iii), with no restriction on the intervening
zigzags, dimension, or higher homotopy of the input spaces. -/
theorem HI.compatible (h : s.HI U V) (p : Base (paths U)) (q : Base (paths V))
    [hu : PathConnectedSpace (U.obj ⊥)] [hv : PathConnectedSpace (V.obj ⊥)]
    [hu' : PathConnectedSpace (U.obj (s.T.obj ⊥))]
    [hv' : PathConnectedSpace (V.obj (s.T.obj ⊥))] : s.Compatible p.π₁ q.π₁ := by
  obtain ⟨U', V', zu, zv, hs⟩ := h
  let p' := someBase U' ((zu.pc_iff ⊥).mp hu)
  let q' := someBase V' ((zv.pc_iff ⊥).mp hv)
  haveI := (zu.pc_iff (s.T.obj ⊥)).mp hu'
  haveI := (zv.pc_iff (s.T.obj ⊥)).mp hv'
  obtain ⟨e⟩ := zu.groups p p' hu
  obtain ⟨d⟩ := zv.groups q q' hv
  exact (hs.compatible p' q').congr e.symm d.symm

end Delay

end TensorTDA.R3.Bridge
end

