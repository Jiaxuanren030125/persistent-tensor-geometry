import BridgeCore

open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace TensorTDA.R3.Bridge

universe u
variable {I : Type u} [Preorder I]

/-! Recovering coherent conjugators from the probe of the identity. -/

variable {X : I ⥤ Grpd.{u,u}} {K : I ⥤ GrpCat.{u}}

def unitProbe (p : Base X) : Orbit p.π₁ X :=
  orbit (p := p) (𝟙 p.π₁)

namespace Delay

def retTrack (s : Delay I) (p : Base X) :
    Base.Track (p.push (s.ret X)) (p.pull s.twice) where
  at' i := eqToHom (p.nat (s.arrow i))
  nat d := by
    unfold move
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

lemma ret_based (s : Delay I) (p : Base X) :
    p.induced (s.ret X) ≫ (s.retTrack p).changeBase = s.ret p.π₁ := by
  ext i v
  change inv (eqToHom (p.nat (s.arrow i))) ≫ (X.map (s.arrow i)).map v ≫
    eqToHom (p.nat (s.arrow i)) = move (X.map (s.arrow i)) (p.nat _) (p.nat _) v
  rw [inv_eqToHom]
  rfl

/-- A pair of strictly natural homomorphisms with returns conjugated by
two single elements transported from the twice-shifted initial grade. -/
def conjugates (s : Delay I) [OrderBot I] {A B : I ⥤ GrpCat.{u}}
    (F : A ⟶ s.T ⋙ B) (G : B ⟶ s.T ⋙ A) (a : A.obj (s.twice.obj ⊥)) : Prop :=
  ∀ (i : I) (v : A.obj i),
    G.app (s.T.obj i) (F.app i v) =
      A.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i))) a *
      A.map (s.arrow i) v *
      (A.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i))) a)⁻¹

def Coherent (s : Delay I) [OrderBot I] (A B : I ⥤ GrpCat.{u}) : Prop :=
  ∃ (F : A ⟶ s.T ⋙ B) (G : B ⟶ s.T ⋙ A)
    (a : A.obj (s.twice.obj ⊥)) (b : B.obj (s.twice.obj ⊥)),
    s.conjugates F G a ∧ s.conjugates G F b

def Exact (s : Delay I) (A B : I ⥤ GrpCat.{u}) : Prop :=
  ∃ (F : A ⟶ s.T ⋙ B) (G : B ⟶ s.T ⋙ A),
    F ≫ whiskerLeft s.T G = s.ret A ∧ G ≫ whiskerLeft s.T F = s.ret B

variable [OrderBot I] {s : Delay I} {U V : Spaces I}

lemma see_return (s : Delay I) (p : Base (paths U)) :
    (see p.π₁).map ((Q I).map (s.ret U)) (unitProbe p) =
      orbit (p := p.pull s.twice) (s.ret p.π₁) := by
  erw [see_map]
  exact Quotient.sound (show Rep.Rel (Rep.push ⟨p, 𝟙 p.π₁⟩ (s.ret (paths U)))
    ⟨p.pull s.twice, s.ret p.π₁⟩ from
    ⟨s.retTrack p, by dsimp only [Rep.push]; rw [Category.id_comp]; exact s.ret_based p⟩)

/-- A localized arrow produces a strict map of group diagrams after a
single choice of path at the first target. -/
theorem align (s : Delay I) (p : Base (paths U)) (q : Base (paths V))
    (f : (Q I).obj U ⟶ (Q I).obj (s.T ⋙ V))
    [PathConnectedSpace (V.obj (s.T.obj ⊥))] :
    ∃ F : p.π₁ ⟶ s.T ⋙ q.π₁, (see p.π₁).map f (unitProbe p) =
      orbit (p := q.pull s.T) F := by
  let z : Orbit p.π₁ (s.T ⋙ paths V) := (see p.π₁).map f (unitProbe p)
  obtain ⟨a, ha⟩ := Quotient.exists_rep z
  obtain ⟨F, hF⟩ := a.align (q.pull s.T) (connected (V.obj (s.T.obj ⊥)))
  exact ⟨F, ha.symm.trans (Quotient.sound hF)⟩

/-- The crucial identity. The same selected representatives work in both
returns, despite localization and the change of initial grade under shift. -/
lemma orbit_return (p : Base (paths U)) (q : Base (paths V))
    {f : (Q I).obj U ⟶ (Q I).obj (s.T ⋙ V)}
    {g : (Q I).obj V ⟶ (Q I).obj (s.T ⋙ U)}
    (h : f ≫ (reindex s.T).map g = (Q I).map (s.ret U))
    {F : p.π₁ ⟶ s.T ⋙ q.π₁} {G : q.π₁ ⟶ s.T ⋙ p.π₁}
    (hf : (see p.π₁).map f (unitProbe p) = orbit (p := q.pull s.T) F)
    (hg : (see q.π₁).map g (unitProbe q) = orbit (p := p.pull s.T) G) :
    orbit (p := p.pull s.twice) (F ≫ whiskerLeft s.T G) =
      orbit (p := p.pull s.twice) (s.ret p.π₁) := by
  have ht := afterLoc s.T F g (unitProbe q)
  erw [hg] at ht
  change orbit (p := p.pull s.twice) (F ≫ whiskerLeft s.T G) =
    (see p.π₁).map ((reindex s.T).map g) (orbit (p := q.pull s.T) F) at ht
  erw [← hf] at ht
  refine ht.trans ?_
  change ((see p.π₁).map f ≫ (see p.π₁).map ((reindex s.T).map g)) (unitProbe p) = _
  erw [← Functor.map_comp, h]
  exact see_return s p

lemma of_orbit (s : Delay I) {B : I ⥤ GrpCat.{u}} (p : Base X)
    (F : p.π₁ ⟶ s.T ⋙ B) (G : B ⟶ s.T ⋙ p.π₁)
    (h : orbit (p := p.pull s.twice) (F ≫ whiskerLeft s.T G) =
      orbit (p := p.pull s.twice) (s.ret p.π₁)) :
    ∃ a, s.conjugates F G a := by
  have hr : Rep.Rel (K := p.π₁) (X := s.twice ⋙ X)
      ⟨p.pull s.twice, s.ret p.π₁⟩ ⟨p.pull s.twice, F ≫ whiskerLeft s.T G⟩ :=
    Quotient.exact h.symm
  obtain ⟨u, hu⟩ := hr
  refine ⟨u.symm.at' ⊥, ?_⟩
  intro i v
  have eq := congrArg (fun (k : p.π₁ ⟶ s.twice ⋙ p.π₁) => k.app i v) hu.symm
  let w : p.pt (s.twice.obj i) ⟶ p.pt (s.twice.obj i) := u.at' i
  have ha : p.π₁.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i))) (u.symm.at' ⊥) =
      inv (u.at' i) := u.symm.nat (homOfLE bot_le)
  erw [ha]
  change G.app (s.T.obj i) (F.app i v) =
    (inv w ≫ p.π₁.map (s.arrow i) v) ≫ (inv w)⁻¹
  rw [Groupoid.vertexGroup.inv_eq_inv, IsIso.inv_inv, Category.assoc]
  exact eq

/-- Necessity in Triple (ii), valid for arbitrary spaces and every preorder
with a least element. Only the two first shifted targets need be path connected. -/
theorem Whole.coherent (h : s.Whole U V)
    (p : Base (paths U)) (q : Base (paths V))
    [PathConnectedSpace (U.obj (s.T.obj ⊥))]
    [PathConnectedSpace (V.obj (s.T.obj ⊥))] : s.Coherent p.π₁ q.π₁ := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  obtain ⟨F, hf⟩ := s.align p q f
  obtain ⟨G, hg⟩ := s.align q p g
  obtain ⟨a, ha⟩ := s.of_orbit p F G (orbit_return p q h₁ hf hg)
  obtain ⟨b, hb⟩ := s.of_orbit q G F (orbit_return q p h₂ hg hf)
  exact ⟨F, G, a, b, ha, hb⟩

lemma conjugates.exact_of_trivial {A B : I ⥤ GrpCat.{u}}
    {F : A ⟶ s.T ⋙ B} {G : B ⟶ s.T ⋙ A} {a : A.obj (s.twice.obj ⊥)}
    (h : s.conjugates F G a) (ha : Subsingleton (A.obj (s.twice.obj ⊥))) :
    F ≫ whiskerLeft s.T G = s.ret A := by
  ext i v
  have e := h i v
  rw [ha.elim a 1, map_one, one_mul, inv_one, mul_one] at e
  exact e

theorem Coherent.exact_of_trivial {A B : I ⥤ GrpCat.{u}} (h : s.Coherent A B)
    (ha : Subsingleton (A.obj (s.twice.obj ⊥)))
    (hb : Subsingleton (B.obj (s.twice.obj ⊥))) : s.Exact A B := by
  obtain ⟨F, G, a, b, hf, hg⟩ := h
  exact ⟨F, G, hf.exact_of_trivial ha, hg.exact_of_trivial hb⟩

theorem Whole.anchored (h : s.Whole U V)
    (p : Base (paths U)) (q : Base (paths V))
    [PathConnectedSpace (U.obj (s.T.obj ⊥))]
    [PathConnectedSpace (V.obj (s.T.obj ⊥))]
    [SimplyConnectedSpace (U.obj (s.twice.obj ⊥))]
    [SimplyConnectedSpace (V.obj (s.twice.obj ⊥))] :
    s.Exact p.π₁ q.π₁ := by
  apply (h.coherent p q).exact_of_trivial
  · exact inferInstanceAs (Subsingleton (FundamentalGroup (U.obj (s.twice.obj ⊥))
      (p.pt (s.twice.obj ⊥)).as))
  · exact inferInstanceAs (Subsingleton (FundamentalGroup (V.obj (s.twice.obj ⊥))
      (q.pt (s.twice.obj ⊥)).as))

omit [OrderBot I] in
def basedAt (U : Spaces I) (o : I) (x : U.obj o) : Base (paths (incl o ⋙ U)) :=
  Base.atRoot _ (FundamentalGroupoid.mk x)

omit [OrderBot I] in
/-- Phases, anchoring lemma on a final ray. No condition is imposed on any
index before the ray. The two twice-shifted values can be simply connected. -/
theorem Whole.ray (h : s.Whole U V) (o : I) (x : U.obj o) (y : V.obj o)
    [PathConnectedSpace (U.obj (s.T.obj o))]
    [PathConnectedSpace (V.obj (s.T.obj o))]
    [SimplyConnectedSpace (U.obj (s.twice.obj o))]
    [SimplyConnectedSpace (V.obj (s.twice.obj o))] :
    (s.onRay o).Exact (basedAt U o x).π₁ (basedAt V o y).π₁ := by
  haveI : PathConnectedSpace ((incl o ⋙ U).obj ((s.onRay o).T.obj ⊥)) :=
    inferInstanceAs (PathConnectedSpace (U.obj (s.T.obj o)))
  haveI : PathConnectedSpace ((incl o ⋙ V).obj ((s.onRay o).T.obj ⊥)) :=
    inferInstanceAs (PathConnectedSpace (V.obj (s.T.obj o)))
  haveI : SimplyConnectedSpace ((incl o ⋙ U).obj ((s.onRay o).twice.obj ⊥)) :=
    inferInstanceAs (SimplyConnectedSpace (U.obj (s.twice.obj o)))
  haveI : SimplyConnectedSpace ((incl o ⋙ V).obj ((s.onRay o).twice.obj ⊥)) :=
    inferInstanceAs (SimplyConnectedSpace (V.obj (s.twice.obj o)))
  exact (h.restrict o).anchored (basedAt U o x) (basedAt V o y)

omit [OrderBot I] in
/-- Singletons need only be checked at the first one- and two-step targets.
Their inhabitants come from transport of the two actual initial points. -/
theorem Whole.pointRay (h : s.Whole U V) (o : I) (x : U.obj o) (y : V.obj o)
    (hx : ∀ i, o ≤ i → i ≤ s.twice.obj o → Subsingleton (U.obj i))
    (hy : ∀ i, o ≤ i → i ≤ s.twice.obj o → Subsingleton (V.obj i)) :
    (s.onRay o).Exact (basedAt U o x).π₁ (basedAt V o y).π₁ := by
  have hu (i : I) (hi : o ≤ i) (hj : i ≤ s.twice.obj o) : SimplyConnectedSpace (U.obj i) := by
    haveI : Nonempty (U.obj i) := ⟨U.map (homOfLE hi) x⟩
    haveI := hx i hi hj
    infer_instance
  have hv (i : I) (hi : o ≤ i) (hj : i ≤ s.twice.obj o) : SimplyConnectedSpace (V.obj i) := by
    haveI : Nonempty (V.obj i) := ⟨V.map (homOfLE hi) y⟩
    haveI := hy i hi hj
    infer_instance
  haveI := hu (s.T.obj o) (s.le o) (s.le _)
  haveI := hv (s.T.obj o) (s.le o) (s.le _)
  haveI := hu (s.twice.obj o) (leOfHom (s.arrow o)) le_rfl
  haveI := hv (s.twice.obj o) (leOfHom (s.arrow o)) le_rfl
  exact h.ray o x y

variable {A B A' B' : I ⥤ GrpCat.{u}}

def transfer (e : A ≅ A') (d : B ≅ B') (F : A ⟶ s.T ⋙ B) :
    A' ⟶ s.T ⋙ B' := e.inv ≫ F ≫ whiskerLeft s.T d.hom

omit [OrderBot I] in
lemma transfer_return (e : A ≅ A') (d : B ≅ B') (F : A ⟶ s.T ⋙ B) (G : B ⟶ s.T ⋙ A)
    (i : I) (v : A'.obj i) :
    (transfer (s := s) d e G).app (s.T.obj i) ((transfer (s := s) e d F).app i v) =
      e.hom.app (s.twice.obj i) (G.app (s.T.obj i) (F.app i (e.inv.app i v))) := by
  change e.hom.app _ (G.app _ (d.inv.app (s.T.obj i)
    (d.hom.app (s.T.obj i) (F.app i (e.inv.app i v))))) = _
  rw [show ∀ x, d.inv.app (s.T.obj i) (d.hom.app (s.T.obj i) x) = x from
    fun x => ConcreteCategory.congr_hom (d.hom_inv_id_app (s.T.obj i)) x]
  rfl

omit [OrderBot I] in
theorem Exact.congr (h : s.Exact A B) (e : A ≅ A') (d : B ≅ B') :
    s.Exact A' B' := by
  obtain ⟨F, G, hf, hg⟩ := h
  refine ⟨transfer e d F, transfer d e G, ?_, ?_⟩
  · ext i v
    refine (transfer_return e d F G i v).trans ?_
    have H : G.app (s.T.obj i) (F.app i (e.inv.app i v)) =
        A.map (s.arrow i) (e.inv.app i v) :=
      ConcreteCategory.congr_hom (congrArg (fun k => k.app i) hf) _
    erw [H, e.hom.naturality_apply (s.arrow i)]
    exact congrArg (A'.map (s.arrow i)) (ConcreteCategory.congr_hom (e.inv_hom_id_app i) v)
  · ext i v
    refine (transfer_return d e G F i v).trans ?_
    have H : F.app (s.T.obj i) (G.app i (d.inv.app i v)) =
        B.map (s.arrow i) (d.inv.app i v) :=
      ConcreteCategory.congr_hom (congrArg (fun k => k.app i) hg) _
    erw [H, d.hom.naturality_apply (s.arrow i)]
    exact congrArg (B'.map (s.arrow i)) (ConcreteCategory.congr_hom (d.inv_hom_id_app i) v)

end Delay

end TensorTDA.R3.Bridge
end

