import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Topology.Homotopy.HomotopyGroup


/-!
# Whole-diagram interleavings and fundamental groups

The proof tests a diagram of groupoids against an arbitrary diagram of groups.
A test consists of compatible points and a natural map into their vertex groups,
up to a compatible change of points. The test descends to the localization of
ALL diagrams. Path connectedness is imposed only when aligning selected points.

We multiply arrows in traversal order using Groupoid.vertexGroup. In particular
a path from the new point to the old one acts by prepending the path and
appending its inverse, as in Triple.
-/

open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace TensorTDA.R3.Bridge

universe u
variable {I J : Type u} [Preorder I] [Preorder J]

section Transport

variable {A B C : Grpd.{u,u}}

/-- Push an arrow along a functor, specifying the names of both endpoints. -/
def move (F : A ⟶ B) {x y : A} {x' y' : B}
    (h : F.obj x = x') (k : F.obj y = y') (v : x ⟶ y) : x' ⟶ y' :=
  eqToHom h.symm ≫ F.map v ≫ eqToHom k

lemma move_id {x y : A} (v : x ⟶ y) :
    move (𝟙 A) (x := x) (y := y) rfl rfl v = v := by
  simp [move, Grpd.id_eq_id]

lemma move_unit (F : A ⟶ B) {x : A} {x' : B} (h : F.obj x = x') :
    move F h h (𝟙 x) = 𝟙 x' := by
  subst x'
  simp [move]

lemma move_mul (F : A ⟶ B) {x y z : A} {x' y' z' : B}
    (h : F.obj x = x') (k : F.obj y = y') (l : F.obj z = z')
    (v : x ⟶ y) (w : y ⟶ z) :
    move F h l (v ≫ w) = move F h k v ≫ move F k l w := by
  subst x' y' z'
  simp [move]

lemma move_inv (F : A ⟶ B) {x y : A} {x' y' : B}
    (h : F.obj x = x') (k : F.obj y = y') (v : x ⟶ y) :
    move F k h (inv v) = inv (move F h k v) := by
  subst x' y'
  simp [move]

lemma move_plain (F : A ⟶ B) {x y : A} (v : x ⟶ y) :
    move F (x := x) (y := y) rfl rfl v = F.map v := by
  simp [move]

lemma move_congr {F G : A ⟶ B} (e : F = G) {x y : A} {x' y' : B}
    {h : F.obj x = x'} {k : F.obj y = y'}
    {l : G.obj x = x'} {m : G.obj y = y'} (v : x ⟶ y) :
    move F h k v = move G l m v := by subst G; rfl

lemma move_move (F : A ⟶ B) (G : B ⟶ C) {x y : A} {x' y' : B} {x'' y'' : C}
    (h : F.obj x = x') (k : F.obj y = y') (l : G.obj x' = x'') (m : G.obj y' = y'')
    (v : x ⟶ y) :
    move G l m (move F h k v) =
      move (F ≫ G) ((congrArg G.obj h).trans l) ((congrArg G.obj k).trans m) v := by
  subst x' y' x'' y''
  exact (congrArg (move G rfl rfl) (move_plain F v)).trans
    ((move_plain G (F.map v)).trans (move_plain (F ≫ G) v).symm)

end Transport

variable {X Y Z : I ⥤ Grpd.{u,u}}

/-- A strict choice of compatible basepoints. -/
@[ext] structure Base (X : I ⥤ Grpd.{u,u}) where
  pt (i : I) : X.obj i
  nat : ∀ {i j : I} (d : i ⟶ j), (X.map d).obj (pt i) = pt j

namespace Base

def atRoot [OrderBot I] (X : I ⥤ Grpd.{u,u}) (x : X.obj ⊥) : Base X where
  pt i := (X.map (homOfLE (bot_le : (⊥ : I) ≤ i))).obj x
  nat {i _} d := Functor.congr_obj
    ((X.map_comp (homOfLE (bot_le : (⊥ : I) ≤ i)) d).symm) x

lemma atRoot_bot [OrderBot I] (X : I ⥤ Grpd.{u,u}) (x : X.obj ⊥) :
    (atRoot X x).pt ⊥ = x :=
  Functor.congr_obj (X.map_id ⊥) x

lemma determined [OrderBot I] (p : Base X) : atRoot X (p.pt ⊥) = p := by
  ext i
  exact p.nat (homOfLE bot_le)

def push (p : Base X) (f : X ⟶ Y) : Base Y where
  pt i := (f.app i).obj (p.pt i)
  nat {i j} d := (Functor.congr_obj (f.naturality d).symm (p.pt i)).trans
    (congrArg (f.app j).obj (p.nat d))

def pull (p : Base X) (e : J ⥤ I) : Base (e ⋙ X) where
  pt i := p.pt (e.obj i)
  nat d := p.nat (e.map d)

def π₁ (p : Base X) : I ⥤ GrpCat.{u} where
  obj i := GrpCat.of (p.pt i ⟶ p.pt i)
  map d := GrpCat.ofHom {
    toFun := move (X.map d) (p.nat d) (p.nat d)
    map_one' := move_unit _ _
    map_mul' := move_mul _ _ _ _ }
  map_id i := by
    apply GrpCat.ext
    intro v
    exact (move_congr (X.map_id i) (h := p.nat _) (k := p.nat _) v).trans (move_id v)
  map_comp d e := by
    apply GrpCat.ext
    intro v
    exact (move_congr (X.map_comp d e) (h := p.nat _) (k := p.nat _) (l := (congrArg (X.map e).obj (p.nat d)).trans (p.nat e)) (m := (congrArg (X.map e).obj (p.nat d)).trans (p.nat e)) v).trans
      (move_move _ _ (p.nat d) (p.nat d) (p.nat e) (p.nat e) v).symm

lemma π₁_map (p : Base X) {i j : I} (d : i ⟶ j) (v : p.pt i ⟶ p.pt i) :
    p.π₁.map d v = move (X.map d) (p.nat d) (p.nat d) v := rfl

lemma push_move (p q : Base X) (f : X ⟶ Y) {i j : I} (d : i ⟶ j)
    (v : p.pt i ⟶ q.pt i) :
    move (Y.map d) ((p.push f).nat d) ((q.push f).nat d) ((f.app i).map v) =
      (f.app j).map (move (X.map d) (p.nat d) (q.nat d) v) := by
  rw [← move_plain (f.app i), ← move_plain (f.app j)]
  erw [move_move (f.app i) (Y.map d) rfl rfl ((p.push f).nat d) ((q.push f).nat d) v,
    move_move (X.map d) (f.app j) (p.nat d) (q.nat d) rfl rfl v]
  exact move_congr (f.naturality d).symm _

def induced (p : Base X) (f : X ⟶ Y) : p.π₁ ⟶ (p.push f).π₁ where
  app i := GrpCat.ofHom ((f.app i).mapVertexGroup (p.pt i))
  naturality _ _ d := GrpCat.ext fun v => (push_move p p f d v).symm

/-- A change of basepoints compatible with every structure map. -/
@[ext] structure Track (p q : Base X) where
  at' (i : I) : p.pt i ⟶ q.pt i
  nat : ∀ {i j : I} (d : i ⟶ j),
    move (X.map d) (p.nat d) (q.nat d) (at' i) = at' j

namespace Track

variable {p q r : Base X}

def refl (p : Base X) : Track p p where
  at' i := 𝟙 (p.pt i)
  nat _ := move_unit _ _

def symm (a : Track p q) : Track q p where
  at' i := inv (a.at' i)
  nat d := by rw [move_inv, a.nat]

def seq (a : Track p q) (b : Track q r) : Track p r where
  at' i := a.at' i ≫ b.at' i
  nat d := by rw [move_mul _ _ (q.nat d), a.nat, b.nat]

def push (a : Track p q) (f : X ⟶ Y) : Track (p.push f) (q.push f) where
  at' i := (f.app i).map (a.at' i)
  nat d := by rw [push_move, a.nat]

def pull (a : Track p q) (e : J ⥤ I) : Track (p.pull e) (q.pull e) where
  at' i := a.at' (e.obj i)
  nat d := a.nat (e.map d)

/-- A single initial path suffices even for an infinite multiparameter diagram. -/
def propagate [OrderBot I] (v : p.pt ⊥ ⟶ q.pt ⊥) : Track p q where
  at' i := move (X.map (homOfLE bot_le)) (p.nat _) (q.nat _) v
  nat {i j} d := by
    rw [move_move]
    exact move_congr (X.map_comp _ d).symm _

lemma propagate_bot [OrderBot I] (v : p.pt ⊥ ⟶ q.pt ⊥) :
    (propagate (p := p) (q := q) v).at' ⊥ = v :=
  (move_congr (X.map_id ⊥) (h := p.nat _) (k := q.nat _) v).trans (move_id v)

lemma determined [OrderBot I] (a : Track p q) :
    propagate (p := p) (q := q) (a.at' ⊥) = a := by
  ext i
  exact a.nat (homOfLE bot_le)

/-- Change the base of each vertex group by the transported paths. -/
def changeBase (a : Track p q) : p.π₁ ⟶ q.π₁ where
  app i := GrpCat.ofHom {
    toFun := fun v => inv (a.at' i) ≫ v ≫ a.at' i
    map_one' := by change inv _ ≫ 𝟙 _ ≫ _ = 𝟙 _; simp
    map_mul' := by
      intro v w
      change inv _ ≫ (v ≫ w) ≫ _ = (inv _ ≫ v ≫ _) ≫ inv _ ≫ w ≫ _
      simp }
  naturality i j d := by
    apply GrpCat.ext
    intro v
    change inv (a.at' j) ≫ move (X.map d) (p.nat d) (p.nat d) v ≫ a.at' j =
      move (X.map d) (q.nat d) (q.nat d) (inv (a.at' i) ≫ v ≫ a.at' i)
    rw [move_mul _ _ (p.nat d), move_mul _ _ (p.nat d), move_inv, a.nat]

lemma changeBase_apply (a : Track p q) (i : I) (v : p.pt i ⟶ p.pt i) :
    a.changeBase.app i v = inv (a.at' i) ≫ v ≫ a.at' i := rfl

def iso (a : Track p q) : p.π₁ ≅ q.π₁ where
  hom := a.changeBase
  inv := a.symm.changeBase
  hom_inv_id := by
    ext i v
    change inv (inv (a.at' i)) ≫ (inv (a.at' i) ≫ v ≫ a.at' i) ≫ inv (a.at' i) = v
    simp
  inv_hom_id := by
    ext i v
    change inv (a.at' i) ≫ (inv (inv (a.at' i)) ≫ v ≫ inv (a.at' i)) ≫ a.at' i = v
    simp

end Track
end Base


namespace Base.Track

variable {p q r : Base X}

@[simp] lemma changeBase_refl (p : Base X) :
    (refl p).changeBase = 𝟙 p.π₁ := by
  ext i v
  change inv (𝟙 _) ≫ v ≫ 𝟙 _ = v
  simp

lemma changeBase_seq (a : Track p q) (b : Track q r) :
    (a.seq b).changeBase = a.changeBase ≫ b.changeBase := by
  ext i v
  change inv (a.at' i ≫ b.at' i) ≫ v ≫ a.at' i ≫ b.at' i =
    inv (b.at' i) ≫ (inv (a.at' i) ≫ v ≫ a.at' i) ≫ b.at' i
  simp

lemma changeBase_push (a : Track p q) (f : X ⟶ Y) :
    (p.induced f) ≫ (a.push f).changeBase = a.changeBase ≫ (q.induced f) := by
  ext i v
  change inv ((f.app i).map (a.at' i)) ≫ (f.app i).map v ≫ (f.app i).map (a.at' i) =
    (f.app i).map (inv (a.at' i) ≫ v ≫ a.at' i)
  simp

lemma changeBase_pull (a : Track p q) (e : J ⥤ I) :
    (a.pull e).changeBase = whiskerLeft e a.changeBase := rfl

lemma ext_bot [OrderBot I] {a b : Track p q} (h : a.at' ⊥ = b.at' ⊥) : a = b := by
  rw [← a.determined, ← b.determined, h]

end Base.Track

/-- The two ingredients of an equivalence of groupoids used below. -/
structure EquivOnPaths {A B : Grpd.{u,u}} (F : A ⟶ B) : Prop where
  ess : ∀ y : B, ∃ x : A, Nonempty (F.obj x ⟶ y)
  bij : ∀ x y : A, Function.Bijective (F.map (X := x) (Y := y))

variable {f : X ⟶ Y}

lemma Base.induced_iso (p : Base X) (hf : ∀ i, EquivOnPaths (f.app i)) :
    IsIso (p.induced f) := by
  haveI h (i : I) : IsIso ((p.induced f).app i) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ((hf i).bij _ _)
  exact NatIso.isIso_of_isIso_app _

lemma Base.Track.lift [OrderBot I] (hf : ∀ i, EquivOnPaths (f.app i))
    {p q : Base X} (a : Track (p.push f) (q.push f)) :
    ∃ b : Track p q, b.push f = a := by
  obtain ⟨v, hv⟩ := ((hf ⊥).bij (p.pt ⊥) (q.pt ⊥)).surjective (a.at' ⊥)
  refine ⟨propagate v, ext_bot ?_⟩
  change (f.app ⊥).map ((propagate (p := p) (q := q) v).at' ⊥) = a.at' ⊥
  rw [propagate_bot, hv]

lemma Base.lift [OrderBot I] (hf : ∀ i, EquivOnPaths (f.app i)) (q : Base Y) :
    ∃ p : Base X, Nonempty (Track (p.push f) q) := by
  obtain ⟨x, ⟨v⟩⟩ := (hf ⊥).ess (q.pt ⊥)
  refine ⟨atRoot X x, ⟨Track.propagate ?_⟩⟩
  exact eqToHom (congrArg (f.app ⊥).obj (atRoot_bot X x)) ≫ v

/-- A probe by an arbitrary group diagram K. -/
structure Rep (K : I ⥤ GrpCat.{u}) (X : I ⥤ Grpd.{u,u}) where
  base : Base X
  leg : K ⟶ base.π₁

namespace Rep
variable {K : I ⥤ GrpCat.{u}} {L : J ⥤ GrpCat.{u}}

def Rel (a b : Rep K X) : Prop :=
  ∃ u : Base.Track a.base b.base, a.leg ≫ u.changeBase = b.leg

instance repSetoid (K : I ⥤ GrpCat.{u}) (X : I ⥤ Grpd.{u,u}) : Setoid (Rep K X) where
  r := Rel
  iseqv := by
    constructor
    · exact fun a => ⟨Base.Track.refl a.base, by simp⟩
    · rintro a b ⟨u, h⟩
      refine ⟨u.symm, ?_⟩
      rw [← h, Category.assoc, show u.changeBase ≫ u.symm.changeBase = 𝟙 _ from
        u.iso.hom_inv_id, Category.comp_id]
    · rintro a b c ⟨u, h⟩ ⟨v, l⟩
      exact ⟨u.seq v, by rw [Base.Track.changeBase_seq, ← Category.assoc, h, l]⟩

def push (a : Rep K X) (f : X ⟶ Y) : Rep K Y :=
  ⟨a.base.push f, a.leg ≫ a.base.induced f⟩

lemma push_rel {a b : Rep K X} (h : Rel a b) (f : X ⟶ Y) : Rel (a.push f) (b.push f) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.push f, ?_⟩
  dsimp only [push]
  rw [Category.assoc, Base.Track.changeBase_push, ← Category.assoc, hu]

def pull (a : Rep K X) (e : J ⥤ I) (l : L ⟶ e ⋙ K) : Rep L (e ⋙ X) :=
  ⟨a.base.pull e, l ≫ whiskerLeft e a.leg⟩

lemma pull_rel {a b : Rep K X} (h : Rel a b) (e : J ⥤ I) (l : L ⟶ e ⋙ K) :
    Rel (a.pull e l) (b.pull e l) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.pull e, ?_⟩
  dsimp only [pull]
  change (l ≫ whiskerLeft e a.leg) ≫ whiskerLeft e u.changeBase = l ≫ whiskerLeft e b.leg
  rw [Category.assoc, ← whiskerLeft_comp, hu]

lemma pull_push (a : Rep K X) (f : X ⟶ Y) (e : J ⥤ I) (l : L ⟶ e ⋙ K) :
    (a.push f).pull e l = (a.pull e l).push (whiskerLeft e f) := rfl

lemma push_reflects [OrderBot I] (hf : ∀ i, EquivOnPaths (f.app i))
    {a b : Rep K X} (h : Rel (a.push f) (b.push f)) : Rel a b := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := Base.Track.lift hf (p := a.base) (q := b.base) u
  haveI := b.base.induced_iso hf
  refine ⟨v, (cancel_mono (b.base.induced f)).mp ?_⟩
  dsimp only [push] at hu
  rw [Category.assoc, ← v.changeBase_push, ← Category.assoc, hv]
  exact hu

lemma push_surj [OrderBot I] (hf : ∀ i, EquivOnPaths (f.app i)) (b : Rep K Y) :
    ∃ a : Rep K X, Rel (a.push f) b := by
  obtain ⟨p, ⟨u⟩⟩ := Base.lift hf b.base
  haveI := p.induced_iso hf
  refine ⟨⟨p, b.leg ≫ u.iso.inv ≫ inv (p.induced f)⟩, u, ?_⟩
  change ((b.leg ≫ u.iso.inv ≫ inv (p.induced f)) ≫ p.induced f) ≫ u.iso.hom = b.leg
  simp

/-- Change the output point without changing the orbit of the test. -/
lemma align [OrderBot I] (a : Rep K X) (p : Base X)
    (hc : ∀ x y : X.obj ⊥, Nonempty (x ⟶ y)) :
    ∃ l : K ⟶ p.π₁, Rel a ⟨p, l⟩ := by
  obtain ⟨v⟩ := hc (a.base.pt ⊥) (p.pt ⊥)
  let u := Base.Track.propagate (p := a.base) (q := p) v
  exact ⟨a.leg ≫ u.changeBase, u, rfl⟩

end Rep

abbrev Orbit (K : I ⥤ GrpCat.{u}) (X : I ⥤ Grpd.{u,u}) :=
  Quotient (Rep.repSetoid K X)

def orbit {K : I ⥤ GrpCat.{u}} {p : Base X} (l : K ⟶ p.π₁) : Orbit K X :=
  Quotient.mk _ ⟨p, l⟩

def test (K : I ⥤ GrpCat.{u}) : (I ⥤ Grpd.{u,u}) ⥤ Type u where
  obj X := Orbit K X
  map f := ↾(Quotient.map (fun a => a.push f) fun _ _ h => Rep.push_rel h f)
  map_id X := by
    ext a
    obtain ⟨r⟩ := a
    rfl
  map_comp f g := by
    ext a
    obtain ⟨r⟩ := a
    rfl

lemma test_inverts [OrderBot I] (K : I ⥤ GrpCat.{u}) (hf : ∀ i, EquivOnPaths (f.app i)) :
    IsIso ((test K).map f) := by
  apply (isIso_iff_bijective _).mpr
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound (Rep.push_reflects hf (a := a) (b := b) (Quotient.exact h))
  · rintro ⟨b⟩
    obtain ⟨a, ha⟩ := Rep.push_surj hf b
    exact ⟨Quotient.mk _ a, Quotient.sound ha⟩

def restrictTest {K : I ⥤ GrpCat.{u}} {L : J ⥤ GrpCat.{u}}
    (e : J ⥤ I) (l : L ⟶ e ⋙ K) : test K ⟶ (whiskeringLeft _ _ _).obj e ⋙ test L where
  app _ := ↾(Quotient.map (fun a => a.pull e l) fun _ _ h => Rep.pull_rel h e l)
  naturality _ _ f := by
    ext a
    obtain ⟨r⟩ := a
    rfl


/-! The topological weak equivalences. The map on cubes is postcomposition
on classes of loops relative to the entire boundary. -/

section Spaces

variable {U V : TopCat.{u}}

def components (f : U ⟶ V) : ZerothHomotopy U → ZerothHomotopy V :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    fun _ _ p => ZerothHomotopy.sound (p.map f.hom.continuous)

def cubes (f : U ⟶ V) (x : U) (n : ℕ) :
    HomotopyGroup.Pi n U x → HomotopyGroup.Pi n V (f x) :=
  Quotient.map (sa := GenLoop.Homotopic.setoid (Fin n) x)
    (sb := GenLoop.Homotopic.setoid (Fin n) (f x))
    (fun p => ⟨f.hom.comp p.val, fun y hy => congrArg f.hom (p.property y hy)⟩)
    fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f.hom

/-- Bijective on path components and all positive homotopy groups at all points. -/
def Weak (f : U ⟶ V) : Prop :=
  Function.Bijective (components f) ∧
    ∀ (x : U) (n : ℕ), Function.Bijective (cubes f x (n+1))

lemma piOne_square (f : U ⟶ V) (x : U) (a : HomotopyGroup.Pi 1 U x) :
    HomotopyGroup.pi1EquivFundamentalGroup (cubes f x 1 a) =
      FundamentalGroup.map f.hom x (HomotopyGroup.pi1EquivFundamentalGroup a) := by
  obtain ⟨p⟩ := a
  rfl

lemma Weak.bijective_π₁ {f : U ⟶ V} (hf : Weak f) (x : U) :
    Function.Bijective (FundamentalGroup.map f.hom x) := by
  let e := HomotopyGroup.pi1EquivFundamentalGroup (X := U) (x := x)
  let d := HomotopyGroup.pi1EquivFundamentalGroup (X := V) (x := f x)
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact congrArg e ((hf.2 x 0).injective (d.injective
      ((piOne_square f x a).trans (h.trans (piOne_square f x b).symm))))
  · intro b
    obtain ⟨b, rfl⟩ := d.surjective b
    obtain ⟨a, ha⟩ := (hf.2 x 0).surjective b
    exact ⟨e a, (piOne_square f x a).symm.trans (congrArg d ha)⟩

/-- In a groupoid, bijection on each vertex group and reflection of
connected components give bijection on every hom-set. -/
lemma allPaths {A B : Grpd.{u,u}} (F : A ⟶ B)
    (hl : ∀ x : A, Function.Bijective (F.map (X := x) (Y := x)))
    (hc : ∀ x y : A, (F.obj x ⟶ F.obj y) → Nonempty (x ⟶ y)) (x y : A) :
    Function.Bijective (F.map (X := x) (Y := y)) := by
  constructor
  · intro a b e
    have key : a ≫ inv b = 𝟙 x := (hl x).injective (by simp [e])
    simpa using congrArg (fun v => v ≫ b) key
  · intro a
    obtain ⟨b⟩ := hc x y a
    obtain ⟨c, h⟩ := (hl x).surjective (a ≫ inv (F.map b))
    exact ⟨c ≫ b, by simp [h]⟩

abbrev piG : TopCat.{u} ⥤ Grpd.{u,u} :=
  FundamentalGroupoid.fundamentalGroupoidFunctor

lemma Weak.paths {f : U ⟶ V} (hf : Weak f) : EquivOnPaths (piG.map f) where
  ess y := by
    obtain ⟨c, hc⟩ := hf.1.surjective (ZerothHomotopy.mk y.as)
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    have e : ZerothHomotopy.mk (f x) = ZerothHomotopy.mk y.as := hc
    have h : Joined (f x) y.as := Quotient.exact e
    exact ⟨FundamentalGroupoid.mk x, ⟨Path.Homotopic.Quotient.mk h.somePath⟩⟩
  bij := allPaths _ (fun x => hf.bijective_π₁ x.as) (by
    intro x y v
    have h : Joined x.as y.as := Quotient.exact (hf.1.injective
      (a₁ := ZerothHomotopy.mk x.as) (a₂ := ZerothHomotopy.mk y.as)
      (ZerothHomotopy.sound (FundamentalGroupoid.toPath v).out))
    exact ⟨Path.Homotopic.Quotient.mk h.somePath⟩)

lemma connected (U : TopCat.{u}) [PathConnectedSpace U] (x y : piG.obj U) :
    Nonempty (x ⟶ y) :=
  ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x.as y.as)⟩

end Spaces


/-! Localization of *all* diagrams, including diagrams with empty values.
Precomposition descends strictly on the objects of the constructed localization. -/

open Localization.Construction

abbrev Spaces (I : Type u) [Preorder I] := I ⥤ TopCat.{u}

def W (I : Type u) [Preorder I] : MorphismProperty (Spaces I) :=
  fun _ _ f => ∀ i, Weak (f.app i)

abbrev Ho (I : Type u) [Preorder I] := (W I).Localization
abbrev Q (I : Type u) [Preorder I] := (W I).Q

variable {D : Type*} [Category* D]

lemma lift_map (F : Spaces I ⥤ D) (hF : (W I).IsInvertedBy F)
    {U V : Spaces I} (f : U ⟶ V) :
    (lift F hF).map ((Q I).map f) = F.map f := by
  have h := Functor.congr_hom (fac F hF) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

def reindex (e : I ⥤ J) : Ho J ⥤ Ho I :=
  lift ((whiskeringLeft _ _ _).obj e ⋙ Q I)
    (fun _ _ f hf => (W I).Q_inverts (whiskerLeft e f) (fun i => hf (e.obj i)))

lemma reindex_map (e : I ⥤ J) {U V : Spaces J} (f : U ⟶ V) :
    (reindex e).map ((Q J).map f) = (Q I).map (whiskerLeft e f) :=
  lift_map _ _ f

lemma reindex_comp {H : Type u} [Preorder H] (e : I ⥤ J) (d : J ⥤ H) :
    reindex d ⋙ reindex e = reindex (e ⋙ d) := by
  apply uniq
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [Functor.comp_map, reindex_map]
  rfl

lemma reindex_comp_map {H : Type u} [Preorder H] (e : I ⥤ J) (d : J ⥤ H)
    {U V : Spaces H} (f : (Q H).obj U ⟶ (Q H).obj V) :
    (reindex e).map ((reindex d).map f) = (reindex (e ⋙ d)).map f := by
  have h := Functor.congr_hom (reindex_comp e d) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

/-- No additivity or discreteness of the time parameter is needed. -/
structure Delay (I : Type u) [Preorder I] where
  step : I →o I
  le : ∀ i, i ≤ step i

namespace Delay

abbrev T (s : Delay I) : I ⥤ I := s.step.toFunctor
abbrev twice (s : Delay I) : I ⥤ I := s.T ⋙ s.T

def arrow (s : Delay I) (i : I) : i ⟶ s.twice.obj i :=
  homOfLE ((s.le i).trans (s.le (s.step i)))

def ret (s : Delay I) (U : I ⥤ D) : U ⟶ s.T ⋙ s.T ⋙ U where
  app i := U.map (s.arrow i)
  naturality i j d := by
    change U.map d ≫ U.map (s.arrow j) = U.map (s.arrow i) ≫ U.map (s.twice.map d)
    rw [← U.map_comp, ← U.map_comp]
    rfl

/-- Interleaving in the localization of whole diagrams, with the shift
itself induced by localization. No representatives or homotopies are given. -/
def Whole (s : Delay I) (U V : Spaces I) : Prop :=
  ∃ (f : (Q I).obj U ⟶ (Q I).obj (s.T ⋙ V))
    (g : (Q I).obj V ⟶ (Q I).obj (s.T ⋙ U)),
    f ≫ (reindex s.T).map g = (Q I).map (s.ret U) ∧
    g ≫ (reindex s.T).map f = (Q I).map (s.ret V)

def incl (o : I) : Set.Ici o ⥤ I :=
  (⟨Subtype.val, fun _ _ h => h⟩ : Set.Ici o →o I).toFunctor

def onRay (s : Delay I) (o : I) : Delay (Set.Ici o) where
  step := ⟨fun i => ⟨s.step i.val, i.property.trans (s.le _)⟩, fun _ _ h => s.step.monotone h⟩
  le i := s.le i.val

lemma restrict_map (s : Delay I) (o : I) {U V : Spaces I}
    (f : (Q I).obj U ⟶ (Q I).obj V) :
    (reindex (incl o)).map ((reindex s.T).map f) =
      (reindex (s.onRay o).T).map ((reindex (incl o)).map f) := by
  rw [reindex_comp_map, reindex_comp_map]
  rfl

theorem Whole.restrict {s : Delay I} {U V : Spaces I} (h : s.Whole U V) (o : I) :
    (s.onRay o).Whole (incl o ⋙ U) (incl o ⋙ V) := by
  obtain ⟨f, g, hf, hg⟩ := h
  refine ⟨(reindex (incl o)).map f, (reindex (incl o)).map g, ?_, ?_⟩
  · have ht := congrArg (reindex (incl o)).map hf
    erw [Functor.map_comp, restrict_map s o g, reindex_map] at ht
    exact ht
  · have ht := congrArg (reindex (incl o)).map hg
    erw [Functor.map_comp, restrict_map s o f, reindex_map] at ht
    exact ht

end Delay

abbrev paths (U : Spaces I) : I ⥤ Grpd.{u,u} := U ⋙ piG
abbrev onPaths {U V : Spaces I} (f : U ⟶ V) : paths U ⟶ paths V := whiskerRight f piG

variable [OrderBot I]

def probes (K : I ⥤ GrpCat.{u}) : Spaces I ⥤ Type u :=
  (whiskeringRight _ _ _).obj piG ⋙ test K

theorem probes_invert (K : I ⥤ GrpCat.{u}) : (W I).IsInvertedBy (probes K) :=
  fun _ _ f hf => test_inverts (f := onPaths f) K (fun i => (hf i).paths)

def see (K : I ⥤ GrpCat.{u}) : Ho I ⥤ Type u :=
  lift (probes K) (probes_invert K)

lemma see_map (K : I ⥤ GrpCat.{u}) {U V : Spaces I} (f : U ⟶ V) :
    (see K).map ((Q I).map f) = (test K).map (onPaths f) :=
  lift_map (probes K) _ _

variable {K L : I ⥤ GrpCat.{u}}

def beforeLoc (e : I ⥤ I) (l : L ⟶ e ⋙ K) :
    Q I ⋙ see K ⟶ Q I ⋙ reindex e ⋙ see L where
  app U := (restrictTest e l).app (paths U)
  naturality U V f := by
    erw [Functor.comp_map, Functor.comp_map, Functor.comp_map, reindex_map, see_map, see_map]
    exact (restrictTest e l).naturality (onPaths f)

/-- Reindexing the probe and precomposing its leg commute with every
localized morphism. This is the compatibility needed for shifted returns. -/
lemma afterLoc (e : I ⥤ I) (l : L ⟶ e ⋙ K)
    {U V : Spaces I} (f : (Q I).obj U ⟶ (Q I).obj V)
    (a : Orbit K (paths U)) :
    (restrictTest e l).app (paths V) ((see K).map f a) =
      (see L).map ((reindex e).map f) ((restrictTest e l).app (paths U) a) := by
  have h := (natTransExtension (beforeLoc e l)).naturality_apply f a
  rw [natTransExtension_app, natTransExtension_app, NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h


end TensorTDA.R3.Bridge
end

