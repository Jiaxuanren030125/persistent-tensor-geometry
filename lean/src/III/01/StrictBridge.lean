import Bridge

/-!
# Strict interleavings

Two strict equalities of space maps give a further pair of equations on
the conjugating *elements*. This file keeps track of that extra information.
-/

open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace TensorTDA.R3.Bridge

universe u
variable {I : Type u} [Preorder I]

namespace Delay

variable {s : Delay I} {X Y : I ⥤ Grpd.{u,u}}
  {p : Base X} {q : Base Y}

/-- A genuine comparison on the given diagrams. -/
def Strict {D : Type*} [Category* D] (s : Delay I) (U V : I ⥤ D) : Prop :=
  ∃ (f : U ⟶ s.T ⋙ V) (g : V ⟶ s.T ⋙ U),
    f ≫ whiskerLeft s.T g = s.ret U ∧ g ≫ whiskerLeft s.T f = s.ret V

variable {A B : I ⥤ GrpCat.{u}}

/-- The additional condition from Triple (iii). The conjugators are fixed
before testing either three-step equation. -/
def Compatible [OrderBot I] (s : Delay I) (A B : I ⥤ GrpCat.{u}) : Prop :=
  ∃ (F : A ⟶ s.T ⋙ B) (G : B ⟶ s.T ⋙ A)
    (a : A.obj (s.twice.obj ⊥)) (b : B.obj (s.twice.obj ⊥)),
    s.conjugates F G a ∧ s.conjugates G F b ∧
    F.app (s.twice.obj ⊥) a = B.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ s.T.obj ⊥))) b ∧
    G.app (s.twice.obj ⊥) b = A.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ s.T.obj ⊥))) a

theorem Compatible.coherent [OrderBot I] (h : s.Compatible A B) : s.Coherent A B := by
  obtain ⟨F, G, a, b, h₁, h₂, _⟩ := h
  exact ⟨F, G, a, b, h₁, h₂⟩

section StrictMaps

variable {f : X ⟶ s.T ⋙ Y} {g : Y ⟶ s.T ⋙ X}

/-- Tracks are oriented from the actual image to the chosen target. -/
def cross (f : X ⟶ s.T ⋙ Y) (u : Base.Track (p.push f) (q.pull s.T)) :
    p.π₁ ⟶ s.T ⋙ q.π₁ := p.induced f ≫ u.changeBase

def chained (u : Base.Track (p.push f) (q.pull s.T)) (v : Base.Track (q.push g) (p.pull s.T)) :
    Base.Track (p.push (f ≫ whiskerLeft s.T g)) (p.pull s.twice) :=
  (u.push (whiskerLeft s.T g)).seq (v.pull s.T)

private lemma pair_eq {A B : Grpd.{u,u}} (L : A ⟶ B) {x y : A} {z : B}
    (u : x ⟶ y) (v : L.obj y ⟶ z) (a : x ⟶ x) :
    inv v ≫ L.map (inv u ≫ a ≫ u) ≫ v = inv (L.map u ≫ v) ≫ L.map a ≫ L.map u ≫ v := by
  simp only [Functor.map_comp, Functor.map_inv, IsIso.inv_comp, Category.assoc]

lemma cross_pair (u : Base.Track (p.push f) (q.pull s.T)) (v : Base.Track (q.push g) (p.pull s.T)) :
    cross f u ≫ whiskerLeft s.T (cross g v) =
      p.induced (f ≫ whiskerLeft s.T g) ≫ (chained u v).changeBase := by
  ext i z
  let j := s.T.obj i
  exact pair_eq (g.app j) (u.at' i) (v.at' j) ((f.app i).map z)

def close (s : Delay I) (p : Base X) {w : X ⟶ s.twice ⋙ X} (h : w = s.ret X) :
    Base.Track (p.push w) (p.pull s.twice) where
  at' i := eqToHom ((Functor.congr_obj (congrArg (fun k => k.app i) h) (p.pt i)).trans
    (p.nat (s.arrow i)))
  nat d := by
    unfold move
    rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

lemma close_based (s : Delay I) (p : Base X) {w : X ⟶ s.twice ⋙ X} (h : w = s.ret X) :
    p.induced w ≫ (s.close p h).changeBase = s.ret p.π₁ := by
  subst w
  exact s.ret_based p

/-- The discrepancy between the change of points used by the comparison
and the canonical change along the return. -/
def loopTrack (u : Base.Track (p.push f) (q.pull s.T)) (v : Base.Track (q.push g) (p.pull s.T))
    (h : f ≫ whiskerLeft s.T g = s.ret X) : Base.Track (p.pull s.twice) (p.pull s.twice) :=
  (chained u v).symm.seq (s.close p h)

lemma strict_returns [OrderBot I]
    (u : Base.Track (p.push f) (q.pull s.T)) (v : Base.Track (q.push g) (p.pull s.T))
    (h : f ≫ whiskerLeft s.T g = s.ret X) :
    s.conjugates (cross f u) (cross g v) ((loopTrack u v h).at' ⊥) := by
  let t := loopTrack u v h
  have key : cross f u ≫ whiskerLeft s.T (cross g v) = s.ret p.π₁ ≫ t.symm.changeBase := by
    erw [cross_pair, ← s.close_based p h, Category.assoc]
    congr 1
    erw [← Base.Track.changeBase_seq]
    apply congrArg Base.Track.changeBase
    ext i
    change (chained u v).at' i = (s.close p h).at' i ≫
      inv (inv ((chained u v).at' i) ≫ (s.close p h).at' i)
    simp
    exact (IsIso.hom_inv_id_assoc _ _).symm
  intro i z
  have he := congrArg (fun (k : p.π₁ ⟶ s.twice ⋙ p.π₁) => k.app i z) key
  have ha : p.π₁.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i))) (t.at' ⊥) =
      t.at' i := t.nat (homOfLE bot_le)
  erw [ha]
  refine he.trans ?_
  let w : p.pt (s.twice.obj i) ⟶ p.pt (s.twice.obj i) := t.at' i
  change inv (inv w) ≫ p.π₁.map (s.arrow i) z ≫ inv w =
    (w ≫ p.π₁.map (s.arrow i) z) ≫ w⁻¹
  rw [Groupoid.vertexGroup.inv_eq_inv, IsIso.inv_inv, Category.assoc]


/-- A square in which the two ways of expressing the functor have
different endpoint equalities. -/
lemma move_square {A B : Grpd.{u,u}} {F G : A ⟶ B} (e : F = G)
    {x y : A} {x' y' : B} {h : F.obj x = x'} {k : F.obj y = y'}
    {l : G.obj x = x'} {m : G.obj y = y'} {v : x ⟶ y} {w : x' ⟶ y'}
    (he : move G l m v = w) :
    eqToHom h ≫ w = F.map v ≫ eqToHom k := by
  have hv : move F h k v = w := (move_congr e (l := l) (m := m) v).trans he
  rw [← hv]
  simp [move]

lemma close_square (u : Base.Track (p.push f) (q.pull s.T))
    (h : f ≫ whiskerLeft s.T g = s.ret X) (k : g ≫ whiskerLeft s.T f = s.ret Y) (i : I) :
    (f.app (s.twice.obj i)).map ((s.close p h).at' i) ≫ u.at' (s.twice.obj i) =
      (f.app (s.twice.obj i)).map ((g.app (s.T.obj i)).map (u.at' i)) ≫
        (s.close q k).at' (s.T.obj i) := by
  have hk : g.app (s.T.obj i) ≫ f.app (s.twice.obj i) = Y.map (s.T.map (s.arrow i)) :=
    congrArg (fun a => a.app (s.T.obj i)) k
  dsimp only [close]
  erw [eqToHom_map]
  exact move_square hk (u.nat (s.arrow i))

private lemma cancel_tail {A B : Grpd.{u,u}} (L : A ⟶ B)
    {x y z : A} {d : B} (r : x ⟶ y) (t : y ⟶ z) (w : L.obj z ⟶ d)
    (a : x ⟶ z) (b : L.obj y ⟶ d) (hw : L.map a ≫ w = L.map r ≫ b) :
    inv w ≫ L.map (inv (r ≫ t) ≫ a) ≫ w = inv (L.map t ≫ w) ≫ b := by
  rw [Functor.map_comp, Category.assoc (L.map _), hw]
  simp only [IsIso.inv_comp, Functor.map_comp, Functor.map_inv,
    Category.assoc, IsIso.inv_hom_id_assoc]

/-- At three shifts the strict return identifies the terminal paths,
so the two conjugating elements themselves correspond. -/
lemma cross_loop (u : Base.Track (p.push f) (q.pull s.T))
    (v : Base.Track (q.push g) (p.pull s.T))
    (h : f ≫ whiskerLeft s.T g = s.ret X) (k : g ≫ whiskerLeft s.T f = s.ret Y) (i : I) :
    (cross f u).app (s.twice.obj i) ((loopTrack u v h).at' i) =
      (loopTrack v u k).at' (s.T.obj i) := by
  let L := f.app (s.twice.obj i)
  let r := (g.app (s.T.obj i)).map (u.at' i)
  let t := v.at' (s.T.obj i)
  let w := u.at' (s.twice.obj i)
  let a := (s.close p h).at' i
  let b := (s.close q k).at' (s.T.obj i)
  have hw : L.map a ≫ w = L.map r ≫ b := close_square u h k i
  exact cancel_tail L r t w a b hw

theorem strict_compatible [OrderBot I] (u : Base.Track (p.push f) (q.pull s.T))
    (v : Base.Track (q.push g) (p.pull s.T))
    (h : f ≫ whiskerLeft s.T g = s.ret X) (k : g ≫ whiskerLeft s.T f = s.ret Y) :
    s.Compatible p.π₁ q.π₁ := by
  refine ⟨cross f u, cross g v, (loopTrack u v h).at' ⊥, (loopTrack v u k).at' ⊥,
    strict_returns u v h, strict_returns v u k, ?_, ?_⟩
  · exact (cross_loop u v h k ⊥).trans ((loopTrack v u k).nat (homOfLE bot_le)).symm
  · exact (cross_loop v u k h ⊥).trans ((loopTrack u v h).nat (homOfLE bot_le)).symm

end StrictMaps

variable {U V : Spaces I}

theorem Strict.toPaths (h : s.Strict U V) : s.Strict (paths U) (paths V) := by
  obtain ⟨f, g, hf, hg⟩ := h
  refine ⟨onPaths f, onPaths g, ?_, ?_⟩
  · exact (whiskerRight_comp f (whiskerLeft s.T g) piG).symm.trans
      (congrArg (fun w => whiskerRight w piG) hf)
  · exact (whiskerRight_comp g (whiskerLeft s.T f) piG).symm.trans
      (congrArg (fun w => whiskerRight w piG) hg)

theorem Strict.compatible [OrderBot I] (h : s.Strict U V)
    (p : Base (paths U)) (q : Base (paths V))
    [PathConnectedSpace (U.obj (s.T.obj ⊥))]
    [PathConnectedSpace (V.obj (s.T.obj ⊥))] : s.Compatible p.π₁ q.π₁ := by
  obtain ⟨f, g, hf, hg⟩ := h.toPaths
  obtain ⟨u⟩ := connected (V.obj (s.T.obj ⊥)) ((p.push f).pt ⊥) ((q.pull s.T).pt ⊥)
  obtain ⟨v⟩ := connected (U.obj (s.T.obj ⊥)) ((q.push g).pt ⊥) ((p.pull s.T).pt ⊥)
  exact strict_compatible (p := p) (q := q) (Base.Track.propagate u) (Base.Track.propagate v) hf hg

end Delay

end TensorTDA.R3.Bridge
end

