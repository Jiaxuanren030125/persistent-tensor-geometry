import Comparison

/-!
# The whole-diagram test is also sufficient for the array models

A natural family of conjugating elements produces a diagram homotopy
through the explicit equivariant interpolation. No realization theorem
for arbitrary homotopy one-types is used.
-/

noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace TensorTDA.R3

open Bridge

variable {J : Type} [Preorder J]

namespace Bridge.Cylinder

def cyl : TopCat.{0} ⥤ TopCat.{0} where
  obj X := space X
  map f := TopCat.ofHom (ContinuousMap.fst.prodMk (f.hom.comp ContinuousMap.snd))
  map_id _ := rfl
  map_comp _ _ := rfl

def endIn (U : Spaces J) (t : unitInterval) : U ⟶ U ⋙ cyl where
  app _ := ins _ t
  naturality _ _ _ := rfl

def out (U : Spaces J) : U ⋙ cyl ⟶ U where
  app _ := pr _
  naturality _ _ _ := rfl

lemma ends (U : Spaces J) : (Q J).map (endIn U 0) = (Q J).map (endIn U 1) := by
  haveI := (W J).Q_inverts (out U) (fun i => weak_pr (U.obj i))
  apply (cancel_mono ((Q J).map (out U))).mp
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

lemma through_cylinder {U V : Spaces J} {f g : U ⟶ V} (H K : U ⋙ cyl ⟶ V)
    (hf : endIn U 0 ≫ H = f) (hg : endIn U 0 ≫ K = g)
    (hk : endIn U 1 ≫ H = endIn U 1 ≫ K) :
    (Q J).map f = (Q J).map g := by
  rw [← hf, ← hg, Functor.map_comp, Functor.map_comp, ends, ← Functor.map_comp,
    ← Functor.map_comp, hk]

end Bridge.Cylinder

namespace ArrayModel

open Bridge.Cylinder

variable {A D : J ⥤ GrpCat.{0}} {F G : A ⟶ D}

/-- An equivariant lift of a natural family, coherent on the nose. -/
structure Lift (F : A ⟶ D) where
  app (j : J) : C(E (A.obj j), E (D.obj j))
  smul : ∀ j (g : A.obj j) x, app j (g • x) = F.app j g • app j x
  natural : ∀ {i j : J} (d : i ⟶ j) x,
    app j (push (A.map d).hom x) = push (D.map d).hom (app i x)

def firstLift (F : A ⟶ D) : Lift F where
  app i := ⟨push (F.app i).hom, continuous_push _⟩
  smul i := push_smul _
  natural {i j} d x := by
    change push (F.app j).hom (push (A.map d).hom x) =
      push (D.map d).hom (push (F.app i).hom x)
    rw [push_comp, push_comp]
    exact congrArg (fun f : A.obj i → D.obj j => push f x) (funext (F.naturality_apply d))

def secondLift (F G : A ⟶ D) (c : ∀ i, D.obj i)
    (hc : ∀ {i j} (d : i ⟶ j), D.map d (c i) = c j)
    (hg : ∀ i (x : A.obj i), F.app i x * c i = c i * G.app i x) : Lift F where
  app i := ⟨fun x => c i • (firstLift G).app i x,
    (continuous_const_smul _).comp ((firstLift G).app i).continuous⟩
  smul i a x := by
    change c i • (firstLift G).app i (a • x) = F.app i a • c i • (firstLift G).app i x
    rw [Lift.smul, ← mul_smul, ← mul_smul, hg]
  natural {i j} d x := by
    change c j • (firstLift G).app j (push (A.map d).hom x) =
      push (D.map d).hom (c i • (firstLift G).app i x)
    rw [Lift.natural, push_smul]
    erw [hc d]

def moveAlong (a b : Lift F) : (A ⋙ model) ⋙ cyl ⟶ D ⋙ model where
  app i := TopCat.ofHom (sweep (F.app i).hom (a.app i) (b.app i) (a.smul i) (b.smul i))
  naturality i j d := by
    apply TopCat.ext
    rintro ⟨t, ⟨x⟩⟩
    change proj (mix t (a.app j (push (A.map d).hom x)) (b.app j (push (A.map d).hom x))) =
      proj (push (D.map d).hom (mix t (a.app i x) (b.app i x)))
    rw [a.natural, b.natural]
    rfl

lemma conjugate_localized (F G : A ⟶ D) (c : ∀ i, D.obj i)
    (hc : ∀ {i j} (d : i ⟶ j), D.map d (c i) = c j)
    (hg : ∀ i (x : A.obj i), F.app i x * c i = c i * G.app i x) :
    (Q J).map (whiskerRight F model) = (Q J).map (whiskerRight G model) := by
  let a := firstLift F
  let b := secondLift F G c hc hg
  refine through_cylinder (moveAlong a b) (moveAlong b b) ?_ ?_ ?_
  · apply NatTrans.ext
    funext i
    apply TopCat.ext
    rintro ⟨x⟩
    exact congrArg proj (mix_zero (a.app i x) (b.app i x))
  · apply NatTrans.ext
    funext i
    apply TopCat.ext
    rintro ⟨x⟩
    exact (congrArg proj (mix_zero (b.app i x) (b.app i x))).trans
      (cover.map_smul (c i) (e := push (G.app i).hom x))
  · apply NatTrans.ext
    funext i
    apply TopCat.ext
    rintro ⟨x⟩
    exact congrArg proj (mix_one (a.app i x) (b.app i x) (b.app i x))

variable [OrderBot J] {s : Delay J}

lemma localized_return {F : A ⟶ s.T ⋙ D} {G : D ⟶ s.T ⋙ A}
    {a : A.obj (s.twice.obj ⊥)} (h : s.conjugates F G a) :
    (Q J).map (whiskerRight F model) ≫ (reindex s.T).map ((Q J).map (whiskerRight G model)) =
      (Q J).map (s.ret (A ⋙ model)) := by
  let c (i : J) : (s.T ⋙ s.T ⋙ A).obj i := A.map (s.twice.map (homOfLE (bot_le : (⊥ : J) ≤ i))) a
  have hc {i j : J} (d : i ⟶ j) : (s.twice ⋙ A).map d (c i) = c j := by
    change A.map (s.twice.map d) (A.map _ a) = _
    rw [← GrpCat.comp_apply, ← A.map_comp]
    rfl
  have hg (i : J) (x : A.obj i) :
      (F ≫ whiskerLeft s.T G).app i x * c i = c i * (s.ret A).app i x := by
    have hr : (F ≫ whiskerLeft s.T G).app i x =
        c i * (s.ret A).app i x * (c i)⁻¹ := h i x
    rw [hr, inv_mul_cancel_right]
  have e := conjugate_localized (F ≫ whiskerLeft s.T G) (s.ret A) c hc hg
  rw [whiskerRight_comp] at e
  erw [reindex_map, ← Functor.map_comp]
  exact e

theorem whole_of_coherent (h : s.Coherent A D) :
    s.Whole (A ⋙ model) (D ⋙ model) := by
  obtain ⟨F, G, _, _, hF, hG⟩ := h
  exact ⟨(Q J).map (whiskerRight F model), (Q J).map (whiskerRight G model),
    localized_return hF, localized_return hG⟩

/-- The middle comparison on these models is precisely the algebraic
criterion of Triple (ii). -/
theorem whole_iff :
    s.Whole (A ⋙ model) (D ⋙ model) ↔ s.Coherent A D := by
  refine ⟨fun h => ?_, whole_of_coherent⟩
  haveI : PathConnectedSpace ((A ⋙ model).obj (s.T.obj ⊥)) :=
    inferInstanceAs (PathConnectedSpace (B (A.obj (s.T.obj ⊥))))
  haveI : PathConnectedSpace ((D ⋙ model).obj (s.T.obj ⊥)) :=
    inferInstanceAs (PathConnectedSpace (B (D.obj (s.T.obj ⊥))))
  obtain ⟨F, G, _, _, hF, hG⟩ := h.coherent (chosen A) (chosen D)
  exact ⟨_, _, _, _, hF.transfer_iso (iso A) (iso D), hG.transfer_iso (iso D) (iso A)⟩

end ArrayModel
end TensorTDA.R3
end

