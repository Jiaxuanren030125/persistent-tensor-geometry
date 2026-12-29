import Collar
import DoubleBridge

/-!
# A second label for strictifying compatible group maps
-/
noncomputable section
open CategoryTheory CategoryTheory.Functor
open TensorTDA.R3.Bridge TensorTDA.R3.ArrayModel

namespace TensorTDA.R3.Tagged

variable {G H : Type} [Group G] [Group H] {L M : Type}

def left (g : G) (x : G × L) := (g * x.1, x.2)

instance tagged : MulAction G (E (G × L)) where
  smul g := push (left g)
  one_smul x := by
    change push (left 1) x = x
    rw [show left (1 : G) (L := L) = id by funext a; simp [left]]
    rfl
  mul_smul a b x := by
    change push (left (a*b)) x = push (left a) (push (left b) x)
    rw [push_comp]
    exact congrArg (fun f => push f x) (by funext t; simp [left, mul_assoc])

instance cont : ContinuousConstSMul G (E (G × L)) := ⟨fun g => continuous_push (left g)⟩

abbrev Space (G L : Type) [Group G] := Quotient (MulAction.orbitRel G (E (G × L)))
def mk (x : E (G × L)) : Space G L := Quotient.mk _ x

def induced (f : G →* H) (u : G × L → H × M)
    (hu : ∀ g x, u (left g x) = left (f g) (u x)) : C(Space G L, Space H M) where
  toFun := Quotient.map (push u) (by
    rintro x y ⟨g, rfl⟩
    refine ⟨f g, ?_⟩
    change push (left (f g)) (push u y) = push u (push (left g) y)
    rw [push_comp, push_comp]
    exact congrArg (fun k => push k y) (funext fun t => (hu g t).symm))
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (continuous_push u))

def addLabel (l : L) (x : G) : G × L := (x,l)

def includeLabel (G : Type) [Group G] (l : L) : C(B G, Space G L) where
  toFun := Quotient.map (push (addLabel l)) (by
    rintro x y ⟨g,rfl⟩
    exact ⟨g,rfl⟩)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (continuous_push (addLabel l)))

def dropLabel (G L : Type) [Group G] : C(Space G L, B G) where
  toFun := Quotient.map (push Prod.fst) (by
    rintro x y ⟨g,rfl⟩
    exact ⟨g,rfl⟩)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (continuous_push Prod.fst))

def squashLabel (l : L) (b : Bool) (x : G × L) : G × L := (x.1, if b then x.2 else l)

def foldMap (G : Type) [Group G] (l : L) (b : Bool) :
    C(unitInterval × Space G L, Space G L) where
  toFun z := Quotient.lift (fun x => mk (mix z.1 (push (squashLabel l b) x)
    (push (squashLabel l false) x))) (by
      rintro x y ⟨g,rfl⟩
      exact Quotient.sound ⟨g,rfl⟩) z.2
  continuous_toFun := by
    have h : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval)
        (mk (G := G) (L := L))) :=
      IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk
    apply h.continuous_comp_iff.mp
    have hm : Continuous (mk (G := G) (L := L)) := continuous_quotient_mk'
    exact hm.comp (mix_cont continuous_fst
      ((continuous_push (squashLabel l b)).comp continuous_snd)
      ((continuous_push (squashLabel l false)).comp continuous_snd))

theorem include_weak (G : Type) [Group G] (l : L) :
    Weak (TopCat.ofHom (includeLabel G l)) := by
  letI : One L := ⟨l⟩
  haveI : PathConnectedSpace (TopCat.of (B G)) := inferInstanceAs (PathConnectedSpace (B G))
  haveI : PathConnectedSpace (TopCat.of (Space G L)) :=
    inferInstanceAs (PathConnectedSpace (Space G L))
  refine Collar.weak_section _ (TopCat.ofHom (dropLabel G L)) ?_ (foldMap G l true)
    (foldMap G l false) ?_ ?_ ?_ ?_
  · rintro ⟨x⟩
    rfl
  · rintro ⟨x⟩
    exact congrArg mk (mix_zero x (push (squashLabel l false) x))
  · rintro ⟨x⟩
    let y := push (squashLabel l false) x
    exact congrArg mk (mix_zero y y)
  · rintro ⟨x⟩
    let y := push (squashLabel l false) x
    exact congrArg mk (mix_one x y y)
  · rintro ⟨x⟩ t
    rfl

end TensorTDA.R3.Tagged
end

