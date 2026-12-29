import Replacements
import Mathlib.Tactic.Group

/-!
# The conjugator correction at twice the delay

The construction in the multiparameter section of Triple is purely
algebraic after the whole-diagram bridge. The extra compatibility
equalities here are at twice the original delay.
-/

noncomputable section
open CategoryTheory CategoryTheory.Functor
namespace TensorTDA.R3.Bridge.Delay

universe u
variable {I : Type u} [Preorder I] (s : Delay I)

def double : Delay I where
  step := s.step.comp s.step
  le i := (s.le i).trans (s.le (s.step i))

abbrev t (i : I) := s.T.obj i
abbrev t₂ (i : I) := s.t (s.t i)
abbrev t₃ (i : I) := s.t (s.t₂ i)
abbrev t₄ (i : I) := s.t₂ (s.t₂ i)
abbrev t₅ (i : I) := s.t (s.t₄ i)

variable {A B : I ⥤ GrpCat.{u}}

def upOne (A : I ⥤ GrpCat.{u}) (i : I) : A.obj i →* A.obj (s.t i) :=
  (A.map (homOfLE (s.le i))).hom

def up (A : I ⥤ GrpCat.{u}) (i : I) : A.obj i →* A.obj (s.t₂ i) :=
  (A.map (s.arrow i)).hom

lemma twice_upOne (A : I ⥤ GrpCat.{u}) (i : I) (x : A.obj i) :
    s.upOne A (s.t i) (s.upOne A i x) = s.up A i x :=
  ConcreteCategory.congr_hom (A.map_comp (homOfLE (s.le i)) (homOfLE (s.le (s.t i)))).symm x

lemma twice_up (A : I ⥤ GrpCat.{u}) (i : I) (x : A.obj i) :
    s.up A (s.t₂ i) (s.up A i x) = s.double.up A i x :=
  ConcreteCategory.congr_hom (A.map_comp (s.arrow i) (s.arrow (s.t₂ i))).symm x

def act (F : A ⟶ s.T ⋙ B) (i : I) : A.obj i →* B.obj (s.t i) := (F.app i).hom

lemma act_upOne (F : A ⟶ s.T ⋙ B) (i : I) (x : A.obj i) :
    s.act F (s.t i) (s.upOne A i x) = s.upOne B (s.t i) (s.act F i x) :=
  F.naturality_apply (homOfLE (s.le i)) x

lemma act_up (F : A ⟶ s.T ⋙ B) (i : I) (x : A.obj i) :
    s.act F (s.t₂ i) (s.up A i x) = s.up B (s.t i) (s.act F i x) :=
  F.naturality_apply (s.arrow i) x

def later (F : A ⟶ s.T ⋙ B) : A ⟶ s.double.T ⋙ B where
  app i := F.app i ≫ B.map (homOfLE (s.le (s.t i)))
  naturality i j d := by
    change A.map d ≫ F.app j ≫ B.map _ = (F.app i ≫ B.map _) ≫ B.map (s.twice.map d)
    rw [← Category.assoc, F.naturality, Category.assoc, Category.assoc]
    change F.app i ≫ B.map (s.T.map d) ≫ B.map _ = _
    erw [← B.map_comp, ← B.map_comp]
    rfl

lemma later_apply (F : A ⟶ s.T ⋙ B) (i : I) (x : A.obj i) :
    s.double.act (s.later F) i x = s.upOne B (s.t i) (s.act F i x) := rfl

lemma later_pair (F : A ⟶ s.T ⋙ B) (G : B ⟶ s.T ⋙ A) (i : I) (x : A.obj i) :
    s.double.act (s.later G) (s.t₂ i) (s.double.act (s.later F) i x) =
      s.up A (s.t₂ i) (s.act G (s.t i) (s.act F i x)) := by
  rw [later_apply, later_apply, act_upOne s G (s.t i), twice_upOne]

variable [OrderBot I]

def anchor (A : I ⥤ GrpCat.{u}) (a : A.obj (s.t₂ ⊥)) (i : I) : A.obj (s.t₂ i) :=
  A.map (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i))) a

lemma anchor_nat (A : I ⥤ GrpCat.{u}) (a : A.obj (s.t₂ ⊥)) {i j : I} (d : i ⟶ j) :
    A.map (s.twice.map d) (s.anchor A a i) = s.anchor A a j := by
  unfold anchor
  rw [← GrpCat.comp_apply, ← A.map_comp]
  rfl

lemma anchor_upOne (A : I ⥤ GrpCat.{u}) (a : A.obj (s.t₂ ⊥)) (i : I) :
    s.upOne A (s.t₂ i) (s.anchor A a i) = s.anchor A a (s.t i) :=
  s.anchor_nat A a (homOfLE (s.le i))

lemma anchor_up (A : I ⥤ GrpCat.{u}) (a : A.obj (s.t₂ ⊥)) (i : I) :
    s.up A (s.t₂ i) (s.anchor A a i) = s.anchor A a (s.t₂ i) :=
  s.anchor_nat A a (s.arrow i)

def fourth (A : I ⥤ GrpCat.{u}) (a : A.obj (s.t₂ ⊥)) : A.obj (s.t₄ ⊥) :=
  s.anchor A a (s.t₂ ⊥)

def otherFourth (G : B ⟶ s.T ⋙ A) (b : B.obj (s.t₂ ⊥)) : A.obj (s.t₄ ⊥) :=
  s.act G (s.t₃ ⊥) (s.anchor B b (s.t ⊥))

lemma anchor_fourth (A : I ⥤ GrpCat.{u}) (a : A.obj (s.t₂ ⊥)) (i : I) :
    s.double.anchor A (s.fourth A a) i = s.anchor A a (s.t₂ i) :=
  s.anchor_nat A a (s.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i)))

lemma anchor_otherFourth (G : B ⟶ s.T ⋙ A) (b : B.obj (s.t₂ ⊥)) (i : I) :
    s.double.anchor A (s.otherFourth G b) i = s.act G (s.t₃ i) (s.anchor B b (s.t i)) := by
  let d := homOfLE (bot_le : (⊥ : I) ≤ i)
  have h := G.naturality_apply (s.twice.map (s.T.map d)) (s.anchor B b (s.t ⊥))
  exact h.symm.trans (congrArg (s.act G (s.t₃ i)) (s.anchor_nat B b (s.T.map d)))

variable {s}
variable {F : A ⟶ s.T ⋙ B} {G : B ⟶ s.T ⋙ A} {a : A.obj (s.t₂ ⊥)} {b : B.obj (s.t₂ ⊥)}

lemma conjugates.eval (h : s.conjugates F G a) (i : I) (x : A.obj i) :
    s.act G (s.t i) (s.act F i x) =
      s.anchor A a i * s.up A i x * (s.anchor A a i)⁻¹ :=
  h i x

/-- Conjugating a transported anchor by itself leaves it unchanged. -/
lemma conjugates.back (h : s.conjugates F G a) (i : I) :
    s.act G (s.t₃ i) (s.act F (s.t₂ i) (s.anchor A a i)) = s.anchor A a (s.t₂ i) := by
  erw [h.eval (s.t₂ i), anchor_up, mul_inv_cancel_right]

/-- Two associations of GFG compare the two conjugators at grade three. -/
lemma third (h : s.conjugates F G a) (k : s.conjugates G F b) (i : I) (y : B.obj i) :
    let z := s.up A (s.t i) (s.act G i y)
    let u := s.anchor A a (s.t i)
    let p := s.act G (s.t₂ i) (s.anchor B b i)
    u * z * u⁻¹ = p * z * p⁻¹ := by
  dsimp only
  refine (h.eval (s.t i) (s.act G i y)).symm.trans ?_
  erw [k.eval i y, map_mul, map_mul, _root_.map_inv, act_up]

private lemma correct_eq {M : Type*} [Group M] (u p x : M)
    (h : u * (u * x * u⁻¹) * u⁻¹ = p * (u * x * u⁻¹) * p⁻¹) :
    u * x * u⁻¹ = (u⁻¹ * p * u) * x * (u⁻¹ * p * u)⁻¹ := by
  have e := congrArg (fun t => u⁻¹ * t * u) h
  group at e ⊢
  exact e

private lemma commute_eq {M : Type*} [Group M] (u p : M)
    (h : u * u * u⁻¹ = p * u * p⁻¹) :
    u⁻¹ * p * u = p ∧ p⁻¹ * u * p = u := by
  rw [mul_inv_cancel_right] at h
  have e : u * p = p * u := (eq_mul_inv_iff_mul_eq.mp h)
  constructor
  · rw [mul_assoc, ← e, inv_mul_cancel_left]
  · rw [mul_assoc, e, inv_mul_cancel_left]

lemma commute_six (h : s.conjugates F G a) (k : s.conjugates G F b) (i : I) :
    let u := s.anchor A a (s.t₄ i)
    let p := s.act G (s.t₅ i) (s.anchor B b (s.t₃ i))
    u⁻¹ * p * u = p ∧ p⁻¹ * u * p = u := by
  have e := third h k (s.t₃ i) (s.act F (s.t₂ i) (s.anchor A a i))
  dsimp only at e
  erw [h.back i, anchor_up s A a (s.t₂ i)] at e
  exact commute_eq _ _ e

/-- Shift each crossing one step further. The transported old anchor still
implements the return at grade four. -/
lemma conjugates.later (h : s.conjugates F G a) :
    s.double.conjugates (s.later F) (s.later G) (s.fourth A a) := by
  intro i x
  change s.double.act (s.later G) (s.t₂ i) (s.double.act (s.later F) i x) =
    s.double.anchor A (s.fourth A a) i * s.double.up A i x *
      (s.double.anchor A (s.fourth A a) i)⁻¹
  erw [later_pair, h.eval i x, map_mul, map_mul, _root_.map_inv, anchor_up, twice_up,
    anchor_fourth]
  rfl

def correction (s : Delay I) {A B : I ⥤ GrpCat.{u}} (G : B ⟶ s.T ⋙ A)
    (a : A.obj (s.t₂ ⊥)) (b : B.obj (s.t₂ ⊥)) : A.obj (s.t₄ ⊥) :=
  (s.fourth A a)⁻¹ * s.otherFourth G b * s.fourth A a

lemma correction_image (G : B ⟶ s.T ⋙ A) (a : A.obj (s.t₂ ⊥)) (b : B.obj (s.t₂ ⊥))
    (i : I) :
    s.double.anchor A (s.correction G a b) i =
      (s.anchor A a (s.t₂ i))⁻¹ * s.act G (s.t₃ i) (s.anchor B b (s.t i)) *
        s.anchor A a (s.t₂ i) := by
  let L := A.map (s.double.twice.map (homOfLE (bot_le : (⊥ : I) ≤ i)))
  change L ((s.fourth A a)⁻¹ * s.otherFourth G b * s.fourth A a) = _
  have h : L (s.fourth A a) = _ := s.anchor_fourth A a i
  have k : L (s.otherFourth G b) = _ := s.anchor_otherFourth G b i
  erw [map_mul, map_mul, _root_.map_inv, h, k]
  rfl

lemma corrected_return (h : s.conjugates F G a) (k : s.conjugates G F b) :
    s.double.conjugates (s.later F) (s.later G) (s.correction G a b) := by
  intro i x
  refine (h.later.eval i x).trans ?_
  change s.double.anchor A (s.fourth A a) i * s.double.up A i x *
    (s.double.anchor A (s.fourth A a) i)⁻¹ =
    s.double.anchor A (s.correction G a b) i * s.double.up A i x *
      (s.double.anchor A (s.correction G a b) i)⁻¹
  rw [anchor_fourth, correction_image]
  have e := third h k (s.t i) (s.act F i x)
  dsimp only at e
  erw [h.eval i x, map_mul, map_mul, _root_.map_inv, anchor_up, twice_up] at e
  exact correct_eq _ _ _ e

lemma later_fourth (F : A ⟶ s.T ⋙ B) (a : A.obj (s.t₂ ⊥)) :
    s.double.act (s.later F) (s.t₄ ⊥) (s.fourth A a) =
      s.act F (s.t₅ ⊥) (s.anchor A a (s.t₃ ⊥)) := by
  rw [later_apply]
  unfold fourth
  erw [← act_upOne, anchor_upOne]

lemma later_otherFourth (k : s.conjugates G F b) :
    s.double.act (s.later F) (s.t₄ ⊥) (s.otherFourth G b) =
      s.anchor B b (s.t₄ ⊥) := by
  rw [later_apply]
  unfold otherFourth
  erw [k.back (s.t ⊥), anchor_upOne]

lemma forward_compat (h : s.conjugates F G a) (k : s.conjugates G F b) :
    s.double.act (s.later F) (s.t₄ ⊥) (s.correction G a b) =
      s.double.anchor B (s.fourth B b) (s.t₂ ⊥) := by
  unfold correction
  erw [map_mul, map_mul, _root_.map_inv, later_fourth, later_otherFourth k, anchor_fourth]
  exact (commute_six k h ⊥).2

lemma reverse_compat (h : s.conjugates F G a) (k : s.conjugates G F b) :
    s.double.act (s.later G) (s.t₄ ⊥) (s.fourth B b) =
      s.double.anchor A (s.correction G a b) (s.t₂ ⊥) := by
  rw [later_fourth, correction_image]
  exact (commute_six h k ⊥).1.symm

theorem Coherent.double_compatible (h : s.Coherent A B) : s.double.Compatible A B := by
  obtain ⟨F, G, a, b, h, k⟩ := h
  exact ⟨s.later F, s.later G, s.correction G a b, s.fourth B b,
    corrected_return h k, k.later, forward_compat h k, reverse_compat h k⟩

/-- The topological premise is a whole-diagram localization interleaving.
The conclusion concerns actual natural group maps and compatible elements. -/
theorem Whole.double_compatible {U V : Spaces I} (h : s.Whole U V)
    (p : Base (paths U)) (q : Base (paths V))
    [PathConnectedSpace (U.obj (s.T.obj ⊥))] [PathConnectedSpace (V.obj (s.T.obj ⊥))] :
    s.double.Compatible p.π₁ q.π₁ :=
  (h.coherent p q).double_compatible

#print axioms third
#print axioms commute_six
#print axioms corrected_return
#print axioms forward_compat
#print axioms reverse_compat
#print axioms Coherent.double_compatible
#print axioms Whole.double_compatible

end TensorTDA.R3.Bridge.Delay
end

