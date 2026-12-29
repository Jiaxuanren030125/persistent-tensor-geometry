import TightWindows
import FieldReflection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar invariance of rank-equality windows

The descent input is the compiled theorem
`TensorTDA.R3.FieldReflection.poset_reflection` of PTG III, thread 03.
Here it is applied to the entire tight poset, with no grid assumption.
-/

noncomputable section
namespace PTG.TightWindows.Scalar

open TensorProduct
open scoped ENNReal NNReal

universe u
variable {d : ℕ} {K : Type u} [Field K] {t : ℝ≥0}
  {X Y : Diagram K d} {U V : Window d}
variable (L : Type u) [Field L] [Algebra K L]


/-- Scalar extension with the genuine tensor-product maps. -/
def extend (X : Diagram K d) : Diagram L d where
  obj p := L ⊗[K] X.obj p
  fd p := Module.Finite.of_basis ((Module.finBasis K (X.obj p)).baseChange L)
  map h := (X.map h).baseChange L
  ident p x := by
    have h : X.map (le_refl p) = LinearMap.id := LinearMap.ext (X.ident p)
    rw [h, LinearMap.baseChange_id, LinearMap.id_apply]
  comp h k x := by
    have e : (X.map k).comp (X.map h) = X.map (h.trans k) := LinearMap.ext (X.comp h k)
    rw [← e, LinearMap.baseChange_comp, LinearMap.comp_apply]

section Images

variable {E F : Type u} [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]

private lemma base_injective (P : Submodule K E) :
    Function.Injective (P.subtype.baseChange L) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective P.subtype
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  have eq : (g.baseChange L).comp (P.subtype.baseChange L) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (g.baseChange L) (P.subtype.baseChange L) from
      fun x => LinearMap.congr_fun eq x)

private lemma base_range (f : E →ₗ[K] F) :
    LinearMap.range (f.baseChange L) = LinearMap.range (f.range.subtype.baseChange L) := by
  have eq : f.range.subtype.comp f.rangeRestrict = f := rfl
  have hs : Function.Surjective (f.rangeRestrict.baseChange L) :=
    LinearMap.baseChange_surjective L (LinearMap.surjective_rangeRestrict f)
  have H : f.range.subtype.baseChange L ∘ₗ f.rangeRestrict.baseChange L = f.baseChange L := by
    rw [← LinearMap.baseChange_comp, eq]
  rw [← H]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs)

def imageEquiv (X : Diagram K d) (U : Window d) :
    (L ⊗[K] X.image U) ≃ₗ[L] (extend L X).image U := by
  let f := (X.image U).subtype.baseChange L
  have h : (extend L X).image U = LinearMap.range f := base_range L (X.map U.valid)
  let m := f.codRestrict ((extend L X).image U) (fun z => h.ge ⟨z,rfl⟩)
  apply LinearEquiv.ofBijective m
  constructor
  · intro x y e
    exact base_injective L (X.image U) (congrArg Subtype.val e)
  · intro z
    obtain ⟨x,hx⟩ := h.le z.property
    exact ⟨x,Subtype.ext hx⟩

lemma imageEquiv_tmul (X : Diagram K d) (U : Window d) (l : L) (x : X.image U) :
    (imageEquiv L X U (l ⊗ₜ[K] x)).val = l ⊗ₜ[K] x.val := rfl

lemma image_natural (X : Diagram K d) (h : U ≤ V) (z : L ⊗[K] X.image U) :
    imageEquiv L X V ((X.transport h).baseChange L z) =
      (extend L X).transport h (imageEquiv L X U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul l x =>
    apply Subtype.ext
    rw [LinearMap.baseChange_tmul, imageEquiv_tmul, Diagram.transport_val,
      Diagram.transport_val, imageEquiv_tmul]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

@[simp] theorem rank_extend (X : Diagram K d) (U : Window d) :
    (extend L X).rank U = X.rank U :=
  (imageEquiv L X U).finrank_eq.symm.trans Module.finrank_baseChange

end Images

abbrev liftPoint (P : Tight X Y t) : Tight (extend L X) (extend L Y) t :=
  ⟨P.left,P.right,P.aligned,by simpa using P.equal⟩

abbrev dropPoint (P : Tight (extend L X) (extend L Y) t) : Tight X Y t :=
  ⟨P.left,P.right,P.aligned,by simpa using P.equal⟩

lemma lift_mono {P Q : Tight X Y t} (h : P ≤ Q) : liftPoint L P ≤ liftPoint L Q := ⟨h.1,h.2⟩

lemma drop_mono {P Q : Tight (extend L X) (extend L Y) t} (h : P ≤ Q) :
    dropPoint L P ≤ dropPoint L Q := ⟨h.1,h.2⟩


private lemma tensor_natural (e : ImageIso X Y t) {P Q : Tight X Y t} (h : P ≤ Q)
    (z : L ⊗[K] X.image P.left) :
    (e.app Q).baseChange K L _ _ ((X.transport h.1).baseChange L z) =
      (Y.transport h.2).baseChange L ((e.app P).baseChange K L _ _ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul l x => simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, e.natural h]
  | add z w hz hw => simp only [map_add, hz, hw]

def extendIso (e : ImageIso X Y t) : ImageIso (extend L X) (extend L Y) t where
  app P := ((imageEquiv L X P.left).symm.trans
    ((e.app (dropPoint L P)).baseChange K L _ _)).trans (imageEquiv L Y P.right)
  natural := by
    intro P Q h x
    obtain ⟨z,rfl⟩ := (imageEquiv L X P.left).surjective x
    simp only [LinearEquiv.trans_apply, ← image_natural L X, LinearEquiv.symm_apply_apply]
    exact (congrArg (imageEquiv L Y Q.right) (tensor_natural L e (drop_mono L h) z)).trans
      (image_natural L Y h.2 _)

/-- Convert the image isomorphism over the larger field to an isomorphism
between the tensor extensions of the original image diagrams, and descend it. -/
theorem descend (e : ImageIso (extend L X) (extend L Y) t) : Nonempty (ImageIso X Y t) := by
  let F := fun P : Tight X Y t =>
    ((imageEquiv L X P.left).trans (e.app (liftPoint L P))).trans (imageEquiv L Y P.right).symm
  have hn (P Q : Tight X Y t) (h : P ≤ Q) (z : L ⊗[K] X.image P.left) :
      F Q ((X.transport h.1).baseChange L z) = (Y.transport h.2).baseChange L (F P z) := by
    apply (imageEquiv L Y Q.right).injective
    simp only [F, LinearEquiv.trans_apply, image_natural]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact e.natural (lift_mono L h) _
  obtain ⟨f,hf⟩ := TensorTDA.R3.FieldReflection.poset_reflection
    (k := K) (K := L) (ι := Tight X Y t)
    (X := fun P => ↥(X.image P.left)) (Y := fun P => ↥(Y.image P.right))
    (fun P Q (h : P ≤ Q) => X.transport (Tight.le_iff.mp h).1)
    (fun P Q (h : P ≤ Q) => Y.transport (Tight.le_iff.mp h).2) F hn
  exact ⟨⟨f,fun {_ _} h x => hf _ _ h x⟩⟩

theorem W_extend_iff :
    W (extend L X) (extend L Y) t ↔ W X Y t := by
  constructor
  · intro h
    obtain ⟨e⟩ := h.iso
    exact ⟨⟨fun U => by simpa using h.right U, fun U => by simpa using h.left U⟩,descend L e⟩
  · intro h
    obtain ⟨e⟩ := h.iso
    exact ⟨⟨fun U => by simpa using h.right U, fun U => by simpa using h.left U⟩,⟨extendIso L e⟩⟩

/-- The scalar invariance statement holds on the entire pointwise
finite-dimensional category, even at nonattained and infinite distances. -/
theorem dW_extend (X Y : Diagram K d) :
    dW (extend L X) (extend L Y) = dW X Y := by
  unfold dW
  simp_rw [W_extend_iff L]

#print axioms TensorTDA.R3.FieldReflection.poset_reflection
#print axioms image_natural
#print axioms rank_extend
#print axioms descend
#print axioms W_extend_iff
#print axioms dW_extend

end PTG.TightWindows.Scalar

