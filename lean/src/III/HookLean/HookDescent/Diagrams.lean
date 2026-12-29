import HookDescent.Core
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# An intrinsic quotient of arbitrary persistence modules

For a product-graded diagram M and grade p, take the span of vectors
which die on moving to some q ≥ p while leaving at least one coordinate
unchanged. These spaces form a submodule of M and are preserved by shifted
morphisms. The quotient construction does not use a decomposition.
-/

noncomputable section
open CategoryTheory
namespace HookDescent.Diagram

-- Use the preorder category of the product, so its arrows are inequalities.
attribute [local instance 2000] Preorder.smallCategory

universe u

abbrev Persistence (K : Type u) [Field K] (D : Type) := Grade D ⥤ ModuleCat.{u} K

variable {D X : Type} {K : Type u} [Field K]
variable {M N P : Persistence K D} {p q r : Grade D} {T S : Shift D}

/-- The functor of a direct sum of order-convex indicators. -/
abbrev sum (K : Type u) [Field K] (U : X → Support D) : Persistence K D where
  obj p := ModuleCat.of K (Fiber K U p)
  map h := ModuleCat.ofHom (move K U h.le)
  map_id p := ModuleCat.hom_ext (move_id K U p)
  map_comp a b := ModuleCat.hom_ext (move_comp K U a.le b.le).symm

/-- Reindex a diagram by the specified coordinatewise map. -/
abbrev shifted (T : Shift D) (M : Persistence K D) : Persistence K D where
  obj p := M.obj (T p)
  map h := M.map (homOfLE (T.mono h.le))
  map_id p := M.map_id (T p)
  map_comp a b := M.map_comp (homOfLE (T.mono a.le)) (homOfLE (T.mono b.le))

/-- A structure map expressed as a linear map. -/
abbrev step (M : Persistence K D) (h : p ≤ q) := (M.map (homOfLE h)).hom

theorem step_trans (M : Persistence K D) (h : p ≤ q) (l : q ≤ r) (x : M.obj p) :
    step M l (step M h x) = step M (h.trans l) x :=
  congrArg (fun f : M.obj p ⟶ M.obj r => f.hom x) (M.map_comp (homOfLE h) (homOfLE l)).symm

theorem step_natural (f : M ⟶ shifted T N) (h : p ≤ q) (x : M.obj p) :
    (f.app q).hom (step M h x) = step N (T.mono h) ((f.app p).hom x) :=
  congrArg (fun g : M.obj p ⟶ N.obj (T q) => g.hom x) (f.naturality (homOfLE h))

/-- The sum of the kernels of all structure maps along proper faces of
the positive orthant. The identity map has zero kernel. -/
def faceKernel (M : Persistence K D) (p : Grade D) : Submodule K (M.obj p) :=
  Submodule.span K {x | ∃ (q : Grade D) (h : p ≤ q), (∃ k, q k = p k) ∧ step M h x = 0}

theorem mem_faceKernel (M : Persistence K D) (h : p ≤ q) (k : D) (he : q k = p k)
    {x : M.obj p} (hx : step M h x = 0) : x ∈ faceKernel M p :=
  Submodule.subset_span ⟨q, h, ⟨k, he⟩, hx⟩

/-- Given a killing grade q and a later input grade r, the join of q and
r kills the image at r while fixing the same coordinate. -/
theorem face_step (M : Persistence K D) (h : p ≤ r) :
    faceKernel M p ≤ (faceKernel M r).comap (step M h) := by
  apply Submodule.span_le.mpr
  rintro x ⟨q, l, ⟨k, he⟩, hx⟩
  have hk : (q ⊔ r) k = r k := sup_eq_right.mpr (he.le.trans (h k))
  apply mem_faceKernel M (show r ≤ q ⊔ r from le_sup_right) k hk
  rw [step_trans, ← step_trans M l (show q ≤ q ⊔ r from le_sup_left), hx, map_zero]

/-- Shifted natural transformations preserve the intrinsic kernels. -/
theorem face_shift (f : M ⟶ shifted T N) (p : Grade D) :
    faceKernel M p ≤ (faceKernel N (T p)).comap (f.app p).hom := by
  apply Submodule.span_le.mpr
  rintro x ⟨q, h, ⟨k, he⟩, hx⟩
  have hk := le_antisymm (T.coord k he.le) (T.coord k (h k))
  apply mem_faceKernel N (T.mono h) k hk
  rw [← step_natural f h, hx, map_zero]

/-- The quotient diagram of any persistence module. -/
def quotient (M : Persistence K D) : Persistence K D where
  obj p := ModuleCat.of K (M.obj p ⧸ faceKernel M p)
  map {p q} h := ModuleCat.ofHom
    ((faceKernel M p).mapQ (faceKernel M q) (M.map h).hom (face_step M h.le))
  map_id p := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (faceKernel M p).mkQ_surjective x
    change (faceKernel M p).mkQ ((M.map (𝟙 p)).hom y) = (faceKernel M p).mkQ y
    rw [M.map_id]
    rfl
  map_comp {p q r} h l := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (faceKernel M p).mkQ_surjective x
    exact congrArg (fun a : M.obj p ⟶ M.obj r => (faceKernel M r).mkQ (a.hom y))
      (M.map_comp h l)

/-- Canonical natural projection onto the quotient diagram. -/
def project (M : Persistence K D) : M ⟶ quotient M where
  app p := ModuleCat.ofHom (faceKernel M p).mkQ
  naturality _ _ _ := rfl

/-- Map on quotients for a shifted natural transformation. -/
def quotientMap (f : M ⟶ shifted T N) : quotient M ⟶ shifted T (quotient N) where
  app p := ModuleCat.ofHom
    ((faceKernel M p).mapQ (faceKernel N (T p)) (f.app p).hom (face_shift f p))
  naturality p q h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (faceKernel M p).mkQ_surjective x
    exact congrArg (fun a : M.obj p ⟶ N.obj (T q) => (faceKernel N (T q)).mkQ (a.hom y))
      (f.naturality h)

theorem quotientMap_project (f : M ⟶ shifted T N) (p : Grade D) :
    (project M).app p ≫ (quotientMap f).app p = f.app p ≫ (project N).app (T p) :=
  rfl

/-- On ordinary arrows the quotient is an endofunctor. -/
def quotientFunctor (K : Type u) [Field K] (D : Type) :
    Persistence K D ⥤ Persistence K D where
  obj := quotient
  map {M N} f := quotientMap (M := M) (N := N) (T := Shift.identity) f
  map_id M := by
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (faceKernel M p).mkQ_surjective x
    rfl
  map_comp {M N P} f g := by
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (faceKernel M p).mkQ_surjective x
    rfl

end HookDescent.Diagram

end

/-!
# Translation and finite-dimensionality of the intrinsic quotient
-/

noncomputable section
open CategoryTheory
namespace HookDescent.Diagram

-- Use the preorder category of the product, so its arrows are inequalities.
attribute [local instance 2000] Preorder.smallCategory

universe u
variable {D X : Type} {K : Type u} [Field K]

theorem quotient_finite (M : Persistence K D) (p : Grade D)
    (h : FiniteDimensional K (M.obj p)) :
    FiniteDimensional K ((quotient M).obj p) :=
  Module.Finite.of_surjective (faceKernel M p).mkQ (faceKernel M p).mkQ_surjective

/-- For genuine translations every killing grade has a unique preimage. -/
theorem face_translate (a : Grade D) (M : Persistence K D) (p : Grade D) :
    faceKernel (shifted (Shift.add a) M) p = faceKernel M (Shift.add a p) := by
  apply le_antisymm
  · exact face_shift (T := Shift.add a) (N := M) (𝟙 (shifted (Shift.add a) M)) p
  · apply Submodule.span_le.mpr
    rintro x ⟨q, h, ⟨k, he⟩, hx⟩
    obtain ⟨r, rfl⟩ : ∃ r, q = Shift.add a r :=
      ⟨fun i => q i - a i, funext fun i => (sub_add_cancel (q i) (a i)).symm⟩
    have hpr : p ≤ r := fun i => le_of_add_le_add_right (h i)
    exact mem_faceKernel (shifted (Shift.add a) M) hpr k (add_right_cancel he) hx

/-- Canonical comparison between quotient after translation and translation
after quotient. -/
def translateIso (a : Grade D) (M : Persistence K D) :
    quotient (shifted (Shift.add a) M) ≅ shifted (Shift.add a) (quotient M) :=
  NatIso.ofComponents
    (fun p => (Submodule.quotEquivOfEq _ _ (face_translate a M p)).toModuleIso) (by
      intro p q h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := (faceKernel (shifted (Shift.add a) M) p).mkQ_surjective x
      rfl)

theorem translate_project (a : Grade D) (M : Persistence K D) (p : Grade D) :
    (project (shifted (Shift.add a) M)).app p ≫ (translateIso a M).hom.app p =
      (project M).app (Shift.add a p) := rfl

/-- The quotient is not a projection onto the full subcategory of rectangle
sums. In dimension at least two it kills every such bounded rectangle sum. -/
theorem faceKernel_rects [Nontrivial D] (K : Type u) [Field K] (A : X → Bar D)
    (p : Grade D) : faceKernel (sum K (rects A)) p = ⊤ := by
  classical
  obtain ⟨k, l, hkl⟩ := exists_pair_ne D
  apply Submodule.eq_top_iff'.mpr
  intro x
  change Fiber K (rects A) p at x
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | of i x =>
    let q := Function.update p l (max (p l) ((A i).death l))
    have hk : q k = p k := Function.update_of_ne hkl _ _
    have hl : q l = max (p l) ((A i).death l) := Function.update_self _ _ _
    have h : p ≤ q := by
      intro t
      by_cases ht : t = l
      · subst t
        exact (le_max_left _ _).trans hl.ge
      · exact (Function.update_of_ne ht _ _).ge
    have hi : ¬ (rects A i).live q :=
      fun ha => (ha.2 l).not_ge ((le_max_right _ _).trans hl.ge)
    apply mem_faceKernel (sum K (rects A)) h k hk
    change move K (rects A) h (DirectSum.lof K X _ i x) = 0
    rw [move_lof, slot_dead hi (keep K _ _ x), map_zero]

theorem quotient_rects_zero [Nontrivial D] (K : Type u) [Field K] (A : X → Bar D)
    (p : Grade D) : Subsingleton ((quotient (sum K (rects A))).obj p) :=
  Submodule.Quotient.subsingleton_iff.mpr (faceKernel_rects K A p)

end HookDescent.Diagram

end

/-!
# The intrinsic quotient of a hook sum is the corresponding rectangle sum

The kernel is identified without an assumption of local finiteness. Thus
the construction applies to arbitrary diagrams isomorphic to hook sums.
-/

noncomputable section
open CategoryTheory
open scoped DirectSum
namespace HookDescent.Diagram

-- Use the preorder category of the product, so its arrows are inequalities.
attribute [local instance 2000] Preorder.smallCategory

universe u
variable {D X : Type} {K : Type u} [Field K]
variable {A : X → Bar D} {p q : Grade D}

private theorem killed_on_face (h : p ≤ q) (k : D) (he : q k = p k)
    {x : Fiber K (hooks A) p} (hx : move K (hooks A) h x = 0) : cut K A p x = 0 := by
  apply DFinsupp.ext
  intro i
  change keep K ((hooks A i).live p) ((rects A i).live p) (x i) = 0
  by_cases hi : (rects A i).live p
  · have hi' : (hooks A i).live q :=
      ⟨hi.1.trans h, fun hd => (hi.2 k).not_ge ((hd k).trans he.le)⟩
    have hx' : keep K ((hooks A i).live p) ((hooks A i).live q) (x i) = 0 :=
      congrArg (fun v : Fiber K (hooks A) q => v i) hx
    have z : x i = 0 := by_contra fun hn => keep_nonzero hi' hn hx'
    rw [z, map_zero]
  · exact slot_dead hi _

private theorem killed_off_rect [DecidableEq X] (i : X)
    (x : Slot K ((hooks A i).live p)) (hi : ¬ (rects A i).live p) :
    DirectSum.lof K X (fun j => ↥(Slot K ((hooks A j).live p))) i x ∈
      faceKernel (sum K (hooks A)) p := by
  by_cases hp : (hooks A i).live p
  · have bad : ¬ ∀ k, p k < (A i).death k := fun h => hi ⟨hp.1, h⟩
    obtain ⟨k, hk⟩ := not_forall.mp bad
    let q := p ⊔ (A i).death
    have h : p ≤ q := le_sup_left
    have he : q k = p k := sup_eq_left.mpr (le_of_not_gt hk)
    have hq : ¬ (hooks A i).live q := fun a => a.2 le_sup_right
    apply mem_faceKernel (sum K (hooks A)) h k he
    change move K (hooks A) h (DirectSum.lof K X _ i x) = 0
    rw [move_lof, slot_dead hq (keep K _ _ x), map_zero]
  · rw [slot_dead hp x, map_zero]
    exact Submodule.zero_mem _

/-- Equality of the intrinsic face kernel with the coordinate kernel. -/
theorem faceKernel_hooks (K : Type u) [Field K] (A : X → Bar D) (p : Grade D) :
    faceKernel (sum K (hooks A)) p = LinearMap.ker (cut K A p) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨q, h, ⟨k, he⟩, hx⟩
    exact LinearMap.mem_ker.mpr (killed_on_face (A := A) h k he hx)
  · let L : Submodule K (Fiber K (hooks A) p) := faceKernel (sum K (hooks A)) p
    have e : L.mkQ = (L.mkQ.comp (sectionAt K A p)).comp (cut K A p) := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      change L.mkQ (DirectSum.lof K X _ i x) =
        L.mkQ (sectionAt K A p (cut K A p (DirectSum.lof K X _ i x)))
      have hc : cut K A p (DirectSum.lof K X _ i x) =
          DirectSum.lof K X _ i (keep K ((hooks A i).live p) ((rects A i).live p) x) :=
        DirectSum.lmap_lof (fun j => keep K ((hooks A j).live p) ((rects A j).live p)) i x
      rw [hc]
      by_cases hr : (rects A i).live p
      · have hs (y : Slot K ((rects A i).live p)) :
            sectionAt K A p (DirectSum.lof K X _ i y) =
            DirectSum.lof K X _ i (keep K ((rects A i).live p) ((hooks A i).live p) y) :=
          DirectSum.lmap_lof (fun j => keep K ((rects A j).live p) ((hooks A j).live p)) i y
        rw [hs, keep_comp (fun _ _ => hr), keep_id]
      · rw [slot_dead hr (keep K _ _ x), map_zero, map_zero, map_zero,
          ← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact killed_off_rect i x hr
    intro x hx
    change x ∈ L
    rw [← L.ker_mkQ, LinearMap.mem_ker, e, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
      map_zero]

/-- The pointwise linear equivalence induced by projection. -/
def quotientEquiv [Nonempty D] (K : Type u) [Field K] (A : X → Bar D) (p : Grade D) :
    (Fiber K (hooks A) p ⧸ faceKernel (sum K (hooks A)) p) ≃ₗ[K] Fiber K (rects A) p :=
  (Submodule.quotEquivOfEq _ _ (faceKernel_hooks K A p)).trans
    ((cut K A p).quotKerEquivOfSurjective (cut_surjective K A p))

/-- Identification of the actual diagrams, natural at every grade. -/
def quotientIso [Nonempty D] (K : Type u) [Field K] (A : X → Bar D) :
    quotient (sum K (hooks A)) ≅ sum K (rects A) :=
  NatIso.ofComponents (fun p => (quotientEquiv K A p).toModuleIso) (by
    intro p q h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (faceKernel (sum K (hooks A)) p).mkQ_surjective x
    exact cut_natural (A := A) h.le y)

theorem quotientIso_project [Nonempty D] (K : Type u) [Field K] (A : X → Bar D)
    (p : Grade D) :
    (project (sum K (hooks A))).app p ≫ (quotientIso K A).hom.app p =
      ModuleCat.ofHom (cut K A p) := rfl

end HookDescent.Diagram

end

/-!
# Interleavings and the quotient endofunctor

This file works with mathlib functors on the preorder category and
natural transformations in ModuleCat. It also handles decompositions
specified up to arbitrary natural isomorphism.
-/

noncomputable section
open CategoryTheory
open scoped ENNReal
namespace HookDescent.Diagram

-- Use the preorder category of the product, so its arrows are inequalities.
attribute [local instance 2000] Preorder.smallCategory

universe u
variable {D X Y : Type} {K : Type u} [Field K]
variable {M N M' N' : Persistence K D} {T S : Shift D}

/-- Diagram-level interleaving with two possibly different reindexings. -/
structure Witness (M N : Persistence K D) (T S : Shift D) where
  hT : T.Extensive
  hS : S.Extensive
  f : M ⟶ shifted T N
  g : N ⟶ shifted S M
  left : ∀ p, f.app p ≫ g.app (T p) = M.map (homOfLE ((hT p).trans (hS (T p))))
  right : ∀ p, g.app p ≫ f.app (S p) = N.map (homOfLE ((hS p).trans (hT (S p))))

private theorem quotient_return (f : M ⟶ shifted T N) (g : N ⟶ shifted S M)
    {p : Grade D} {hp : p ≤ S (T p)}
    (h : f.app p ≫ g.app (T p) = M.map (homOfLE hp)) :
    (quotientMap f).app p ≫ (quotientMap g).app (T p) = (quotient M).map (homOfLE hp) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (faceKernel M p).mkQ_surjective x
  exact congrArg (fun a : M.obj p ⟶ M.obj (S (T p)) =>
    (faceKernel M (S (T p))).mkQ (a.hom y)) h

/-- Every interleaving of arbitrary diagrams induces one of their quotients. -/
def Witness.onQuotients (w : Witness M N T S) : Witness (quotient M) (quotient N) T S where
  hT := w.hT
  hS := w.hS
  f := quotientMap w.f
  g := quotientMap w.g
  left p := quotient_return w.f w.g (w.left p)
  right p := quotient_return w.g w.f (w.right p)

def reindexMap (T : Shift D) (f : M ⟶ N) : shifted T M ⟶ shifted T N where
  app p := f.app (T p)
  naturality _ _ h := f.naturality (homOfLE (T.mono h.le))

private theorem transport_return (e : M ≅ M') (d : N ≅ N')
    (f : M ⟶ shifted T N) (g : N ⟶ shifted S M)
    {p : Grade D} {hp : p ≤ S (T p)}
    (h : f.app p ≫ g.app (T p) = M.map (homOfLE hp)) :
    (e.inv ≫ f ≫ reindexMap T d.hom).app p ≫
      (d.inv ≫ g ≫ reindexMap S e.hom).app (T p) = M'.map (homOfLE hp) := by
  change (e.inv.app p ≫ f.app p ≫ d.hom.app (T p)) ≫
    d.inv.app (T p) ≫ g.app (T p) ≫ e.hom.app (S (T p)) = M'.map (homOfLE hp)
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc, ← Category.assoc (f.app p),
    h, NatIso.naturality_1]

/-- Transport along independent natural isomorphisms on the two sides. -/
def Witness.transport (w : Witness M N T S) (e : M ≅ M') (d : N ≅ N') :
    Witness M' N' T S where
  hT := w.hT
  hS := w.hS
  f := e.inv ≫ w.f ≫ reindexMap T d.hom
  g := d.inv ≫ w.g ≫ reindexMap S e.hom
  left p := transport_return e d w.f w.g (w.left p)
  right p := transport_return d e w.g w.f (w.right p)

variable {A : X → Bar D} {B : Y → Bar D}

/-- An arbitrary diagram with a specified hook decomposition has a
quotient isomorphic to its corresponding rectangle diagram. -/
def corresponding [Nonempty D] (e : M ≅ sum K (hooks A)) :
    quotient M ≅ sum K (rects A) :=
  (quotientFunctor K D).mapIso e ≪≫ quotientIso K A

/-- Interleaving witness for corresponding rectangle diagrams. -/
def Witness.toRectangles [Nonempty D] (w : Witness M N T S)
    (ha : M ≅ sum K (hooks A)) (hb : N ≅ sum K (hooks B))
    (ra : M' ≅ sum K (rects A)) (rb : N' ≅ sum K (rects B)) :
    Witness M' N' T S :=
  w.onQuotients.transport (corresponding ha ≪≫ ra.symm) (corresponding hb ≪≫ rb.symm)

def Interleaved (M N : Persistence K D) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ Nonempty (Witness M N (Shift.diag D ε) (Shift.diag D ε))

def dI (M N : Persistence K D) : ℝ≥0∞ :=
  sInf {r | ∃ ε, Interleaved M N ε ∧ ENNReal.ofReal ε = r}

theorem quotient_distance (M N : Persistence K D) :
    dI (quotient M) (quotient N) ≤ dI M N := by
  apply sInf_le_sInf
  rintro r ⟨ε, ⟨hε, ⟨w⟩⟩, e⟩
  exact ⟨ε, ⟨hε, ⟨w.onQuotients⟩⟩, e⟩

/-- Reverse statement after Lemma 4.6, for decompositions up to isomorphism. -/
theorem hooks_to_rectangles [Nonempty D] {ε : ℝ}
    (ha : M ≅ sum K (hooks A)) (hb : N ≅ sum K (hooks B))
    (ra : M' ≅ sum K (rects A)) (rb : N' ≅ sum K (rects B))
    (h : Interleaved M N ε) : Interleaved M' N' ε := by
  obtain ⟨hε, ⟨w⟩⟩ := h
  exact ⟨hε, ⟨w.toRectangles ha hb ra rb⟩⟩

theorem distance_le [Nonempty D]
    (ha : M ≅ sum K (hooks A)) (hb : N ≅ sum K (hooks B))
    (ra : M' ≅ sum K (rects A)) (rb : N' ≅ sum K (rects B)) :
    dI M' N' ≤ dI M N := by
  apply sInf_le_sInf
  rintro r ⟨ε, h, e⟩
  exact ⟨ε, hooks_to_rectangles ha hb ra rb h, e⟩

end HookDescent.Diagram

end
