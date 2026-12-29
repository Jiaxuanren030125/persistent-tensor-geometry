import StabilizedCost

/-!
# Bounded, finite-grid diagrams

Fibres may be different vector spaces at different grades. A grid records cuts,
with equality on the upper side. Within a cell, comparable grades must be joined
by isomorphisms. This invariant definition needs no global choices of bases.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]

def Flat (s : Finset ℝ) (p q : Grade d) : Prop :=
  ∀ i c, c ∈ s → c ≤ q i → c ≤ p i

theorem Flat.subset {s s' : Finset ℝ} {p q : Grade d} (h : Flat s p q)
    (hs : s' ⊆ s) : Flat s' p q :=
  fun i c hc => h i c (hs hc)

def box (d : ℕ) (R : ℝ) := Icc (diag d (-R)) (diag d R)

theorem box_mono {R R' : ℝ} (h : R ≤ R') : box d R ⊆ box d R' :=
  Icc_subset_Icc (fun _ => neg_le_neg h) (fun _ => h)

structure Grid (d : ℕ) (k : Type u) [Field k] where
  obj : Grade d → ModuleCat.{u} k
  finite : ∀ p, FiniteDimensional k (obj p)
  arr : ∀ {p q : Grade d}, p ≤ q → obj p →ₗ[k] obj q
  ident : ∀ p (x : obj p), arr (le_refl p) x = x
  comp : ∀ {p q r : Grade d} (a : p ≤ q) (b : q ≤ r) (x : obj p),
    arr b (arr a x) = arr (a.trans b) x
  grid : ∃ s : Finset ℝ, ∀ {p q : Grade d} (a : p ≤ q), Flat s p q → Bijective (arr a)
  bounded : ∃ R : ℝ, 0 ≤ R ∧ ∀ p, p ∉ box d R → ∀ x : obj p, x = 0

namespace Grid

variable (X Y : Grid d k)

def dim (p : Grade d) : ℝ := finrank k (X.obj p)

def mass : ℝ := ∫ p, X.dim p

theorem mass_nonneg : 0 ≤ X.mass :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

abbrev Mask (d : ℕ) (s : Finset ℝ) := Fin d → ↥s → Bool

def code (s : Finset ℝ) (p : Grade d) : Mask d s :=
  fun i a => decide (a.val ≤ p i)

theorem code_meas (s : Finset ℝ) (c : Mask d s) :
    MeasurableSet {p : Grade d | code s p = c} := by
  have h : {p : Grade d | code s p = c} =
      ⋂ i, ⋂ a : ↥s, {p : Grade d | code s p i a = c i a} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, funext_iff]
  rw [h]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun a => ?_))
  have hm : MeasurableSet {p : Grade d | a.val ≤ p i} :=
    measurableSet_le measurable_const (measurable_pi_apply i)
  cases hca : c i a
  · simpa [code, Set.compl_setOf] using hm.compl
  · simpa [code] using hm

theorem dim_constant {s : Finset ℝ}
    (hs : ∀ {p q : Grade d} (a : p ≤ q), Flat s p q → Bijective (X.arr a))
    {p q : Grade d} (he : code s p = code s q) : X.dim p = X.dim q := by
  have h : ∀ i c, c ∈ s → (c ≤ p i ↔ c ≤ q i) := by
    intro i c hc
    simpa [code] using congrFun (congrFun he i) ⟨c, hc⟩
  have hp : Flat s (p ⊓ q) p :=
    fun i c hc hc' => le_inf hc' ((h i c hc).mp hc')
  have hq : Flat s (p ⊓ q) q :=
    fun i c hc hc' => le_inf ((h i c hc).mpr hc') hc'
  have ep := LinearEquiv.ofBijective _ (hs inf_le_left hp)
  have eq := LinearEquiv.ofBijective _ (hs inf_le_right hq)
  exact congrArg Nat.cast (ep.symm.trans eq).finrank_eq

/-- A direct finite partition proof of integrability, including unbounded outer cells. -/
theorem integrable_dim : Integrable X.dim := by
  classical
  obtain ⟨s, hs⟩ := X.grid
  obtain ⟨R, _, hr⟩ := X.bounded
  let value (c : Mask d s) : ℝ :=
    if hc : ∃ p, code s p = c then X.dim hc.choose else 0
  let part (c : Mask d s) := box d R ∩ {p : Grade d | code s p = c}
  let term (c : Mask d s) := (part c).indicator (fun _ => value c)
  have ht : ∀ c, Integrable (term c) := by
    intro c
    apply (integrable_indicator_iff (measurableSet_Icc.inter (code_meas s c))).mpr
    exact integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_left)
      measure_Icc_lt_top).ne
  have expn : X.dim = fun p => ∑ c : Mask d s, term c p := by
    funext p
    rw [Finset.sum_eq_single (code s p)]
    · by_cases hb : p ∈ box d R
      · rw [show term (code s p) p = value (code s p) from
          indicator_of_mem (show p ∈ part (code s p) from ⟨hb, rfl⟩) _]
        have hc : ∃ q, code s q = code s p := ⟨p, rfl⟩
        unfold value
        rw [dif_pos hc]
        exact X.dim_constant hs hc.choose_spec.symm
      · rw [show term (code s p) p = 0 from
          indicator_of_notMem (show p ∉ part (code s p) from fun a => hb a.1) _]
        letI : Subsingleton (X.obj p) :=
          ⟨fun x y => (hr p hb x).trans (hr p hb y).symm⟩
        simp only [dim, finrank_zero_of_subsingleton, Nat.cast_zero]
    · intro c _ hc
      exact indicator_of_notMem (show p ∉ part c from fun a => hc a.2.symm) _
    · simp
  rw [expn]
  exact integrable_finsetSum _ (fun c _ => ht c)

end Grid
end TensorTDA.R3.Interpolation
end

/-!
# Natural isomorphism classes with direct sum and integrated dimension
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]

namespace Grid

variable {X Y Z X' Y' : Grid d k}

structure Iso (X Y : Grid d k) where
  app : ∀ p, X.obj p ≃ₗ[k] Y.obj p
  nat : ∀ {p q} (a : p ≤ q) (x : X.obj p), app q (X.arr a x) = Y.arr a (app p x)

def Iso.refl (X : Grid d k) : Iso X X where
  app p := LinearEquiv.refl k (X.obj p)
  nat _ _ := rfl

def Iso.symm (f : Iso X Y) : Iso Y X where
  app p := (f.app p).symm
  nat {p q} a x := by
    apply (f.app q).injective
    rw [LinearEquiv.apply_symm_apply, f.nat, LinearEquiv.apply_symm_apply]

def Iso.trans (f : Iso X Y) (g : Iso Y Z) : Iso X Z where
  app p := (f.app p).trans (g.app p)
  nat {p q} a x := by
    change g.app q (f.app q (X.arr a x)) = Z.arr a (g.app p (f.app p x))
    rw [f.nat, g.nat]

theorem Iso.mass_eq (f : Iso X Y) : X.mass = Y.mass := by
  have h : X.dim = Y.dim := funext fun p => congrArg Nat.cast (f.app p).finrank_eq
  rw [mass, mass, h]

def empty (d : ℕ) (k : Type u) [Field k] : Grid d k where
  obj _ := ModuleCat.of k (Fin 0 → k)
  finite _ := inferInstanceAs (FiniteDimensional k (Fin 0 → k))
  arr _ := LinearMap.id
  ident _ _ := rfl
  comp _ _ _ := rfl
  grid := ⟨∅, fun _ _ => Function.bijective_id⟩
  bounded := ⟨0, le_rfl, fun _ _ _ => Subsingleton.elim _ _⟩

def sum (X Y : Grid d k) : Grid d k where
  obj p := ModuleCat.of k (X.obj p × Y.obj p)
  finite p := by
    letI := X.finite p
    letI := Y.finite p
    exact inferInstanceAs (FiniteDimensional k (X.obj p × Y.obj p))
  arr a := (X.arr a).prodMap (Y.arr a)
  ident p x := Prod.ext (X.ident p x.1) (Y.ident p x.2)
  comp a b x := Prod.ext (X.comp a b x.1) (Y.comp a b x.2)
  grid := by
    obtain ⟨s, hs⟩ := X.grid
    obtain ⟨t, ht⟩ := Y.grid
    refine ⟨s ∪ t, fun a h => ?_⟩
    exact (hs a (h.subset Finset.subset_union_left)).prodMap
      (ht a (h.subset Finset.subset_union_right))
  bounded := by
    obtain ⟨R, hr, hx⟩ := X.bounded
    obtain ⟨S, _, hy⟩ := Y.bounded
    refine ⟨max R S, hr.trans (le_max_left _ _), fun p h x => ?_⟩
    exact Prod.ext (hx p (fun b => h (box_mono (le_max_left _ _) b)) x.1)
      (hy p (fun b => h (box_mono (le_max_right _ _) b)) x.2)

def Iso.sum (f : Iso X X') (g : Iso Y Y') : Iso (X.sum Y) (X'.sum Y') where
  app p := (f.app p).prodCongr (g.app p)
  nat a x := Prod.ext (f.nat a x.1) (g.nat a x.2)

def swap (X Y : Grid d k) : Iso (X.sum Y) (Y.sum X) where
  app p := LinearEquiv.prodComm k (X.obj p) (Y.obj p)
  nat _ _ := rfl

def assoc (X Y Z : Grid d k) : Iso ((X.sum Y).sum Z) (X.sum (Y.sum Z)) where
  app p := LinearEquiv.prodAssoc k (X.obj p) (Y.obj p) (Z.obj p)
  nat _ _ := rfl

def unit (X : Grid d k) : Iso (X.sum (empty d k)) X where
  app p := LinearEquiv.prodUnique (R := k) (M := X.obj p) (M₂ := Fin 0 → k)
  nat _ _ := rfl

theorem mass_empty (d : ℕ) (k : Type u) [Field k] : (empty d k).mass = 0 := by
  change (∫ _ : Grade d, (finrank k (Fin 0 → k) : ℝ)) = 0
  simp only [finrank_zero_of_subsingleton, Nat.cast_zero, integral_zero]

theorem mass_sum (X Y : Grid d k) : (X.sum Y).mass = X.mass + Y.mass := by
  have h : (X.sum Y).dim = fun p => X.dim p + Y.dim p := by
    funext p
    letI := X.finite p
    letI := Y.finite p
    change (finrank k (X.obj p × Y.obj p) : ℝ) = _
    rw [finrank_prod, Nat.cast_add]
    rfl
  rw [mass, h, integral_add X.integrable_dim Y.integrable_dim]
  rfl

def isoSetoid (d : ℕ) (k : Type u) [Field k] : Setoid (Grid d k) where
  r X Y := Nonempty (Iso X Y)
  iseqv := ⟨fun X => ⟨Iso.refl X⟩, fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end Grid

abbrev Space (d : ℕ) (k : Type u) [Field k] := Quotient (Grid.isoSetoid d k)
def cls (X : Grid d k) : Space d k := Quotient.mk (Grid.isoSetoid d k) X

theorem cls_eq {X Y : Grid d k} (f : Grid.Iso X Y) : cls X = cls Y :=
  Quotient.sound (show Nonempty (Grid.Iso X Y) from ⟨f⟩)

theorem cls_eq_iff {X Y : Grid d k} : cls X = cls Y ↔ Nonempty (Grid.Iso X Y) :=
  ⟨fun h => Quotient.exact h, fun ⟨f⟩ => cls_eq f⟩

instance : Zero (Space d k) := ⟨cls (Grid.empty d k)⟩

instance : Add (Space d k) where
  add x y := Quotient.liftOn₂ x y (fun X Y => cls (X.sum Y)) (by
    rintro X Y X' Y' ⟨f⟩ ⟨g⟩
    exact cls_eq (f.sum g))

theorem cls_sum (X Y : Grid d k) : cls (X.sum Y) = cls X + cls Y := rfl

instance : AddCommMonoid (Space d k) where
  zero_add x := Quotient.inductionOn x fun X => cls_eq ((Grid.swap _ X).trans (Grid.unit X))
  add_zero x := Quotient.inductionOn x fun X => cls_eq (Grid.unit X)
  add_comm x y := Quotient.inductionOn₂ x y fun X Y => cls_eq (Grid.swap X Y)
  add_assoc x y z := Quotient.inductionOn₃ x y z fun X Y Z => cls_eq (Grid.assoc X Y Z)
  nsmul := nsmulRec

def total (d : ℕ) (k : Type u) [Field k] : Space d k →+ ℝ where
  toFun x := Quotient.liftOn x Grid.mass (by rintro X Y ⟨f⟩; exact f.mass_eq)
  map_zero' := Grid.mass_empty d k
  map_add' x y := Quotient.inductionOn₂ x y fun X Y => Grid.mass_sum X Y

theorem total_cls (X : Grid d k) : total d k (cls X) = X.mass := rfl

theorem total_nonneg (x : Space d k) : 0 ≤ total d k x :=
  Quotient.inductionOn x fun X => X.mass_nonneg

end TensorTDA.R3.Interpolation
end

/-!
# Comparison maps and the usual shifted interleaving

A cross arrow is defined whenever the target dominates the shifted source.
Its two triangle laws say precisely how the boundary maps extend to larger
targets. The equivalence with ordinary shifted maps is proved below.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]
variable {p q r : Grade d} {e h l : ℝ}

def up (p : Grade d) (h : ℝ) := p + diag d h
def Gap (h : ℝ) (p q : Grade d) : Prop := up p h ≤ q

theorem up_mono (a : p ≤ q) (h : ℝ) : up p h ≤ up q h :=
  fun i => add_le_add_left (a i) h

theorem Gap.edge (p : Grade d) (h : ℝ) : Gap h p (up p h) := le_rfl

theorem Gap.pre (a : p ≤ q) (b : Gap h q r) : Gap h p r := (up_mono a h).trans b
theorem Gap.post (a : Gap h p q) (b : q ≤ r) : Gap h p r := le_trans a b

theorem Gap.lower (a : Gap h p q) (eh : e ≤ h) : Gap e p q :=
  fun i => (add_le_add_right eh (p i)).trans (a i)

theorem Gap.le (a : Gap h p q) (hh : 0 ≤ h) : p ≤ q :=
  fun i => (le_add_of_nonneg_right hh).trans (a i)

theorem Gap.tail (a : Gap l p q) (eh : e+h ≤ l) : Gap h (up p e) q := by
  intro i
  change p i + e + h ≤ q i
  rw [add_assoc]
  exact a.lower eh i

namespace Grid
variable {X Y Z X' Y' : Grid d k}

/-- A single natural transformation to the diagram shifted by h. -/
structure Shift (h : ℝ) (X Y : Grid d k) where
  app : ∀ p, X.obj p →ₗ[k] Y.obj (up p h)
  nat : ∀ {p q} (a : p ≤ q) (x : X.obj p),
    app q (X.arr a x) = Y.arr (up_mono a h) (app p x)

/-- The standard two maps with returns into the twice shifted diagram. -/
structure Interleaving (h : ℝ) (X Y : Grid d k) where
  nn : 0 ≤ h
  f : Shift h X Y
  g : Shift h Y X
  fg : ∀ p (x : X.obj p), g.app (up p h) (f.app p x) =
    X.arr (((Gap.edge p h).le nn).trans ((Gap.edge _ h).le nn)) x
  gf : ∀ p (y : Y.obj p), f.app (up p h) (g.app p y) =
    Y.arr (((Gap.edge p h).le nn).trans ((Gap.edge _ h).le nn)) y

structure Cross (h : ℝ) (X Y : Grid d k) where
  app : ∀ {p q}, Gap h p q → X.obj p →ₗ[k] Y.obj q
  pre : ∀ {p q r} (a : p ≤ q) (b : Gap h q r) (x : X.obj p),
    app b (X.arr a x) = app (Gap.pre a b) x
  post : ∀ {p q r} (a : Gap h p q) (b : q ≤ r) (x : X.obj p),
    Y.arr b (app a x) = app (a.post b) x

def Returns (hh : 0 ≤ h) (f : Cross h X Y) (g : Cross h Y X) : Prop :=
  ∀ {p q r} (a : Gap h p q) (b : Gap h q r) (x : X.obj p),
    g.app b (f.app a x) = X.arr ((a.le hh).trans (b.le hh)) x

structure Link (h : ℝ) (X Y : Grid d k) where
  nn : 0 ≤ h
  f : Cross h X Y
  g : Cross h Y X
  fg : Returns nn f g
  gf : Returns nn g f

def Shift.extend (f : Shift h X Y) : Cross h X Y where
  app {p q} a := (Y.arr a).comp (f.app p)
  pre {p q r} a b x := by
    change Y.arr b (f.app q (X.arr a x)) = _
    rw [f.nat, Y.comp]
    rfl
  post a b x := Y.comp a b _

def Cross.restrict (f : Cross h X Y) : Shift h X Y where
  app p := f.app (Gap.edge p h)
  nat {p q} a x := by
    rw [f.pre, f.post]

theorem Cross.extend_restrict (f : Cross h X Y) (a : Gap h p q) (x : X.obj p) :
    f.restrict.extend.app a x = f.app a x :=
  f.post (Gap.edge p h) a x

theorem Shift.restrict_extend (f : Shift h X Y) (p : Grade d) (x : X.obj p) :
    f.extend.restrict.app p x = f.app p x :=
  Y.ident _ _

theorem Shift.returns {hh : 0 ≤ h} (f : Shift h X Y) (g : Shift h Y X)
    (ret : ∀ p (x : X.obj p), g.app (up p h) (f.app p x) =
      X.arr (((Gap.edge p h).le hh).trans ((Gap.edge _ h).le hh)) x) :
    Returns hh f.extend g.extend := by
  intro p q r a b x
  change X.arr b (g.app q (Y.arr a (f.app p x))) = _
  rw [g.nat, ret, X.comp, X.comp]

def Interleaving.link (F : Interleaving h X Y) : Link h X Y :=
  ⟨F.nn, F.f.extend, F.g.extend, F.f.returns (hh := F.nn) F.g F.fg,
   F.g.returns (hh := F.nn) F.f F.gf⟩

def Link.interleaving (F : Link h X Y) : Interleaving h X Y :=
  ⟨F.nn, F.f.restrict, F.g.restrict,
   fun p x => F.fg (Gap.edge p h) (Gap.edge _ h) x,
   fun p y => F.gf (Gap.edge p h) (Gap.edge _ h) y⟩

theorem link_iff : Nonempty (Link h X Y) ↔ Nonempty (Interleaving h X Y) :=
  ⟨Nonempty.map Link.interleaving, Nonempty.map Interleaving.link⟩

def Link.rev (F : Link h X Y) : Link h Y X :=
  ⟨F.nn, F.g, F.f, F.gf, F.fg⟩

def Cross.grow (f : Cross e X Y) (eh : e ≤ h) : Cross h X Y where
  app a := f.app (a.lower eh)
  pre a b x := f.pre a (b.lower eh) x
  post a b x := f.post (a.lower eh) b x

def Link.grow (F : Link e X Y) (eh : e ≤ h) : Link h X Y :=
  ⟨F.nn.trans eh, F.f.grow eh, F.g.grow eh,
    fun a b x => F.fg (a.lower eh) (b.lower eh) x,
    fun a b x => F.gf (a.lower eh) (b.lower eh) x⟩

def Cross.sum (f : Cross h X Y) (g : Cross h X' Y') : Cross h (X.sum X') (Y.sum Y') where
  app a := (f.app a).prodMap (g.app a)
  pre a b x := Prod.ext (f.pre a b x.1) (g.pre a b x.2)
  post a b x := Prod.ext (f.post a b x.1) (g.post a b x.2)

def Link.sum (F : Link h X Y) (G : Link h X' Y') : Link h (X.sum X') (Y.sum Y') :=
  ⟨F.nn, F.f.sum G.f, F.g.sum G.g,
    fun a b x => Prod.ext (F.fg a b x.1) (G.fg a b x.2),
    fun a b x => Prod.ext (F.gf a b x.1) (G.gf a b x.2)⟩

def Cross.join (f : Cross e X Y) (g : Cross h Y Z) (eh : e+h ≤ l) : Cross l X Z where
  app {p q} a := (g.app (a.tail eh)).comp (f.app (Gap.edge p e))
  pre {p q r} a b x := by
    change g.app (b.tail eh) (f.app (Gap.edge q e) (X.arr a x)) = _
    rw [f.pre]
    have sq := f.post (Gap.edge p e) (up_mono a e) x
    rw [← sq, g.pre]
    rfl
  post a b x := g.post (a.tail eh) b _

theorem Link.join_ret (F : Link e X Y) (G : Link h Y Z) (a : e+h ≤ l) (b : h+e ≤ l) :
    Returns ((add_nonneg F.nn G.nn).trans a) (F.f.join G.f a) (G.g.join F.g b) := by
  intro p q r u v x
  change F.g.app (v.tail b) (G.g.app (Gap.edge q h)
    (G.f.app (u.tail a) (F.f.app (Gap.edge p e) x))) = _
  rw [G.fg, F.f.post, F.fg]

def Link.join (F : Link e X Y) (G : Link h Y Z) : Link (e+h) X Z :=
  let b : h+e ≤ e+h := (add_comm _ _).le
  ⟨add_nonneg F.nn G.nn, F.f.join G.f le_rfl, G.g.join F.g b,
   F.join_ret G le_rfl b, G.rev.join_ret F.rev b le_rfl⟩

def Iso.cross (f : Iso X Y) : Cross 0 X Y where
  app {p q} a := (Y.arr (a.le le_rfl)).comp (f.app p).toLinearMap
  pre {p q r} a b x := by
    change Y.arr _ (f.app q (X.arr a x)) = _
    rw [f.nat, Y.comp]
    rfl
  post a b x := Y.comp (a.le le_rfl) b _

def Iso.link (f : Iso X Y) : Link 0 X Y where
  nn := le_rfl
  f := f.cross
  g := f.symm.cross
  fg := by
    intro p q r a b x
    change X.arr (b.le le_rfl) ((f.app q).symm (Y.arr (a.le le_rfl) (f.app p x))) = _
    rw [← f.nat, LinearEquiv.symm_apply_apply, X.comp]
  gf := by
    intro p q r a b x
    change Y.arr (b.le le_rfl) (f.app q (X.arr (a.le le_rfl) ((f.app p).symm x))) = _
    rw [f.nat, LinearEquiv.apply_symm_apply, Y.comp]

theorem Link.congr (F : Link h X Y) (a : Iso X X') (b : Iso Y Y') :
    Nonempty (Link h X' Y') := by
  have j := (a.symm.link.join F).join b.link
  rw [zero_add, add_zero] at j
  exact ⟨j⟩

def Cross.zero (h : ℝ) (X Y : Grid d k) : Cross h X Y where
  app _ := 0
  pre _ _ _ := rfl
  post _ b _ := map_zero (Y.arr b)

theorem link_empty [NeZero d] (X : Grid d k) : ∃ h, 0 < h ∧ Nonempty (Link h X (empty d k)) := by
  obtain ⟨R, hr, hx⟩ := X.bounded
  let h := 2 * R + 1
  have hh : 0 < h := by unfold h; linarith only [hr]
  refine ⟨h, hh, ⟨⟨hh.le, Cross.zero _ _ _, Cross.zero _ _ _, ?_, ?_⟩⟩⟩
  · intro p q r a b x
    change 0 = X.arr _ x
    by_cases hp : p ∈ box d R
    · have hn : r ∉ box d R := by
        intro ht
        have h₁ : -R ≤ p 0 := hp.1 0
        have h₂ : r 0 ≤ R := ht.2 0
        have h₃ : p 0 + (2 * R + 1) ≤ q 0 := a 0
        have h₄ := b.le hh.le 0
        linarith only [h₁, h₂, h₃, h₄]
      exact (hx r hn _).symm
    · rw [hx p hp x, map_zero]
  · intro p q r a b x
    exact Subsingleton.elim (α := Fin 0 → k) _ _

end Grid

open Grid

/-- The ordinary interleaving relation on natural isomorphism classes. -/
def step (h : ℝ) (x y : Space d k) : Prop :=
  Quotient.liftOn₂ x y (fun X Y => Nonempty (Link h X Y)) (by
    rintro X Y X' Y' ⟨a⟩ ⟨b⟩
    exact propext ⟨fun ⟨F⟩ => F.congr a b, fun ⟨F⟩ => F.congr a.symm b.symm⟩)

theorem step_cls (X Y : Grid d k) (h : ℝ) :
    step h (cls X) (cls Y) ↔ Nonempty (Interleaving h X Y) :=
  link_iff

theorem step_same (hh : 0 ≤ h) (x : Space d k) : step h x x :=
  Quotient.inductionOn x fun X => ⟨(Iso.refl X).link.grow hh⟩

theorem step_reverse {x y : Space d k} : step h x y → step h y x :=
  Quotient.inductionOn₂ x y fun _ _ => Nonempty.map Link.rev

theorem step_increase {x y : Space d k} (eh : e ≤ h) : step e x y → step h x y :=
  Quotient.inductionOn₂ x y fun _ _ => Nonempty.map (fun F => Link.grow F eh)

theorem step_compose {x y z : Space d k} : step e x y → step h y z → step (e+h) x z := by
  induction x, y, z using Quotient.inductionOn₃ with
  | _ X Y Z =>
    change Nonempty (Link e X Y) → Nonempty (Link h Y Z) → Nonempty (Link _ X Z)
    rintro ⟨F⟩ ⟨G⟩
    exact ⟨F.join G⟩

theorem step_direct {x y x' y' : Space d k} :
    step h x y → step h x' y' → step h (x+x') (y+y') := by
  induction x, y using Quotient.inductionOn₂ with
  | _ X Y =>
    induction x', y' using Quotient.inductionOn₂ with
    | _ X' Y' =>
      change Nonempty (Link h X Y) → Nonempty (Link h X' Y') →
        Nonempty (Link h (X.sum X') (Y.sum Y'))
      rintro ⟨F⟩ ⟨G⟩
      exact ⟨F.sum G⟩

theorem step_bounded [NeZero d] (x : Space d k) : ∃ h, 0 < h ∧ step h x 0 :=
  Quotient.inductionOn x Grid.link_empty

end TensorTDA.R3.Interpolation
end

/-!
# The two-layer diagram and its image squares
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]
variable {h : ℝ} {p q : Grade d}

theorem reach_same {b : Bool} (a : reach h (b,p) (b,q)) : p ≤ q := by
  intro i
  simpa using a i

theorem reach_of_le (h : ℝ) (b : Bool) (a : p ≤ q) : reach h (b,p) (b,q) := by
  intro i
  simpa using a i

namespace Grid.Link
variable {X Y : Grid d k} (F : Link h X Y)

def layer (X Y : Grid d k) : Bool → Grid d k
  | false => X
  | true => Y

def arrow {i j : Bool} (a : reach h (i,p) (j,q)) :
    (layer X Y i).obj p →ₗ[k] (layer X Y j).obj q := by
  cases i <;> cases j
  · exact X.arr (reach_same a)
  · exact F.f.app a
  · exact F.g.app a
  · exact Y.arr (reach_same a)

/-- All eight triangle types follow from diagram laws, naturality or returns. -/
def twin : Twin.{u,u} d k h where
  delay := F.nn
  obj z := (layer X Y z.1).obj z.2
  finite z := (layer X Y z.1).finite z.2
  arr {z w} a := F.arrow (p := z.2) (q := w.2) (i := z.1) (j := w.1) a
  identity := by
    rintro ⟨i,p⟩ x
    cases i
    · exact X.ident p x
    · exact Y.ident p x
  commute := by
    rintro ⟨i,p⟩ ⟨j,q⟩ ⟨l,r⟩ a b c x
    cases i <;> cases j <;> cases l
    · exact X.comp (reach_same a) (reach_same b) x
    · exact F.f.pre (reach_same a) b x
    · exact F.fg a b x
    · exact F.f.post a (reach_same b) x
    · exact F.g.post a (reach_same b) x
    · exact F.gf a b x
    · exact F.g.pre (reach_same a) b x
    · exact Y.comp (reach_same a) (reach_same b) x

end Grid.Link

namespace Squares
variable (W : Twin.{u,u} d k h) {Q R : Frame d h}

/-- A rectangle maps to the next one through either pair of corners. -/
theorem square (a : Moves Q R) (x : W.obj Q.i × W.obj Q.j) :
    W.T R ((W.arr a.i).prodMap (W.arr a.j) x) =
      (W.arr a.l).prodMap (W.arr a.m) (W.T Q x) := by
  apply Prod.ext
  · change W.arr R.il (W.arr a.i x.1) + W.arr R.jl (W.arr a.j x.2) =
      W.arr a.l (W.arr Q.il x.1 + W.arr Q.jl x.2)
    rw [map_add, W.diamond a.i R.il Q.il a.l, W.diamond a.j R.jl Q.jl a.l]
  · change W.arr R.im' (W.arr a.i x.1) + W.arr R.jm (W.arr a.j x.2) =
      W.arr a.m (W.arr Q.im' x.1 + W.arr Q.jm x.2)
    rw [map_add, W.diamond a.i R.im' Q.im' a.m, W.diamond a.j R.jm Q.jm a.m]

theorem transport_bijective (a : Moves Q R) (hi : Bijective (W.arr a.i))
    (hj : Bijective (W.arr a.j)) (hl : Bijective (W.arr a.l)) (hm : Bijective (W.arr a.m)) :
    Bijective (W.transport a) := by
  constructor
  · intro x y he
    apply Subtype.ext
    exact (hl.prodMap hm).injective (congrArg Subtype.val he)
  · rintro ⟨_, x, rfl⟩
    obtain ⟨z, hz⟩ := (hi.prodMap hj).surjective x
    subst x
    exact ⟨⟨_, z, rfl⟩, Subtype.ext (square W a z).symm⟩

/-- At any common later node the two output components give the same vector. -/
theorem output_eq {z : Node d} (a : reach h Q.l z) (b : reach h Q.m z)
    (x : (W.T Q).range) : W.arr a x.val.1 = W.arr b x.val.2 := by
  obtain ⟨_, ⟨s,t⟩, rfl⟩ := x
  change W.arr a (W.arr Q.il s + W.arr Q.jl t) =
    W.arr b (W.arr Q.im' s + W.arr Q.jm t)
  rw [map_add, map_add, W.diamond Q.il a Q.im' b, W.diamond Q.jl a Q.jm b]

theorem arr_bijective {z w : Node d} (a : reach h z w) (b : reach h w z) :
    Bijective (W.arr a) := by
  have rt : LeftInverse (W.arr b) (W.arr a) := fun x =>
    (W.commute a b (reach_refl h z) x).trans (W.identity z x)
  have lt : RightInverse (W.arr b) (W.arr a) := fun x =>
    (W.commute b a (reach_refl h w) x).trans (W.identity w x)
  exact ⟨rt.injective, lt.surjective⟩

end Squares
end TensorTDA.R3.Interpolation
end

/-!
# Interpolation in the category of bounded finite-grid diagrams

The image of the two-by-two block is taken grade by grade. Its arrows are
restrictions of the two output arrows. Both the grid and the support bound
are constructed here, before applying any integration lemma.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]
variable {h t u e : ℝ} {p q : Grade d}

def cuts (s : Finset ℝ) (t : ℝ) : Finset ℝ :=
  s.image (fun c => c + t) ∪ s.image (fun c => c - t)

theorem Flat.input {s : Finset ℝ} (a : Flat (cuts s t) p q) :
    Flat s (p - diag d t) (q - diag d t) := by
  intro i c hc hq
  exact (le_sub_iff_add_le).mpr
    (a i (c+t) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
      ((le_sub_iff_add_le).mp hq))

theorem Flat.output {s : Finset ℝ} (a : Flat (cuts s t) p q) :
    Flat s (p + diag d t) (q + diag d t) := by
  intro i c hc hq
  exact (sub_le_iff_le_add).mp
    (a i (c-t) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
      ((sub_le_iff_le_add).mpr hq))

theorem outside {R S : ℝ} (hp : p ∉ box d (S+h)) (hrs : R ≤ S)
    (ht : t ∈ Icc 0 h) : p + diag d t ∉ box d R := by
  intro hz
  apply hp
  constructor
  · intro i
    have h₁ : -R ≤ p i + t := hz.1 i
    change -(S+h) ≤ p i
    linarith only [h₁, hrs, ht.2]
  · intro i
    have h₂ : p i + t ≤ R := hz.2 i
    change p i ≤ S+h
    linarith only [h₂, hrs, ht.1, ht.2]

theorem stationary (ht : t ∈ Icc 0 h) (a : p ≤ q) :
    Moves (frame p t ht) (frame q t ht) :=
  frame_moves ht ht (fun i => by simpa using a i)

theorem mobile (ht : t ∈ Icc 0 h) (hu : u ∈ Icc 0 h) (he : |u-t| ≤ e)
    (a : Gap e p q) : Moves (frame p t ht) (frame q u hu) :=
  frame_moves ht hu (a.lower he)

namespace Grid.Link

variable {X Y : Grid d k} (F : Link h X Y)

/-- At every fixed time the four translated grids provide a common refinement. -/
theorem image_grid (ht : t ∈ Icc 0 h) :
    ∃ s : Finset ℝ, ∀ {p q : Grade d} (a : p ≤ q), Flat s p q →
      Bijective (F.twin.transport (stationary ht a)) := by
  obtain ⟨s, hs⟩ := X.grid
  obtain ⟨r, hr⟩ := Y.grid
  refine ⟨cuts s t ∪ cuts r (h-t), ?_⟩
  intro p q a g
  have gs := g.subset Finset.subset_union_left
  have gr := g.subset Finset.subset_union_right
  apply Squares.transport_bijective
  · exact hs (show p - diag d t ≤ q - diag d t from fun i => sub_le_sub (a i) le_rfl) gs.input
  · exact hr (show p - diag d (h-t) ≤ q - diag d (h-t) from fun i => sub_le_sub (a i) le_rfl) gr.input
  · exact hs (up_mono a t) gs.output
  · exact hr (up_mono a (h-t)) gr.output

theorem image_bound (ht : t ∈ Icc 0 h) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p, p ∉ box d R →
      ∀ z : (F.twin.T (frame p t ht)).range, z = 0 := by
  obtain ⟨R, hr, hx⟩ := X.bounded
  obtain ⟨S, _, hy⟩ := Y.bounded
  refine ⟨max R S + h, add_nonneg (hr.trans (le_max_left _ _)) F.nn, ?_⟩
  intro p hp z
  apply Subtype.ext
  exact Prod.ext (hx _ (outside hp (le_max_left _ _) ht) z.val.1)
    (hy _ (outside hp (le_max_right _ _) (opposite ht)) z.val.2)

/-- This object has the actual image vector spaces as its fibres. -/
def image (ht : t ∈ Icc 0 h) : Grid d k where
  obj p := ModuleCat.of k (F.twin.T (frame p t ht)).range
  finite p := by
    letI := F.twin.finite (frame p t ht).l
    letI := F.twin.finite (frame p t ht).m
    exact inferInstanceAs (FiniteDimensional k (F.twin.T (frame p t ht)).range)
  arr a := F.twin.transport (stationary ht a)
  ident _ x := F.twin.transport_identity x
  comp a b x := F.twin.transport_comp (stationary ht a) (stationary ht b)
    (stationary ht (a.trans b)) x
  grid := F.image_grid ht
  bounded := F.image_bound ht

theorem image_dim (ht : t ∈ Icc 0 h) : (F.image ht).dim = F.twin.r t ht := rfl

/-- Pointwise inequality with the required offset in the second rank. -/
theorem image_rank_pair (ht : t ∈ Icc 0 h) (p : Grade d) :
    (F.image ht).dim p + (F.image (opposite ht)).dim (p - diag d h) ≤
      X.dim (p - diag d t) + Y.dim (p - diag d (h-t)) :=
  F.twin.rank_pair_at t ht p

/-- Complementary-time mass, with no integrability hypotheses. -/
theorem image_mass_pair (ht : t ∈ Icc 0 h) :
    (F.image ht).mass + (F.image (opposite ht)).mass ≤ X.mass + Y.mass :=
  F.twin.interpolation_mass t ht (F.image ht).integrable_dim
    (F.image (opposite ht)).integrable_dim X.integrable_dim Y.integrable_dim

/-- Actual arrows between two slices at any sufficient delay. -/
def move (ht : t ∈ Icc 0 h) (hu : u ∈ Icc 0 h) (he : |u-t| ≤ e) :
    Cross e (F.image ht) (F.image hu) where
  app a := F.twin.transport (mobile ht hu he a)
  pre a b x := F.twin.transport_comp (stationary ht a) (mobile ht hu he b)
    (mobile ht hu he (Gap.pre a b)) x
  post a b x := F.twin.transport_comp (mobile ht hu he a) (stationary hu b)
    (mobile ht hu he (a.post b)) x

/-- Comparisons are compatible for arbitrary triples of interpolation times. -/
theorem move_comp {v e' e'' : ℝ} {r : Grade d} (ht : t ∈ Icc 0 h)
    (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h) (he : |u-t| ≤ e)
    (he' : |v-u| ≤ e') (he'' : |v-t| ≤ e'')
    (a : Gap e p q) (b : Gap e' q r) (c : Gap e'' p r)
    (x : (F.image ht).obj p) :
    (F.move hu hv he').app b ((F.move ht hu he).app a x) = (F.move ht hv he'').app c x :=
  F.twin.transport_comp (mobile ht hu he a) (mobile hu hv he' b) (mobile ht hv he'' c) x

def compare (ht : t ∈ Icc 0 h) (hu : u ∈ Icc 0 h) (he : |u-t| ≤ e) :
    Link e (F.image ht) (F.image hu) where
  nn := (abs_nonneg _).trans he
  f := F.move ht hu he
  g := F.move hu ht ((abs_sub_comm _ _).le.trans he)
  fg := by
    intro p q r a b x
    have he' := (abs_nonneg _).trans he
    exact F.twin.transport_comp (mobile ht hu he a)
      (mobile hu ht ((abs_sub_comm _ _).le.trans he) b)
      (stationary ht ((a.le he').trans (b.le he'))) x
  gf := by
    intro p q r a b x
    have he' := (abs_nonneg _).trans he
    exact F.twin.transport_comp (mobile hu ht ((abs_sub_comm _ _).le.trans he) a)
      (mobile ht hu he b) (stationary hu ((a.le he').trans (b.le he'))) x

def short (ht : t ∈ Icc 0 h) (hu : u ∈ Icc 0 h) :
    Interleaving |u-t| (F.image ht) (F.image hu) :=
  (F.compare ht hu le_rfl).interleaving

end Grid.Link
end TensorTDA.R3.Interpolation
end

/-!
# Endpoint natural isomorphisms and recovery of the chosen comparison

The isomorphisms project out of the image and transport along the equality
p + 0 = p. The endpoint cross maps commute with these isomorphisms on
every allowed pair of grades, hence also on the exact shift boundary.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]
variable {h : ℝ} {p q : Grade d}

theorem start (hh : 0 ≤ h) : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh⟩
theorem finish (hh : 0 ≤ h) : h ∈ Icc 0 h := ⟨hh, le_rfl⟩

theorem start_out (hh : 0 ≤ h) (p : Grade d) :
    reach h (frame p 0 (start hh)).l (false,p) := by
  intro i
  simp [frame, diag]

theorem start_in (hh : 0 ≤ h) (p : Grade d) :
    reach h (false,p) (frame p 0 (start hh)).l := by
  intro i
  simp [frame, diag]

theorem finish_out (hh : 0 ≤ h) (p : Grade d) :
    reach h (frame p h (finish hh)).m (true,p) := by
  intro i
  simp [frame, diag]

theorem finish_in (hh : 0 ≤ h) (p : Grade d) :
    reach h (true,p) (frame p h (finish hh)).m := by
  intro i
  simp [frame, diag]

theorem end_delay (hh : 0 ≤ h) : |h-0| ≤ h := by rw [sub_zero, abs_of_nonneg hh]

theorem rev_delay (hh : 0 ≤ h) : |0-h| ≤ h := (abs_sub_comm _ _).le.trans (end_delay hh)

namespace Squares

variable (W : Twin.{u,u} d k h)

def project₁ (p : Grade d) :
    (W.T (frame p 0 (start W.delay))).range ≃ₗ[k] W.obj (false,p) :=
  let Q := frame p 0 (start W.delay)
  LinearEquiv.ofBijective
    ((W.arr (start_out W.delay p)).comp
      ((LinearMap.fst k (W.obj Q.l) (W.obj Q.m)).comp (W.T Q).range.subtype))
    ((arr_bijective W (start_out W.delay p) (start_in W.delay p)).comp (W.endpoint_left p))

def project₂ (p : Grade d) :
    (W.T (frame p h (finish W.delay))).range ≃ₗ[k] W.obj (true,p) :=
  let Q := frame p h (finish W.delay)
  LinearEquiv.ofBijective
    ((W.arr (finish_out W.delay p)).comp
      ((LinearMap.snd k (W.obj Q.l) (W.obj Q.m)).comp (W.T Q).range.subtype))
    ((arr_bijective W (finish_out W.delay p) (finish_in W.delay p)).comp (W.endpoint_right p))

theorem recover_lr (a : Gap h p q) (x : (W.T (frame p 0 (start W.delay))).range) :
    project₂ W q (W.transport (mobile (start W.delay) (finish W.delay) (end_delay W.delay) a) x) =
      W.arr (p := (false,p)) (q := (true,q)) a (project₁ W p x) := by
  let m := mobile (start W.delay) (finish W.delay) (end_delay W.delay) a
  have c : reach h (false,p) (true,q) := a
  have hl := reach_trans W.delay (start_out W.delay p) c
  have hm := reach_trans W.delay m.m (finish_out W.delay q)
  exact (W.commute m.m (finish_out W.delay q) hm x.val.2).trans
    ((output_eq W hl hm x).symm.trans (W.commute (start_out W.delay p) c hl x.val.1).symm)

theorem recover_rl (a : Gap h p q) (x : (W.T (frame p h (finish W.delay))).range) :
    project₁ W q (W.transport (mobile (finish W.delay) (start W.delay) (rev_delay W.delay) a) x) =
      W.arr (p := (true,p)) (q := (false,q)) a (project₂ W p x) := by
  let m := mobile (finish W.delay) (start W.delay) (rev_delay W.delay) a
  have c : reach h (true,p) (false,q) := a
  have hl := reach_trans W.delay m.l (start_out W.delay q)
  have hm := reach_trans W.delay (finish_out W.delay p) c
  exact (W.commute m.l (start_out W.delay q) hl x.val.1).trans
    ((output_eq W hl hm x).trans (W.commute (finish_out W.delay p) c hm x.val.2).symm)

end Squares

namespace Grid.Link
variable {X Y : Grid d k} (F : Link h X Y)

def left : Iso (F.image (start F.nn)) X where
  app := Squares.project₁ F.twin
  nat {p q} a x :=
    F.twin.diamond (stationary (start F.nn) a).l (start_out F.nn q)
      (start_out F.nn p) (reach_of_le h false a) x.val.1

def right : Iso (F.image (finish F.nn)) Y where
  app := Squares.project₂ F.twin
  nat {p q} a x :=
    F.twin.diamond (stationary (finish F.nn) a).m (finish_out F.nn q)
      (finish_out F.nn p) (reach_of_le h true a) x.val.2

def full : Link h (F.image (start F.nn)) (F.image (finish F.nn)) :=
  F.compare _ _ (end_delay F.nn)

theorem recover_f (a : Gap h p q) (x : (F.image (start F.nn)).obj p) :
    F.right.app q (F.full.f.app a x) = F.f.app a (F.left.app p x) :=
  Squares.recover_lr F.twin a x

theorem recover_g (a : Gap h p q) (y : (F.image (finish F.nn)).obj p) :
    F.left.app q (F.full.g.app a y) = F.g.app a (F.right.app p y) :=
  Squares.recover_rl F.twin a y

end Grid.Link

namespace Grid.Interleaving
variable {X Y : Grid d k} (I : Interleaving h X Y)

/-- Returning to ordinary shifted maps recovers the given forward map. -/
theorem recover_f (p : Grade d) (x : (I.link.image (start I.nn)).obj p) :
    I.link.right.app (up p h) (I.link.full.interleaving.f.app p x) =
      I.f.app p (I.link.left.app p x) :=
  (I.link.recover_f (Gap.edge p h) x).trans (I.f.restrict_extend p _)

/-- Returning to ordinary shifted maps recovers the given backward map. -/
theorem recover_g (p : Grade d) (y : (I.link.image (finish I.nn)).obj p) :
    I.link.left.app (up p h) (I.link.full.interleaving.g.app p y) =
      I.g.app p (I.link.right.app p y) :=
  (I.link.recover_g (Gap.edge p h) y).trans (I.g.restrict_extend p _)

end Grid.Interleaving
end TensorTDA.R3.Interpolation
end

/-!
# Concrete subdivision and the stabilizer cost

We instantiate all fields of the R2 geometry. The final statements use
ordinary shifted comparisons and infima over actual auxiliary diagrams.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]
open Filter Topology
open Grid
variable {h e t : ℝ} {X Y Z : Grid d k}

/-- A path of actual diagrams. The maps, including the endpoint comparison,
are specified by Link.compare, Link.left and Link.right. -/
theorem interpolation (I : Interleaving h X Y) :
    ∃ P : Icc (0 : ℝ) h → Grid d k,
      Nonempty (Iso (P ⟨0, start I.nn⟩) X) ∧
      Nonempty (Iso (P ⟨h, finish I.nn⟩) Y) ∧
      (∀ a b, Nonempty (Interleaving |b.val-a.val| (P a) (P b))) ∧
      (∀ a, (P a).mass + (P ⟨h-a.val, opposite a.property⟩).mass ≤ X.mass + Y.mass) :=
  ⟨fun a => I.link.image a.property, ⟨I.link.left⟩, ⟨I.link.right⟩,
    fun a b => ⟨I.link.short a.property b.property⟩, fun a => I.link.image_mass_pair a.property⟩

namespace Grid.Link
variable (F : Link h X Y)

/-- Totalization solely to use the R2 sampling theorem. -/
def curve (t : ℝ) : Space d k := by
  classical
  exact if ht : t ∈ Icc 0 h then cls (F.image ht) else 0

theorem curve_at (ht : t ∈ Icc 0 h) : F.curve t = cls (F.image ht) := by
  classical
  exact dif_pos ht

theorem curve_left : F.curve 0 = cls X := (F.curve_at (start F.nn)).trans (cls_eq F.left)

theorem curve_right : F.curve h = cls Y := (F.curve_at (finish F.nn)).trans (cls_eq F.right)

theorem curve_step {u : ℝ} (ht : t ∈ Icc 0 h) (hu : u ∈ Icc 0 h) (he : |u-t| ≤ e) :
    step e (F.curve t) (F.curve u) := by
  rw [F.curve_at ht, F.curve_at hu]
  exact ⟨F.compare ht hu he⟩

theorem curve_pair (ht : t ∈ Icc 0 h) :
    total d k (F.curve t) + total d k (F.curve (h-t)) ≤ total d k (cls X) + total d k (cls Y) := by
  rw [F.curve_at ht, F.curve_at (opposite ht)]
  exact F.image_mass_pair ht

end Grid.Link

/-- The complete R2 subdivision field, proved on isomorphism classes. -/
theorem subdivision {x y : Space d k} (j : ℕ) (hh : 0 < h) (hle : h ≤ ((j : ℝ)+1)*e) :
    step h x y → ∃ P : ℕ → Space d k,
      P 0 = x ∧ P (j+1) = y ∧
      (∀ i ≤ j, step e (P i) (P (i+1))) ∧
      (∀ i < j, total d k (P (i+1)) + total d k (P (j-1-i+1)) ≤ total d k x + total d k y) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ A B =>
    intro hw
    obtain ⟨F⟩ := (show Nonempty (Link h A B) from hw)
    refine sample_path (total d k) step j hh hle F.curve F.curve_left F.curve_right ?_
      (fun _ ht => F.curve_pair ht)
    intro a b ha hb hab hb'
    exact F.curve_step ha hb (by rwa [abs_of_nonneg (sub_nonneg.mpr hab)])

variable [NeZero d]

/-- There are no comparison or subdivision laws left as input parameters. -/
def geometry (d : ℕ) [NeZero d] (k : Type u) [Field k] : Geometry (Space d k) where
  mass := total d k
  nonnegative := total_nonneg
  step := step
  same hh := step_same hh.le
  reverse := step_reverse
  direct := step_direct
  increase _ he := step_increase he
  compose _ _ := step_compose
  bounded := step_bounded
  divide j _ hh hle := subdivision j hh hle

/-- Every positive delay admits an actual common auxiliary diagram. -/
theorem feasible (X Y : Grid d k) (he : 0 < e) :
    ∃ Z : Grid d k, Nonempty (Interleaving e (X.sum Z) (Y.sum Z)) := by
  obtain ⟨z, hz⟩ := (geometry d k).stabilizer_exists he (cls X) (cls Y)
  induction z using Quotient.inductionOn with
  | _ Z => exact ⟨Z, (step_cls _ _ _).mp hz⟩

/-- Infimum over all concrete diagrams used as a single common auxiliary object. -/
def cost (X Y : Grid d k) (h : ℝ) : ℝ :=
  sInf {r | ∃ Z : Grid d k, Nonempty (Interleaving h (X.sum Z) (Y.sum Z)) ∧ Z.mass = r}

theorem cost_eq (X Y : Grid d k) (h : ℝ) :
    cost X Y h = (geometry d k).cost (cls X) (cls Y) h := by
  unfold cost Geometry.cost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨Z, hz, he⟩
    exact ⟨cls Z, (step_cls _ _ _).mpr hz, he⟩
  · rintro ⟨z, hz, he⟩
    induction z using Quotient.inductionOn with
    | _ Z => exact ⟨Z, (step_cls _ _ _).mp hz, he⟩

/-- Witness version. A single h-comparison on the augmented pair yields
one e-comparison with exactly the claimed upper bound for the common summand. -/
theorem refine_witness (I : Interleaving h (X.sum Z) (Y.sum Z)) (J : ℕ)
    (he : 0 < e) (hh : 0 < h) (hj : 0 < J) (hle : h ≤ J * e) :
    ∃ W : Grid d k, Nonempty (Interleaving e (X.sum W) (Y.sum W)) ∧
      W.mass ≤ J * Z.mass + ((J : ℝ) - 1) * ((X.mass + Y.mass) / 2) := by
  cases J with
  | zero => exact (lt_irrefl _ hj).elim
  | succ j =>
    push_cast at hle ⊢
    let G := geometry d k
    have hw : G.step h (cls X + cls Z) (cls Y + cls Z) :=
      (step_cls _ _ _).mpr ⟨I⟩
    obtain ⟨P, hx, hy, hs, hp⟩ := G.divide j he hh hle hw
    have hc := G.telescope P j hs
    rw [hx, hy, add_assoc, add_assoc] at hc
    have hm := G.mass_inside P j hp
    rw [G.mean_add] at hm
    obtain ⟨W,hW⟩ := Quotient.exists_rep (cls Z + Geometry.inside P j)
    change cls W = cls Z + Geometry.inside P j at hW
    rw [← hW] at hc
    refine ⟨W, (step_cls _ _ _).mp hc, ?_⟩
    change G.mass (cls W) ≤ ((j : ℝ)+1) * G.mass (cls Z) +
      ((j : ℝ)+1-1) * G.mean (cls X) (cls Y)
    rw [hW, map_add]
    linarith only [hm]

/-- Integer refinement of the actual infimal cost, without an attainment assumption. -/
theorem refinement (X Y : Grid d k) (J : ℕ)
    (he : 0 < e) (hh : 0 < h) (hj : 0 < J) (hle : h ≤ J * e) :
    cost X Y e ≤ J * cost X Y h + ((J : ℝ)-1) * ((X.mass + Y.mass)/2) := by
  rw [cost_eq, cost_eq]
  exact (geometry d k).cost_refines (cls X) (cls Y) e h J he hh hj hle

theorem cost_limit (X Y : Grid d k) :
    Tendsto (fun e => e * cost X Y e) (𝓝[>] (0 : ℝ))
      (𝓝 (sInf {r : ℝ | ∃ h : ℝ, 0 < h ∧ h * (cost X Y h + (X.mass + Y.mass)/2) = r})) := by
  apply stabilization_limit (K := cost X Y) (A := (X.mass + Y.mass)/2)
  · intro h hh
    rw [cost_eq]
    exact (geometry d k).cost_nonneg _ _ _ hh
  · exact (geometry d k).mean_nonneg (cls X) (cls Y)
  · intro e h J he hh hj hle
    exact refinement X Y J he hh hj hle

end TensorTDA.R3.Interpolation
end

/-!
# Realization by a finite rectangular grid

Choose one representative per one-dimensional cut pattern. The choice is
automatically monotone since different patterns give ordered disjoint cells.
A comparison with the coordinatewise meet identifies the original diagram
naturally with the pullback of its restriction to these finitely many grades.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]

namespace Grid

def readCell (s : Finset ℝ) (c : ↥s → Bool) : ℝ := by
  classical
  exact if hc : ∃ x : ℝ, (fun a : ↥s => decide (a.val ≤ x)) = c then hc.choose else 0

def rep (s : Finset ℝ) (p : Grade d) : Grade d :=
  fun i => readCell s (code s p i)

theorem rep_finite (d : ℕ) (s : Finset ℝ) : (Set.range (rep (d := d) s)).Finite := by
  have h := Set.finite_range (fun b : Mask d s => fun i => readCell s (b i))
  exact h.subset (by rintro _ ⟨p,rfl⟩; exact ⟨code s p, rfl⟩)

theorem rep_constant (s : Finset ℝ) {p q : Grade d} (he : code s p = code s q) :
    rep s p = rep s q := by
  unfold rep
  rw [he]

theorem rep_at (s : Finset ℝ) (p : Grade d) (i : Fin d) (a : ↥s) :
    a.val ≤ rep s p i ↔ a.val ≤ p i := by
  classical
  have hc : ∃ x : ℝ, (fun b : ↥s => decide (b.val ≤ x)) = code s p i := ⟨p i, rfl⟩
  unfold rep readCell
  rw [dif_pos hc]
  simpa [code] using congrFun hc.choose_spec a

theorem rep_mono (d : ℕ) (s : Finset ℝ) : Monotone (rep (d := d) s) := by
  intro p q h i
  by_contra! hn
  have hc : code s p i = code s q i := by
    funext a
    have he : a.val ≤ p i ↔ a.val ≤ q i :=
      ⟨fun ha => ha.trans (h i), fun ha =>
        (rep_at s p i a).mp (((rep_at s q i a).mpr ha).trans hn.le)⟩
    simp only [code, he]
  exact hn.ne (congrArg (readCell s) hc.symm)

/-- Invariant grid constructibility gives a literal finite model.
All fibres and arrows in the target are obtained by evaluation at rep. -/
theorem finite_model (X : Grid d k) :
    ∃ s : Finset ℝ, ∃ E : ∀ p, X.obj p ≃ₗ[k] X.obj (rep s p),
      ∀ {p q} (a : p ≤ q) (x : X.obj p),
        E q (X.arr a x) = X.arr (rep_mono d s a) (E p x) := by
  obtain ⟨s, hs⟩ := X.grid
  let z (p : Grade d) := p ⊓ rep s p
  have lo (p : Grade d) : z p ≤ p := inf_le_left
  have hi (p : Grade d) : z p ≤ rep s p := inf_le_right
  have hl (p : Grade d) : Flat s (z p) p :=
    fun i c hc ha => le_inf ha ((rep_at s p i ⟨c,hc⟩).mpr ha)
  have hr (p : Grade d) : Flat s (z p) (rep s p) :=
    fun i c hc ha => le_inf ((rep_at s p i ⟨c,hc⟩).mp ha) ha
  let L (p : Grade d) := LinearEquiv.ofBijective (X.arr (lo p)) (hs _ (hl p))
  let R (p : Grade d) := LinearEquiv.ofBijective (X.arr (hi p)) (hs _ (hr p))
  let E (p : Grade d) := (L p).symm.trans (R p)
  have ev (p : Grade d) (x : X.obj (z p)) : E p (X.arr (lo p) x) = X.arr (hi p) x :=
    congrArg (R p) ((L p).symm_apply_apply x)
  refine ⟨s, E, ?_⟩
  intro p q a x
  have hz : z p ≤ z q := inf_le_inf a (rep_mono d s a)
  obtain ⟨v, rfl⟩ := (hs (lo p) (hl p)).surjective x
  rw [ev, X.comp, ← X.comp hz (lo q), ev, X.comp, X.comp]

end Grid
end TensorTDA.R3.Interpolation
end

/-! ## Kernel dependency reports -/
#print axioms TensorTDA.R3.Interpolation.Flat
#print axioms TensorTDA.R3.Interpolation.Flat.subset
#print axioms TensorTDA.R3.Interpolation.box
#print axioms TensorTDA.R3.Interpolation.box_mono
#print axioms TensorTDA.R3.Interpolation.Grid.dim
#print axioms TensorTDA.R3.Interpolation.Grid.mass
#print axioms TensorTDA.R3.Interpolation.Grid.mass_nonneg
#print axioms TensorTDA.R3.Interpolation.Grid.code
#print axioms TensorTDA.R3.Interpolation.Grid.code_meas
#print axioms TensorTDA.R3.Interpolation.Grid.dim_constant
#print axioms TensorTDA.R3.Interpolation.Grid.integrable_dim
#print axioms TensorTDA.R3.Interpolation.Grid.Iso.refl
#print axioms TensorTDA.R3.Interpolation.Grid.Iso.symm
#print axioms TensorTDA.R3.Interpolation.Grid.Iso.trans
#print axioms TensorTDA.R3.Interpolation.Grid.Iso.mass_eq
#print axioms TensorTDA.R3.Interpolation.Grid.empty
#print axioms TensorTDA.R3.Interpolation.Grid.sum
#print axioms TensorTDA.R3.Interpolation.Grid.Iso.sum
#print axioms TensorTDA.R3.Interpolation.Grid.swap
#print axioms TensorTDA.R3.Interpolation.Grid.assoc
#print axioms TensorTDA.R3.Interpolation.Grid.unit
#print axioms TensorTDA.R3.Interpolation.Grid.mass_empty
#print axioms TensorTDA.R3.Interpolation.Grid.mass_sum
#print axioms TensorTDA.R3.Interpolation.Grid.isoSetoid
#print axioms TensorTDA.R3.Interpolation.cls
#print axioms TensorTDA.R3.Interpolation.cls_eq
#print axioms TensorTDA.R3.Interpolation.cls_eq_iff
#print axioms TensorTDA.R3.Interpolation.cls_sum
#print axioms TensorTDA.R3.Interpolation.total
#print axioms TensorTDA.R3.Interpolation.total_cls
#print axioms TensorTDA.R3.Interpolation.total_nonneg
#print axioms TensorTDA.R3.Interpolation.up
#print axioms TensorTDA.R3.Interpolation.Gap
#print axioms TensorTDA.R3.Interpolation.up_mono
#print axioms TensorTDA.R3.Interpolation.Gap.edge
#print axioms TensorTDA.R3.Interpolation.Gap.pre
#print axioms TensorTDA.R3.Interpolation.Gap.post
#print axioms TensorTDA.R3.Interpolation.Gap.lower
#print axioms TensorTDA.R3.Interpolation.Gap.le
#print axioms TensorTDA.R3.Interpolation.Gap.tail
#print axioms TensorTDA.R3.Interpolation.Grid.Returns
#print axioms TensorTDA.R3.Interpolation.Grid.Shift.extend
#print axioms TensorTDA.R3.Interpolation.Grid.Cross.restrict
#print axioms TensorTDA.R3.Interpolation.Grid.Cross.extend_restrict
#print axioms TensorTDA.R3.Interpolation.Grid.Shift.restrict_extend
#print axioms TensorTDA.R3.Interpolation.Grid.Shift.returns
#print axioms TensorTDA.R3.Interpolation.Grid.Interleaving.link
#print axioms TensorTDA.R3.Interpolation.Grid.Link.interleaving
#print axioms TensorTDA.R3.Interpolation.Grid.link_iff
#print axioms TensorTDA.R3.Interpolation.Grid.Link.rev
#print axioms TensorTDA.R3.Interpolation.Grid.Cross.grow
#print axioms TensorTDA.R3.Interpolation.Grid.Link.grow
#print axioms TensorTDA.R3.Interpolation.Grid.Cross.sum
#print axioms TensorTDA.R3.Interpolation.Grid.Link.sum
#print axioms TensorTDA.R3.Interpolation.Grid.Cross.join
#print axioms TensorTDA.R3.Interpolation.Grid.Link.join_ret
#print axioms TensorTDA.R3.Interpolation.Grid.Link.join
#print axioms TensorTDA.R3.Interpolation.Grid.Iso.cross
#print axioms TensorTDA.R3.Interpolation.Grid.Iso.link
#print axioms TensorTDA.R3.Interpolation.Grid.Link.congr
#print axioms TensorTDA.R3.Interpolation.Grid.Cross.zero
#print axioms TensorTDA.R3.Interpolation.Grid.link_empty
#print axioms TensorTDA.R3.Interpolation.step
#print axioms TensorTDA.R3.Interpolation.step_cls
#print axioms TensorTDA.R3.Interpolation.step_same
#print axioms TensorTDA.R3.Interpolation.step_reverse
#print axioms TensorTDA.R3.Interpolation.step_increase
#print axioms TensorTDA.R3.Interpolation.step_compose
#print axioms TensorTDA.R3.Interpolation.step_direct
#print axioms TensorTDA.R3.Interpolation.step_bounded
#print axioms TensorTDA.R3.Interpolation.reach_same
#print axioms TensorTDA.R3.Interpolation.reach_of_le
#print axioms TensorTDA.R3.Interpolation.Grid.Link.layer
#print axioms TensorTDA.R3.Interpolation.Grid.Link.arrow
#print axioms TensorTDA.R3.Interpolation.Grid.Link.twin
#print axioms TensorTDA.R3.Interpolation.Squares.square
#print axioms TensorTDA.R3.Interpolation.Squares.transport_bijective
#print axioms TensorTDA.R3.Interpolation.Squares.output_eq
#print axioms TensorTDA.R3.Interpolation.Squares.arr_bijective
#print axioms TensorTDA.R3.Interpolation.cuts
#print axioms TensorTDA.R3.Interpolation.Flat.input
#print axioms TensorTDA.R3.Interpolation.Flat.output
#print axioms TensorTDA.R3.Interpolation.outside
#print axioms TensorTDA.R3.Interpolation.stationary
#print axioms TensorTDA.R3.Interpolation.mobile
#print axioms TensorTDA.R3.Interpolation.Grid.Link.image_grid
#print axioms TensorTDA.R3.Interpolation.Grid.Link.image_bound
#print axioms TensorTDA.R3.Interpolation.Grid.Link.image
#print axioms TensorTDA.R3.Interpolation.Grid.Link.image_dim
#print axioms TensorTDA.R3.Interpolation.Grid.Link.image_rank_pair
#print axioms TensorTDA.R3.Interpolation.Grid.Link.image_mass_pair
#print axioms TensorTDA.R3.Interpolation.Grid.Link.move
#print axioms TensorTDA.R3.Interpolation.Grid.Link.move_comp
#print axioms TensorTDA.R3.Interpolation.Grid.Link.compare
#print axioms TensorTDA.R3.Interpolation.Grid.Link.short
#print axioms TensorTDA.R3.Interpolation.start
#print axioms TensorTDA.R3.Interpolation.finish
#print axioms TensorTDA.R3.Interpolation.start_out
#print axioms TensorTDA.R3.Interpolation.start_in
#print axioms TensorTDA.R3.Interpolation.finish_out
#print axioms TensorTDA.R3.Interpolation.finish_in
#print axioms TensorTDA.R3.Interpolation.end_delay
#print axioms TensorTDA.R3.Interpolation.rev_delay
#print axioms TensorTDA.R3.Interpolation.Squares.project₁
#print axioms TensorTDA.R3.Interpolation.Squares.project₂
#print axioms TensorTDA.R3.Interpolation.Squares.recover_lr
#print axioms TensorTDA.R3.Interpolation.Squares.recover_rl
#print axioms TensorTDA.R3.Interpolation.Grid.Link.left
#print axioms TensorTDA.R3.Interpolation.Grid.Link.right
#print axioms TensorTDA.R3.Interpolation.Grid.Link.full
#print axioms TensorTDA.R3.Interpolation.Grid.Link.recover_f
#print axioms TensorTDA.R3.Interpolation.Grid.Link.recover_g
#print axioms TensorTDA.R3.Interpolation.Grid.Interleaving.recover_f
#print axioms TensorTDA.R3.Interpolation.Grid.Interleaving.recover_g
#print axioms TensorTDA.R3.Interpolation.interpolation
#print axioms TensorTDA.R3.Interpolation.Grid.Link.curve
#print axioms TensorTDA.R3.Interpolation.Grid.Link.curve_at
#print axioms TensorTDA.R3.Interpolation.Grid.Link.curve_left
#print axioms TensorTDA.R3.Interpolation.Grid.Link.curve_right
#print axioms TensorTDA.R3.Interpolation.Grid.Link.curve_step
#print axioms TensorTDA.R3.Interpolation.Grid.Link.curve_pair
#print axioms TensorTDA.R3.Interpolation.subdivision
#print axioms TensorTDA.R3.Interpolation.geometry
#print axioms TensorTDA.R3.Interpolation.feasible
#print axioms TensorTDA.R3.Interpolation.cost
#print axioms TensorTDA.R3.Interpolation.cost_eq
#print axioms TensorTDA.R3.Interpolation.refine_witness
#print axioms TensorTDA.R3.Interpolation.refinement
#print axioms TensorTDA.R3.Interpolation.cost_limit
#print axioms TensorTDA.R3.Interpolation.Grid.readCell
#print axioms TensorTDA.R3.Interpolation.Grid.rep
#print axioms TensorTDA.R3.Interpolation.Grid.rep_finite
#print axioms TensorTDA.R3.Interpolation.Grid.rep_constant
#print axioms TensorTDA.R3.Interpolation.Grid.rep_at
#print axioms TensorTDA.R3.Interpolation.Grid.rep_mono
#print axioms TensorTDA.R3.Interpolation.Grid.finite_model
