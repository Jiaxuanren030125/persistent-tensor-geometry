import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Rank-equality windows for multiparameter persistence

A comparison uses a single natural isomorphism on the entire subposet of
equal-rank pairs of windows. Both orientations occur in that same subposet.
The windows have arbitrary ordered endpoints in ℝ^d. The displacement is along
the constant vector and all distances are extended nonnegative reals.
-/

noncomputable section
namespace PTG.TightWindows

open scoped ENNReal NNReal

universe u
variable {d : ℕ} {K : Type u} [Field K] {a b t : ℝ≥0}

abbrev Grade (d : ℕ) := Fin d → ℝ

def up (p : Grade d) (t : ℝ≥0) : Grade d := fun i => p i + t

def down (p : Grade d) (t : ℝ≥0) : Grade d := fun i => p i - t

variable {p q r : Grade d}

lemma up_mono (t : ℝ≥0) (h : p ≤ q) : up p t ≤ up q t :=
  fun i => add_le_add_left (h i) _

lemma down_mono (t : ℝ≥0) (h : p ≤ q) : down p t ≤ down q t :=
  fun i => sub_le_sub_right (h i) _

lemma le_up (p : Grade d) (t : ℝ≥0) : p ≤ up p t :=
  fun _ => le_add_of_nonneg_right t.coe_nonneg

lemma down_le (p : Grade d) (t : ℝ≥0) : down p t ≤ p :=
  fun _ => sub_le_self _ t.coe_nonneg

@[simp] lemma up_zero (p : Grade d) : up p 0 = p := by ext; simp [up]
@[simp] lemma down_zero (p : Grade d) : down p 0 = p := by ext; simp [down]
@[simp] lemma up_down (p : Grade d) (t : ℝ≥0) : up (down p t) t = p := by
  ext; simp [up, down]

lemma up_add (p : Grade d) (a b : ℝ≥0) : up (up p a) b = up p (a + b) := by
  ext; simp [up, add_assoc]

lemma down_add (p : Grade d) (a b : ℝ≥0) : down (down p a) b = down p (a + b) := by
  ext; simp [down, sub_sub]

/-- The order on windows increases both endpoints, including on the diagonal. -/
@[ext] structure Window (d : ℕ) where
  lo : Grade d
  hi : Grade d
  valid : lo ≤ hi

namespace Window

instance : PartialOrder (Window d) :=
  PartialOrder.lift (fun U => (U.lo, U.hi)) (by
    intro U V h
    exact Window.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

variable {U V U' V' L L' : Window d}

lemma le_iff : U ≤ V ↔ U.lo ≤ V.lo ∧ U.hi ≤ V.hi := Iff.rfl

def grow (U : Window d) (t : ℝ≥0) : Window d where
  lo := down U.lo t
  hi := up U.hi t
  valid := (down_le _ _).trans (U.valid.trans (le_up _ _))

@[simp] lemma grow_zero (U : Window d) : U.grow 0 = U := by
  apply Window.ext <;> simp [grow]

lemma grow_add (U : Window d) (a b : ℝ≥0) : (U.grow a).grow b = U.grow (a + b) :=
  Window.ext (down_add _ _ _) (up_add _ _ _)

lemma grow_mono (t : ℝ≥0) (h : U ≤ V) : U.grow t ≤ V.grow t :=
  ⟨down_mono t h.1, up_mono t h.2⟩

def Aligned (t : ℝ≥0) (U V : Window d) : Prop := V = U.grow t ∨ U = V.grow t

def Between (a b : ℝ≥0) (U V L : Window d) : Prop :=
  (L = U.grow a ∧ V = L.grow b) ∨ (L = V.grow b ∧ U = L.grow a)

lemma Aligned.between (h : Aligned (a + b) U V) : ∃ L, Between a b U V L := by
  rcases h with h | h
  · exact ⟨U.grow a, Or.inl ⟨rfl, h.trans (U.grow_add a b).symm⟩⟩
  · refine ⟨V.grow b, Or.inr ⟨rfl, ?_⟩⟩
    rw [grow_add, add_comm b a, h]

/-- Interpolation is order preserving even when the two orientations differ.
In the mixed cases each of the two endpoint inequalities uses a different side. -/
lemma Between.mono (h : Between a b U V L) (k : Between a b U' V' L')
    (hU : U ≤ U') (hV : V ≤ V') : L ≤ L' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact grow_mono a hU
  · exact ⟨(down_le _ _).trans (hU.1.trans (down_le _ _)),
      (le_up _ _).trans (hV.2.trans (le_up _ _))⟩
  · exact ⟨(down_le _ _).trans (hV.1.trans (down_le _ _)),
      (le_up _ _).trans (hU.2.trans (le_up _ _))⟩
  · exact grow_mono b hV

end Window

/-- A pointwise finite-dimensional persistence module. There is no uniform
dimension bound in this definition. -/
structure Diagram (K : Type u) [Field K] (d : ℕ) where
  obj : Grade d → Type u
  [add : ∀ p, AddCommGroup (obj p)]
  [modK : ∀ p, Module K (obj p)]
  [fd : ∀ p, FiniteDimensional K (obj p)]
  map : ∀ {p q}, p ≤ q → obj p →ₗ[K] obj q
  ident : ∀ p (x : obj p), map le_rfl x = x
  comp : ∀ {p q r} (h : p ≤ q) (k : q ≤ r) (x : obj p), map k (map h x) = map (h.trans k) x

attribute [instance] Diagram.add Diagram.modK Diagram.fd

variable {X Y Z : Diagram K d} {U V L : Window d}

namespace Diagram

variable (X : Diagram K d)

abbrev image (U : Window d) : Submodule K (X.obj U.hi) := LinearMap.range (X.map U.valid)

def rank (U : Window d) := Module.finrank K (X.image U)

lemma rank_le (U : Window d) : X.rank U ≤ Module.finrank K (X.obj U.lo) :=
  (X.map U.valid).finrank_range_le

/-- The actual upper-endpoint structure map restricted to image spaces. -/
def transport (h : U ≤ V) : X.image U →ₗ[K] X.image V :=
  ((X.map h.2).domRestrict (X.image U)).codRestrict (X.image V) (by
    rintro ⟨_, x, rfl⟩
    refine ⟨X.map h.1 x, ?_⟩
    change X.map V.valid (X.map h.1 x) = X.map h.2 (X.map U.valid x)
    rw [X.comp, X.comp])

@[simp] lemma transport_val (h : U ≤ V) (x : X.image U) :
    (X.transport h x).val = X.map h.2 x.val := rfl

@[simp] lemma transport_id (x : X.image U) : X.transport le_rfl x = x :=
  Subtype.ext (X.ident U.hi x.val)

lemma transport_comp (h : U ≤ V) (k : V ≤ L) (x : X.image U) :
    X.transport k (X.transport h x) = X.transport (h.trans k) x :=
  Subtype.ext (X.comp h.2 k.2 x.val)

end Diagram

/-- An object in the entire equal-rank subposet. A disjunction records
alignment, so coincident orientations at zero give just one object. -/
@[ext] structure Tight (X Y : Diagram K d) (t : ℝ≥0) where
  left : Window d
  right : Window d
  aligned : Window.Aligned t left right
  equal : X.rank left = Y.rank right

namespace Tight

instance : PartialOrder (Tight X Y t) :=
  PartialOrder.lift (fun P => (P.left, P.right)) (by
    intro P Q h
    exact Tight.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

lemma le_iff {P Q : Tight X Y t} : P ≤ Q ↔ P.left ≤ Q.left ∧ P.right ≤ Q.right := Iff.rfl

def flip (P : Tight X Y t) : Tight Y X t :=
  ⟨P.right, P.left, Or.symm P.aligned, P.equal.symm⟩

lemma flip_mono {P Q : Tight X Y t} (h : P ≤ Q) : P.flip ≤ Q.flip := ⟨h.2, h.1⟩

end Tight

/-- A single natural isomorphism, with mixed-orientation squares included. -/
structure ImageIso (X Y : Diagram K d) (t : ℝ≥0) where
  app : ∀ P : Tight X Y t, X.image P.left ≃ₗ[K] Y.image P.right
  natural : ∀ {P Q : Tight X Y t} (h : P ≤ Q) (x : X.image P.left),
    app Q (X.transport h.1 x) = Y.transport h.2 (app P x)

lemma ImageIso.inverse_natural (e : ImageIso X Y t) {P Q : Tight X Y t} (h : P ≤ Q)
    (y : Y.image P.right) :
    (e.app Q).symm (Y.transport h.2 y) = X.transport h.1 ((e.app P).symm y) := by
  apply (e.app Q).injective
  rw [LinearEquiv.apply_symm_apply, e.natural h, LinearEquiv.apply_symm_apply]

def ImageIso.symm (e : ImageIso X Y t) : ImageIso Y X t where
  app P := (e.app P.flip).symm
  natural h y := e.inverse_natural (Tight.flip_mono h) y

/-- Both rank inequalities, without the natural isomorphism test. -/
structure Ranks (X Y : Diagram K d) (t : ℝ≥0) : Prop where
  right : ∀ U, Y.rank (U.grow t) ≤ X.rank U
  left : ∀ U, X.rank (U.grow t) ≤ Y.rank U

/-- The rank-equality window test at scale t. -/
structure W (X Y : Diagram K d) (t : ℝ≥0) : Prop extends Ranks X Y t where
  iso : Nonempty (ImageIso X Y t)

theorem W.symm (h : W X Y t) : W Y X t := by
  obtain ⟨e⟩ := h.iso
  exact ⟨⟨h.left, h.right⟩, ⟨e.symm⟩⟩


theorem Ranks.trans (h : Ranks X Y a) (k : Ranks Y Z b) : Ranks X Z (a + b) where
  right U := by
    rw [← U.grow_add a b]
    exact (k.right _).trans (h.right U)
  left U := by
    rw [add_comm a b, ← U.grow_add b a]
    exact (h.left _).trans (k.left U)

/-- The two rank sandwiches force equality at the interpolated window. -/
theorem Ranks.interpolate (h : Ranks X Y a) (k : Ranks Y Z b) (P : Tight X Z (a + b))
    (m : Window.Between a b P.left P.right L) :
    (Window.Aligned a P.left L ∧ X.rank P.left = Y.rank L) ∧
    (Window.Aligned b L P.right ∧ Y.rank L = Z.rank P.right) := by
  have he := P.equal
  rcases m with ⟨u,v⟩ | ⟨u,v⟩
  · have xy : Y.rank L ≤ X.rank P.left := by rw [u]; exact h.right _
    have yz : Z.rank P.right ≤ Y.rank L := by rw [v]; exact k.right _
    exact ⟨⟨Or.inl u, le_antisymm (he.le.trans yz) xy⟩,
      ⟨Or.inl v, le_antisymm (xy.trans he.le) yz⟩⟩
  · have xy : X.rank P.left ≤ Y.rank L := by rw [v]; exact h.left _
    have yz : Y.rank L ≤ Z.rank P.right := by rw [u]; exact k.left _
    exact ⟨⟨Or.inr v, le_antisymm xy (yz.trans he.ge)⟩,
      ⟨Or.inr u, le_antisymm yz (he.ge.trans xy)⟩⟩

/-- Pull both witnesses back along the order-preserving interpolation and
compose them. No independent compatibility hypothesis on the choices is used. -/
theorem W.trans (h : W X Y a) (k : W Y Z b) : W X Z (a + b) := by
  obtain ⟨e⟩ := h.iso
  obtain ⟨f⟩ := k.iso
  have ex : ∀ P : Tight X Z (a + b), ∃ L, Window.Between a b P.left P.right L :=
    fun P => P.aligned.between
  choose mid hm using ex
  have sandwich := fun P => h.toRanks.interpolate k.toRanks P (hm P)
  let i : Tight X Z (a + b) → Tight X Y a := fun P =>
    ⟨P.left, mid P, (sandwich P).1.1, (sandwich P).1.2⟩
  let j : Tight X Z (a + b) → Tight Y Z b := fun P =>
    ⟨mid P, P.right, (sandwich P).2.1, (sandwich P).2.2⟩
  refine ⟨h.toRanks.trans k.toRanks, ⟨⟨fun P => (e.app (i P)).trans (f.app (j P)), ?_⟩⟩⟩
  intro P Q hpq x
  have step := (hm P).mono (hm Q) hpq.1 hpq.2
  have hi : i P ≤ i Q := ⟨hpq.1, step⟩
  have hj : j P ≤ j Q := ⟨step, hpq.2⟩
  exact (congrArg (f.app (j Q)) (e.natural hi x)).trans (f.natural hj (e.app (i P) x))


section Interleaving

/-- An ordinary shifted natural transformation. -/
structure Shift (X Y : Diagram K d) (t : ℝ≥0) where
  app : ∀ p, X.obj p →ₗ[K] Y.obj (up p t)
  natural : ∀ {p q} (h : p ≤ q) (x : X.obj p),
    app q (X.map h x) = Y.map (up_mono t h) (app p x)

def RoundTrip (f : Shift X Y t) (g : Shift Y X t) : Prop :=
  ∀ p (x : X.obj p), g.app (up p t) (f.app p x) =
    X.map ((le_up p t).trans (le_up _ t)) x

def Interleaved (X Y : Diagram K d) (t : ℝ≥0) : Prop :=
  ∃ (f : Shift X Y t) (g : Shift Y X t), RoundTrip f g ∧ RoundTrip g f

theorem Interleaved.symm (h : Interleaved X Y t) : Interleaved Y X t := by
  obtain ⟨f,g,h,k⟩ := h
  exact ⟨g,f,k,h⟩

/-- Crossing followed by any allowable amount of forward transport. -/
def Shift.cross (f : Shift X Y t) (h : up p t ≤ q) : X.obj p →ₗ[K] Y.obj q :=
  (Y.map h).comp (f.app p)

lemma Shift.square (f : Shift X Y t) {p' q' : Grade d} (u : p ≤ p') (v : q ≤ q')
    (h : up p t ≤ q) (k : up p' t ≤ q') (x : X.obj p) :
    f.cross k (X.map u x) = Y.map v (f.cross h x) := by
  change Y.map k (f.app p' (X.map u x)) = Y.map v (Y.map h (f.app p x))
  rw [f.natural, Y.comp, Y.comp]

lemma RoundTrip.cross {f : Shift X Y t} {g : Shift Y X t} (ret : RoundTrip f g)
    (h : up p t ≤ q) (k : up q t ≤ r) (l : p ≤ r) (x : X.obj p) :
    g.cross k (f.cross h x) = X.map l x := by
  change X.map k (g.app q (Y.map h (f.app p x))) = _
  rw [g.natural h, ret, X.comp, X.comp]

lemma RoundTrip.cross_map_cross {f : Shift X Y t} {g : Shift Y X t} (ret : RoundTrip f g)
    {q' : Grade d} (h : up p t ≤ q) (k : up q' t ≤ r) (b : q ≤ q') (l : p ≤ r)
    (x : X.obj p) : g.cross k (Y.map b (f.cross h x)) = X.map l x := by
  have H := f.square (le_refl p) b h (h.trans b) x
  rw [X.ident] at H
  rw [← H, ret.cross _ _ l]

theorem Interleaved.self (X : Diagram K d) (t : ℝ≥0) : Interleaved X X t := by
  let f : Shift X X t := {
    app := fun p => X.map (le_up p t)
    natural := by intro p q h x; rw [X.comp, X.comp] }
  have h : RoundTrip f f := by intro p x; exact X.comp _ _ x
  exact ⟨f, f, h, h⟩

end Interleaving


section Restriction

/-- Containment plus equal finite dimensions promotes an ambient map to an
isomorphism on the two subspaces, with its prescribed action on vectors. -/
private theorem restrict_of_equal {E F : Type u} [AddCommGroup E] [AddCommGroup F]
    [Module K E] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    {A : Submodule K E} {B : Submodule K F} {m : E →ₗ[K] F}
    (h : B ≤ A.map m) (eq : Module.finrank K A = Module.finrank K B) :
    ∃ e : A ≃ₗ[K] B, ∀ x : A, (e x).val = m x.val := by
  have he : B = A.map m := Submodule.eq_of_le_of_finrank_le h
    ((Submodule.finrank_map_le m A).trans eq.le)
  let l := (m.domRestrict A).codRestrict B (fun x => he.ge ⟨x.val, x.property, rfl⟩)
  have hs : Function.Surjective l := by
    intro y
    obtain ⟨x,hx,hxy⟩ := Submodule.mem_map.mp (h y.property)
    exact ⟨⟨x,hx⟩, Subtype.ext hxy⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hs
  exact ⟨LinearEquiv.ofBijective l ⟨hi, hs⟩, fun _ => rfl⟩

variable {f : Shift X Y t} {g : Shift Y X t}

/-- Factor the outer arrow through the inner image using a return equation. -/
theorem RoundTrip.factor (ret : RoundTrip g f) (U : Window d) :
    Y.image (U.grow t) ≤ (X.image U).map
      (f.cross (p := U.hi) (q := (U.grow t).hi) le_rfl) := by
  have h : up (U.grow t).lo t ≤ U.lo := (up_down _ _).le
  rintro _ ⟨x,rfl⟩
  refine ⟨X.map U.valid (g.cross h x), ⟨_,rfl⟩, ?_⟩
  exact ret.cross_map_cross h le_rfl U.valid (U.grow t).valid x

theorem RoundTrip.rank (ret : RoundTrip g f) (U : Window d) :
    Y.rank (U.grow t) ≤ X.rank U :=
  (Submodule.finrank_mono (ret.factor U)).trans (Submodule.finrank_map_le _ _)

private def Supported (f : Shift X Y t) (g : Shift Y X t) (P : Tight X Y t)
    (e : X.image P.left ≃ₗ[K] Y.image P.right) : Prop :=
  (∃ a : up P.left.hi t ≤ P.right.hi, ∀ x : X.image P.left, (e x).val = f.cross a x.val) ∨
  (∃ b : up P.right.hi t ≤ P.left.hi, ∀ y : Y.image P.right, (e.symm y).val = g.cross b y.val)

private lemma exists_supported (fg : RoundTrip f g) (gf : RoundTrip g f) (P : Tight X Y t) :
    ∃ e, Supported f g P e := by
  rcases P with ⟨U,V,h,he⟩
  rcases h with rfl | rfl
  · obtain ⟨e,he⟩ := restrict_of_equal (gf.factor U) he
    exact ⟨e, Or.inl ⟨le_rfl, he⟩⟩
  · obtain ⟨e,he⟩ := restrict_of_equal (fg.factor V) he.symm
    exact ⟨e.symm, Or.inr ⟨le_rfl, he⟩⟩

/-- The two same-orientation squares use ordinary naturality. The two mixed
squares use the respective return equations. -/
private lemma supported_natural (fg : RoundTrip f g) (gf : RoundTrip g f)
    {P Q : Tight X Y t} {e : X.image P.left ≃ₗ[K] Y.image P.right}
    {e' : X.image Q.left ≃ₗ[K] Y.image Q.right}
    (he : Supported f g P e) (he' : Supported f g Q e') (h : P ≤ Q) (x : X.image P.left) :
    e' (X.transport h.1 x) = Y.transport h.2 (e x) := by
  rcases he with ⟨a,ha⟩ | ⟨a,ha⟩ <;> rcases he' with ⟨b,hb⟩ | ⟨b,hb⟩
  · apply Subtype.ext
    rw [hb, Y.transport_val, ha, X.transport_val]
    exact f.square h.1.2 h.2.2 a b x.val
  · apply e'.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [hb, Y.transport_val, ha, X.transport_val]
    exact (fg.cross_map_cross a b h.2.2 h.1.2 x.val).symm
  · obtain ⟨y,rfl⟩ := e.symm.surjective x
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [hb, X.transport_val, ha, Y.transport_val]
    exact gf.cross_map_cross a b h.1.2 h.2.2 y.val
  · obtain ⟨y,rfl⟩ := e.symm.surjective x
    apply e'.symm.injective
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [hb, X.transport_val, ha, Y.transport_val]
    exact (g.square h.2.2 h.1.2 a b y.val).symm

/-- Every ordinary interleaving passes the full comparison at the same scale. -/
theorem Interleaved.windows (h : Interleaved X Y t) : W X Y t := by
  obtain ⟨f,g,fg,gf⟩ := h
  choose e he using exists_supported fg gf
  exact ⟨⟨gf.rank, fg.rank⟩, ⟨⟨e, fun {_ _} h x => supported_natural fg gf (he _) (he _) h x⟩⟩⟩

end Restriction

theorem W.self (X : Diagram K d) (t : ℝ≥0) : W X X t := (Interleaved.self X t).windows

theorem W.mono (h : W X Y a) (hab : a ≤ b) : W X Y b := by
  obtain ⟨c,rfl⟩ := exists_add_of_le hab
  exact h.trans (W.self Y c)


/-- Infimum over the ordinary shifted interleavings. -/
def dI (X Y : Diagram K d) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : Interleaved X Y t, (t : ℝ≥0∞)

/-- Infimum over the two rank comparisons alone. -/
def dR (X Y : Diagram K d) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : Ranks X Y t, (t : ℝ≥0∞)

/-- The window distance. Empty infima equal infinity. -/
def dW (X Y : Diagram K d) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : W X Y t, (t : ℝ≥0∞)

theorem Interleaved.bound (h : Interleaved X Y t) : dI X Y ≤ t :=
  iInf_le_of_le t (iInf_le_of_le h le_rfl)

theorem Ranks.bound (h : Ranks X Y t) : dR X Y ≤ t :=
  iInf_le_of_le t (iInf_le_of_le h le_rfl)

theorem W.bound (h : W X Y t) : dW X Y ≤ t :=
  iInf_le_of_le t (iInf_le_of_le h le_rfl)

theorem dR_le_dW (X Y : Diagram K d) : dR X Y ≤ dW X Y :=
  le_iInf fun _ => le_iInf fun h => h.toRanks.bound

theorem dW_le_dI (X Y : Diagram K d) : dW X Y ≤ dI X Y :=
  le_iInf fun _ => le_iInf fun h => h.windows.bound

@[simp] theorem dW_self (X : Diagram K d) : dW X X = 0 :=
  le_antisymm (by simpa using (W.self X 0).bound) bot_le

theorem dW_comm (X Y : Diagram K d) : dW X Y = dW Y X := by
  apply le_antisymm <;> exact le_iInf fun _ => le_iInf fun h => h.symm.bound

theorem dW_triangle (X Y Z : Diagram K d) : dW X Z ≤ dW X Y + dW Y Z := by
  unfold dW
  rw [ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun h => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun b => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun k => ?_
  rw [← ENNReal.coe_add]
  exact (h.trans k).bound

/-- The unrestricted comparison is an extended pseudometric, even when
there is no uniform rank bound or no finite feasible delay. -/
instance : PseudoEMetricSpace (Diagram K d) where
  edist := dW
  edist_self := dW_self
  edist_comm := dW_comm
  edist_triangle := dW_triangle


section Reconstruction

/-- An image-diagram isomorphism along any chosen family of pairs. Only
simultaneously comparable windows need to give a commuting square. -/
structure Track (X Y : Diagram K d) where
  src : Grade d → Window d
  tgt : Grade d → Window d
  iso : ∀ p, X.image (src p) ≃ₗ[K] Y.image (tgt p)
  natural : ∀ {p q} (l : src p ≤ src q) (r : tgt p ≤ tgt q) (x : X.image (src p)),
    iso q (X.transport l x) = Y.transport r (iso p x)

def ImageIso.restrict (e : ImageIso X Y t) (w : Grade d → Tight X Y t) : Track X Y where
  src p := (w p).left
  tgt p := (w p).right
  iso p := e.app (w p)
  natural {p q} l r x := e.natural (P := w p) (Q := w q) ⟨l,r⟩ x

/-- Map a vector from any earlier grade into the image. -/
def Diagram.enter (X : Diagram K d) (h : p ≤ U.lo) : X.obj p →ₗ[K] X.image U :=
  (X.map (h.trans U.valid)).codRestrict (X.image U) (fun x => ⟨X.map h x, X.comp _ _ x⟩)

@[simp] lemma Diagram.enter_val (X : Diagram K d) (h : p ≤ U.lo) (x : X.obj p) :
    (X.enter h x).val = X.map (h.trans U.valid) x := rfl

namespace Track

variable (P : Track X Y)

def flip : Track Y X where
  src := P.tgt
  tgt := P.src
  iso p := (P.iso p).symm
  natural := by
    intro p q l r y
    apply (P.iso q).injective
    rw [LinearEquiv.apply_symm_apply, P.natural r l, LinearEquiv.apply_symm_apply]

/-- A crossing with an admissible intermediate grade z. -/
def via (z : Grade d) (h : p ≤ (P.src z).lo) (k : (P.tgt z).hi ≤ q) :
    X.obj p →ₗ[K] Y.obj q :=
  ((Y.map k).domRestrict (Y.image (P.tgt z))).comp
    ((P.iso z).toLinearMap.comp (X.enter h))

lemma via_apply (z : Grade d) (h : p ≤ (P.src z).lo) (k : (P.tgt z).hi ≤ q) (x : X.obj p) :
    P.via z h k x = Y.map k (P.iso z (X.enter h x)).val := rfl

variable {z w : Grade d}

lemma via_pre (h : p ≤ (P.src z).lo) (k : (P.tgt z).hi ≤ q) {p' : Grade d}
    (a : p' ≤ p) (x : X.obj p') : P.via z h k (X.map a x) = P.via z (a.trans h) k x := by
  have e : X.enter h (X.map a x) = X.enter (a.trans h) x := by
    apply Subtype.ext
    rw [X.enter_val, X.enter_val, X.comp]
  rw [via_apply, via_apply, e]

lemma via_post (h : p ≤ (P.src z).lo) (k : (P.tgt z).hi ≤ q) {q' : Grade d}
    (b : q ≤ q') (x : X.obj p) : Y.map b (P.via z h k x) = P.via z h (k.trans b) x := by
  rw [via_apply, via_apply, Y.comp]

/-- Independence along comparable admissible choices. -/
lemma via_move (l : P.src z ≤ P.src w) (r : P.tgt z ≤ P.tgt w)
    (h : p ≤ (P.src z).lo) (k : (P.tgt w).hi ≤ q) (x : X.obj p) :
    P.via z h (r.2.trans k) x = P.via w (h.trans l.1) k x := by
  have e : X.enter (h.trans l.1) x = X.transport l (X.enter h x) := by
    apply Subtype.ext
    rw [X.enter_val, X.transport_val, X.enter_val, X.comp]
  rw [via_apply, via_apply, e, P.natural l r, Y.transport_val, Y.comp]

/-- The middle leg of a round trip is exactly an image-diagram arrow. -/
lemma via_return (l : P.src z ≤ P.src w) (m : P.tgt z ≤ P.tgt w)
    (h : p ≤ (P.src z).lo) (k : (P.tgt z).hi ≤ q)
    (h' : q ≤ (P.tgt w).lo) (k' : (P.src w).hi ≤ r) (pr : p ≤ r) (x : X.obj p) :
    P.flip.via w h' k' (P.via z h k x) = X.map pr x := by
  have e (y : Y.image (P.tgt z)) :
      Y.enter h' (Y.map k y.val) = Y.transport m y := by
    apply Subtype.ext
    rw [Y.enter_val, Y.transport_val, Y.comp]
  change X.map k' ((P.iso w).symm (Y.enter h' (Y.map k (P.iso z (X.enter h x)).val))).val = _
  rw [e, ← P.natural l m, LinearEquiv.symm_apply_apply, X.transport_val, X.enter_val,
    X.comp, X.comp]


/-- Uniform endpoint bounds and a sufficient separation between choices. -/
structure Fits (P : Track X Y) (S T B : ℝ≥0) : Prop where
  src_lo : ∀ p, down p S ≤ (P.src p).lo
  src_hi : ∀ p, (P.src p).hi ≤ up p S
  tgt_lo : ∀ p, down p T ≤ (P.tgt p).lo
  tgt_hi : ∀ p, (P.tgt p).hi ≤ up p T
  sep : ∀ {p q}, up p B ≤ q → P.src p ≤ P.src q ∧ P.tgt p ≤ P.tgt q

namespace Fits

variable {P : Track X Y} {S T B E : ℝ≥0} (F : P.Fits S T B)

include F

lemma flip : P.flip.Fits T S B where
  src_lo := F.tgt_lo
  src_hi := F.tgt_hi
  tgt_lo := F.src_lo
  tgt_hi := F.src_hi
  sep h := ⟨(F.sep h).2, (F.sep h).1⟩

lemma start (p : Grade d) : p ≤ (P.src (up p S)).lo := by
  refine le_trans ?_ (F.src_lo _)
  intro i
  simp [down, up]

lemma finish (he : S + T + B ≤ E) (p : Grade d) :
    (P.tgt (up p S)).hi ≤ up p E := by
  refine (F.tgt_hi _).trans ?_
  rw [up_add]
  exact fun i => add_le_add_right (show ((S + T : ℝ≥0) : ℝ) ≤ E from
    (show S + T ≤ E from (le_add_of_nonneg_right zero_le).trans he)) _

lemma finish_later (he : S + T + B ≤ E) (p : Grade d) :
    (P.tgt (up (up p S) B)).hi ≤ up p E := by
  refine (F.tgt_hi _).trans ?_
  rw [up_add, up_add, ← add_assoc, add_right_comm S B T]
  exact fun i => add_le_add_right (show ((S + T + B : ℝ≥0) : ℝ) ≤ E from he) _

/-- For naturality, compare both choices to the common later choice
at q+S+B. Its output is still no later than q+E. -/
def shift (he : S + T + B ≤ E) : Shift X Y E where
  app p := P.via (up p S) (F.start p) (F.finish he p)
  natural := by
    intro p q h x
    have h₁ := F.sep (up_mono B (up_mono S h))
    have h₂ := F.sep (le_refl (up (up q S) B))
    rw [P.via_pre, P.via_post]
    exact (P.via_move h₂.1 h₂.2 (h.trans (F.start q)) (F.finish_later he q) x).trans
      (P.via_move h₁.1 h₁.2 (F.start p) (F.finish_later he q) x).symm

lemma trip (he : S + T + B ≤ E) (he' : T + S + B ≤ E) :
    RoundTrip (F.shift he) (F.flip.shift he') := by
  intro p x
  have step : up (up p S) B ≤ up (up p E) T := by
    rw [up_add, up_add]
    have h : S + B ≤ E + T := by
      calc
        S + B ≤ S + B + T := le_add_of_nonneg_right zero_le
        _ = S + T + B := add_right_comm S B T
        _ ≤ E := he
        _ ≤ E + T := le_add_of_nonneg_right zero_le
    exact fun i => add_le_add_right (show ((S + B : ℝ≥0) : ℝ) ≤ (E + T : ℝ≥0) from h) _
  have hzw := F.sep step
  exact P.via_return hzw.1 hzw.2 (F.start p) (F.finish he p) (F.flip.start _)
    (F.flip.finish he' _) _ x

theorem interleave : Interleaved X Y (S + T + B) := by
  have h : T + S + B ≤ S + T + B := by rw [add_comm T S]
  exact ⟨F.shift le_rfl, F.flip.shift h, F.trip le_rfl h, F.flip.trip h le_rfl⟩

end Fits
end Track
end Reconstruction


section Selection

/-- Symmetric windows will suffice for recovering an interleaving.
The comparison itself is still on all ordered endpoints. -/
def centered (p : Grade d) (a : ℝ≥0) : Window d :=
  ⟨down p a, up p a, (down_le _ _).trans (le_up _ _)⟩

lemma centered_grow (p : Grade d) (a t : ℝ≥0) :
    (centered p a).grow t = centered p (a+t) :=
  Window.ext (down_add _ _ _) (up_add _ _ _)

/-- A single uniform rank bound at radius a, on one side only. -/
def RankBound (X : Diagram K d) (a : ℝ≥0) (s : ℕ) : Prop :=
  ∀ p, X.rank (centered p a) ≤ s

def DimBound (X : Diagram K d) (s : ℕ) : Prop :=
  ∀ p, Module.finrank K (X.obj p) ≤ s

theorem DimBound.rankBound {s : ℕ} (h : DimBound X s) (a : ℝ≥0) : RankBound X a s :=
  fun p => (X.rank_le (centered p a)).trans (h _)

/-- No strictly decreasing run of length s+1 starts at a natural number ≤ s. -/
private lemma plateau {s : ℕ} (b : ℕ → ℕ) (step : ∀ j, b (j+1) ≤ b j) (h : b 0 ≤ s) :
    ∃ j ≤ s, b j = b (j+1) := by
  by_contra! k
  have bound : ∀ j ≤ s+1, b j + j ≤ s := by
    intro j
    induction j with
    | zero => intro _; simpa using h
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := step j
      have := k j (by omega)
      omega
  have := bound (s+1) le_rfl
  omega

def leftCap (s : ℕ) := s + s % 2
def rightCap (s : ℕ) := s + 1 - s % 2
def factor (s : ℕ) := 3*s + 1 + s % 2

private def sample (p : Grade d) (a t : ℝ≥0) (j : ℕ) :=
  centered p (a + j*t)

private lemma sample_succ (p : Grade d) (a t : ℝ≥0) (j : ℕ) :
    sample p a t (j+1) = (sample p a t j).grow t := by
  simp [sample, centered_grow, add_mul, add_assoc]

private def alternating (X Y : Diagram K d) (p : Grade d) (a t : ℝ≥0) (j : ℕ) :=
  if j % 2 = 0 then X.rank (sample p a t j) else Y.rank (sample p a t j)

private lemma alternating_step (h : Ranks X Y t) (p : Grade d) (a : ℝ≥0) (j : ℕ) :
    alternating X Y p a t (j+1) ≤ alternating X Y p a t j := by
  by_cases hj : j % 2 = 0
  · have hj' : (j+1) % 2 ≠ 0 := by omega
    simp only [alternating, hj, hj', if_true, if_false, sample_succ]
    exact h.right _
  · have hj' : (j+1) % 2 = 0 := by omega
    simp only [alternating, hj, hj', if_true, if_false, sample_succ]
    exact h.left _

private lemma choose_tight {s : ℕ} (h : Ranks X Y t) (hs : RankBound X a s) (p : Grade d) :
    ∃ P : Tight X Y t, (∃ i ≤ leftCap s, P.left = sample p a t i) ∧
      (∃ j, 1 ≤ j ∧ j ≤ rightCap s ∧ P.right = sample p a t j) := by
  have hz : alternating X Y p a t 0 ≤ s := by simpa [alternating, sample] using hs p
  obtain ⟨j,hj,he⟩ := plateau _ (alternating_step h p a) hz
  by_cases hpar : j % 2 = 0
  · have hpar' : (j+1) % 2 ≠ 0 := by omega
    simp only [alternating, hpar, hpar', if_true, if_false] at he
    exact ⟨⟨_, _, Or.inl (sample_succ p a t j), he⟩,
      ⟨j, by unfold leftCap; omega, rfl⟩,
      ⟨j+1, by omega, by unfold rightCap; omega, rfl⟩⟩
  · have hpar' : (j+1) % 2 = 0 := by omega
    simp only [alternating, hpar, hpar', if_true, if_false] at he
    exact ⟨⟨_, _, Or.inr (sample_succ p a t j), he.symm⟩,
      ⟨j+1, by unfold leftCap; omega, rfl⟩,
      ⟨j, by omega, by unfold rightCap; omega, rfl⟩⟩


private lemma sampled_bounds {i m : ℕ} (hi : i ≤ m) (p : Grade d) (a t : ℝ≥0) :
    down p (a + m*t) ≤ (sample p a t i).lo ∧ (sample p a t i).hi ≤ up p (a + m*t) := by
  have h : a + i*t ≤ a + m*t :=
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) zero_le) _
  exact ⟨fun _ => sub_le_sub_left (show (↑(a + i*t) : ℝ) ≤ ↑(a + m*t) from h) _,
    fun _ => add_le_add_right (show (↑(a + i*t) : ℝ) ≤ ↑(a + m*t) from h) _⟩

private lemma sampled_sep {i j m : ℕ} (a : ℝ≥0) (hi : i ≤ j + m) (hj : j ≤ i + m)
    (h : up p (m*t) ≤ q) : sample p a t i ≤ sample q a t j := by
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ ↑(j + m)) t.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j : ℝ) ≤ ↑(i + m)) t.coe_nonneg
  constructor <;> intro k <;> have hk := h k <;>
    simp only [sample, centered, up, down, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      Nat.cast_add] at hk h₁ h₂ ⊢ <;> linarith

private lemma fits_of_selection {s : ℕ} (e : ImageIso X Y t) (w : Grade d → Tight X Y t)
    (left : ∀ p, ∃ i ≤ leftCap s, (w p).left = sample p a t i)
    (right : ∀ p, ∃ j, 1 ≤ j ∧ j ≤ rightCap s ∧ (w p).right = sample p a t j) :
    (e.restrict w).Fits (a + leftCap s*t) (a + rightCap s*t) (leftCap s*t) where
  src_lo p := by
    obtain ⟨i,hi,eq⟩ := left p
    change _ ≤ (w p).left.lo
    rw [eq]
    exact (sampled_bounds hi _ _ _).1
  src_hi p := by
    obtain ⟨i,hi,eq⟩ := left p
    change (w p).left.hi ≤ _
    rw [eq]
    exact (sampled_bounds hi _ _ _).2
  tgt_lo p := by
    obtain ⟨j,_,hj,eq⟩ := right p
    change _ ≤ (w p).right.lo
    rw [eq]
    exact (sampled_bounds hj _ _ _).1
  tgt_hi p := by
    obtain ⟨j,_,hj,eq⟩ := right p
    change (w p).right.hi ≤ _
    rw [eq]
    exact (sampled_bounds hj _ _ _).2
  sep := by
    intro p q hpq
    obtain ⟨i,hi,ei⟩ := left p
    obtain ⟨i',hi',ei'⟩ := left q
    obtain ⟨j,hj,hj',ej⟩ := right p
    obtain ⟨k,hk,hk',ek⟩ := right q
    change (w p).left ≤ (w q).left ∧ (w p).right ≤ (w q).right
    rw [ei,ei',ej,ek]
    have hc : rightCap s ≤ 1 + leftCap s := by unfold rightCap leftCap; omega
    exact ⟨sampled_sep a (by omega) (by omega) hpq, sampled_sep a (by omega) (by omega) hpq⟩

private lemma delay_eq (s : ℕ) (a t : ℝ≥0) :
    (a + leftCap s*t) + (a + rightCap s*t) + leftCap s*t = 2*a + factor s*t := by
  have h : factor s = leftCap s + rightCap s + leftCap s := by
    unfold factor leftCap rightCap
    omega
  rw [h, Nat.cast_add, Nat.cast_add, add_mul, add_mul, two_mul]
  ac_rfl

/-- A uniform rank bound at one radius in just the first diagram suffices.
The offset a can be zero. The proof includes zero scales and zero rank. -/
theorem W.adaptive {s : ℕ} (h : W X Y t) (hs : RankBound X a s) :
    Interleaved X Y (2*a + factor s*t) := by
  obtain ⟨e⟩ := h.iso
  choose w hw hw' using choose_tight h.toRanks hs
  rw [← delay_eq]
  exact (fits_of_selection e w hw hw').interleave

theorem W.interleave {s : ℕ} (h : W X Y t) (hs : DimBound X s) :
    Interleaved X Y (factor s*t) := by
  simpa using h.adaptive (hs.rankBound 0)

end Selection


/-- Passage to infima keeps the additive term and the exact linear factor.
The multiplier is positive and finite, so empty feasible sets cause no exception. -/
theorem dI_adaptive {s : ℕ} (hs : RankBound X a s) (Y : Diagram K d) :
    dI X Y ≤ 2*(a : ℝ≥0∞) + factor s*dW X Y := by
  have hpos : 0 < factor s := by unfold factor; omega
  have h₀ : (factor s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hTop : (factor s : ℝ≥0∞) ≠ ∞ := by simp
  rw [dW, ENNReal.mul_iInf_of_ne h₀ hTop, ENNReal.add_iInf]
  refine le_iInf fun t => ?_
  rw [ENNReal.mul_iInf_of_ne h₀ hTop, ENNReal.add_iInf]
  refine le_iInf fun h => ?_
  simpa using (h.adaptive hs).bound

theorem dI_le_factor_dW {s : ℕ} (hs : DimBound X s) (Y : Diagram K d) :
    dI X Y ≤ factor s*dW X Y := by
  simpa using dI_adaptive (hs.rankBound 0) Y

/-- The zero relations agree whenever the first diagram has uniformly
bounded ranks through each positive radius. -/
theorem dW_zero_iff_dI_zero
    (hx : ∀ a : ℝ≥0, 0 < a → ∃ s, RankBound X a s) (Y : Diagram K d) :
    dW X Y = 0 ↔ dI X Y = 0 := by
  constructor
  · intro hw
    by_contra hn
    obtain ⟨t,h₁,h₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hn)
    have ht : 0 < t := by exact_mod_cast h₁
    obtain ⟨s,hs⟩ := hx (t/2) (by positivity)
    have H := dI_adaptive hs Y
    rw [hw, mul_zero, add_zero] at H
    have e : 2 * ((↑(t/2 : ℝ≥0) : ℝ≥0∞)) = t := by
      exact_mod_cast (mul_div_cancel₀ t (show (2 : ℝ≥0) ≠ 0 by norm_num))
    rw [e] at H
    exact h₂.not_ge H
  · intro hi
    exact le_antisymm ((dW_le_dI X Y).trans_eq hi) bot_le


section Isomorphism

/-- Natural isomorphism on the original grade poset. -/
def Iso (X Y : Diagram K d) : Prop :=
  ∃ e : ∀ p, X.obj p ≃ₗ[K] Y.obj p, ∀ {p q} (h : p ≤ q) (x : X.obj p),
    e q (X.map h x) = Y.map h (e p x)

theorem Iso.refl (X : Diagram K d) : Iso X X :=
  ⟨fun _ => LinearEquiv.refl K _, fun _ _ => rfl⟩

theorem Iso.symm (h : Iso X Y) : Iso Y X := by
  obtain ⟨e,he⟩ := h
  refine ⟨fun p => (e p).symm, ?_⟩
  intro p q h y
  apply (e q).injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]

theorem Iso.trans (h : Iso X Y) (k : Iso Y Z) : Iso X Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨fun p => (e p).trans (f p), ?_⟩
  intro p q h x
  simp only [LinearEquiv.trans_apply, he, hf]

theorem Iso.interleaved (h : Iso X Y) (t : ℝ≥0) : Interleaved X Y t := by
  obtain ⟨e,he⟩ := h
  have hi {p q : Grade d} (h : p ≤ q) (y : Y.obj p) :
      (e q).symm (Y.map h y) = X.map h ((e p).symm y) := by
    apply (e q).injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
  let f : Shift X Y t := {
    app := fun p => (Y.map (le_up p t)).comp (e p).toLinearMap
    natural := by
      intro p q h x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, Y.comp] }
  let g : Shift Y X t := {
    app := fun p => (X.map (le_up p t)).comp (e p).symm.toLinearMap
    natural := by
      intro p q h y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hi, X.comp] }
  refine ⟨f,g,?_,?_⟩
  · intro p x
    change X.map _ ((e _).symm (Y.map _ (e p x))) = _
    rw [hi, LinearEquiv.symm_apply_apply, X.comp]
  · intro p y
    change Y.map _ (e _ (X.map _ ((e p).symm y))) = _
    rw [he, LinearEquiv.apply_symm_apply, Y.comp]

theorem Iso.zero (h : Iso X Y) : dW X Y = 0 :=
  le_antisymm (by simpa using (h.interleaved 0).windows.bound) bot_le

theorem W.of_lt (h : dW X Y < (t : ℝ≥0∞)) : W X Y t := by
  by_contra hn
  apply h.not_ge
  exact le_iInf fun s => le_iInf fun k => ENNReal.coe_le_coe.mpr
    (le_of_not_ge fun hst => hn (k.mono hst))

theorem W.of_zero (h : dW X Y = 0) (ht : 0 < t) : W X Y t :=
  W.of_lt (by rw [h]; exact_mod_cast ht)

theorem W.congr {X' Y' : Diagram K d} (h : W X Y t) (hx : Iso X' X) (hy : Iso Y Y') :
    W X' Y' t := by
  simpa using (((hx.interleaved 0).windows.trans h).trans (hy.interleaved 0).windows)

/-- The bound for changes of both inputs holds also at infinite distance. -/
theorem dW_stable (X Y X' Y' : Diagram K d) :
    dW X Y ≤ dI X X' + dW X' Y' + dI Y' Y := by
  calc
    dW X Y ≤ dW X Y' + dW Y' Y := dW_triangle _ _ _
    _ ≤ (dW X X' + dW X' Y') + dW Y' Y := add_le_add_left (dW_triangle _ _ _) _
    _ ≤ _ := add_le_add (add_le_add_left (dW_le_dI _ _) _) (dW_le_dI _ _)

end Isomorphism


section Rigidity

/-- Both the point fibre and image space are reached isomorphically
from a common earlier grade z. -/
structure Leg (X : Diagram K d) (z p : Grade d) (U : Window d) : Prop where
  atPoint : z ≤ p
  start : z ≤ U.lo
  bijPoint : Function.Bijective (X.map atPoint)
  bijEnd : Function.Bijective (X.map (start.trans U.valid))

namespace Leg

variable {z w : Grade d} (l : Leg X z p U)

def app : X.obj p ≃ₗ[K] X.image U :=
  (LinearEquiv.ofBijective (X.map l.atPoint) l.bijPoint).symm.trans
    (LinearEquiv.ofBijective (X.enter l.start) (by
      constructor
      · intro x y h
        exact l.bijEnd.1 (congrArg Subtype.val h)
      · intro y
        obtain ⟨x,hx⟩ := l.bijEnd.2 y.val
        exact ⟨x,Subtype.ext hx⟩))

lemma apply_map (x : X.obj z) : l.app (X.map l.atPoint x) = X.enter l.start x := by
  let e := LinearEquiv.ofBijective (X.map l.atPoint) l.bijPoint
  change X.enter l.start (e.symm (e x)) = _
  rw [LinearEquiv.symm_apply_apply]

include l in
lemma rank_eq : X.rank U = Module.finrank K (X.obj p) := l.app.finrank_eq.symm

lemma natural (m : Leg X w q V) (zw : z ≤ w) (pq : p ≤ q) (uv : U ≤ V) (x : X.obj p) :
    m.app (X.map pq x) = X.transport uv (l.app x) := by
  obtain ⟨x,rfl⟩ := l.bijPoint.2 x
  have comm : X.map pq (X.map l.atPoint x) = X.map m.atPoint (X.map zw x) := by
    rw [X.comp, X.comp]
  rw [comm, m.apply_map, l.apply_map]
  apply Subtype.ext
  rw [X.enter_val, X.transport_val, X.enter_val, X.comp, X.comp]

end Leg

/-- A common monotone family of windows on which both layers represent
the original fibres exactly. -/
theorem W.iso_of_legs (h : W X Y t) (z : Grade d → Grade d) (U : Grade d → Window d)
    (hz : Monotone z) (hu : Monotone U)
    (x : ∀ p, Leg X (z p) p (U p)) (x' : ∀ p, Leg X (z p) p ((U p).grow t))
    (y : ∀ p, Leg Y (z p) p (U p)) (y' : ∀ p, Leg Y (z p) p ((U p).grow t)) :
    Iso X Y := by
  have tight (p : Grade d) : X.rank (U p) = Y.rank ((U p).grow t) := by
    refine le_antisymm ?_ (h.right (U p))
    have h' := h.left (U p)
    rw [(x' p).rank_eq, (y p).rank_eq] at h'
    rwa [(x p).rank_eq, (y' p).rank_eq]
  let w : Grade d → Tight X Y t := fun p => ⟨U p, (U p).grow t, Or.inl rfl, tight p⟩
  obtain ⟨e⟩ := h.iso
  refine ⟨fun p => ((x p).app.trans (e.app (w p))).trans (y' p).app.symm, ?_⟩
  intro p q hpq v
  have hw : w p ≤ w q := ⟨hu hpq, Window.grow_mono _ (hu hpq)⟩
  apply (y' q).app.injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [(y' p).natural (y' q) (hz hpq) hpq hw.2, LinearEquiv.apply_symm_apply,
    (x p).natural (x q) (hz hpq) hpq hw.1]
  exact e.natural hw _

lemma centered_mono (a : ℝ≥0) (h : p ≤ q) : centered p a ≤ centered q a :=
  ⟨down_mono a h, up_mono a h⟩

/-- Zero-scale acceptance itself is precisely ordinary isomorphism,
with no constructibility assumption. -/
theorem W_zero_iff : W X Y 0 ↔ Iso X Y := by
  constructor
  · intro h
    have m (Z : Diagram K d) (p : Grade d) : Leg Z p p (centered p 0) := by
      have e : Function.Bijective (Z.map (le_refl p)) := by
        have h : ⇑(Z.map (le_refl p)) = id := funext (Z.ident p)
        rw [h]
        exact Function.bijective_id
      have k : centered p 0 = (⟨p,p,le_rfl⟩ : Window d) := Window.ext (down_zero _) (up_zero _)
      rw [k]
      exact ⟨le_rfl,le_rfl,e,e⟩
    exact h.iso_of_legs id (fun p => centered p 0) monotone_id
      (fun _ _ h => centered_mono _ h) (m X) (by simpa using m X) (m Y) (by simpa using m Y)
  · exact fun e => (e.interleaved 0).windows


/-- The two grades give identical comparisons with every grid cut, with
the boundary itself on the upper side as for left-closed cells. -/
def SameCell (G : Finset ℝ) (p q : Grade d) : Prop :=
  ∀ i, ∀ c ∈ G, c ≤ p i ↔ c ≤ q i

/-- The structure maps within each cell are isomorphisms. The same finite
list can be used on all axes by taking a union. No tail is discarded. -/
def Gridded (X : Diagram K d) (G : Finset ℝ) : Prop :=
  ∀ {p q : Grade d} (h : p ≤ q), SameCell G p q → Function.Bijective (X.map h)

def Constructible (X : Diagram K d) : Prop := ∃ G, Gridded X G

lemma Gridded.mono {G H : Finset ℝ} (h : Gridded X G) (g : G ⊆ H) : Gridded X H :=
  fun a b => h a (fun i c hc => b i c (g hc))

/-- The scale lies strictly below half every positive difference. -/
def Small (G : Finset ℝ) (t : ℝ≥0) : Prop :=
  ∀ u ∈ G, ∀ v ∈ G, u < v → u + 2*(t : ℝ) < v

lemma exists_small (G : Finset ℝ) : ∃ t : ℝ≥0, 0 < t ∧ Small G t := by
  let D := insert 1 (((G ×ˢ G).image (fun p : ℝ × ℝ => p.2 - p.1)).filter (0 < ·))
  have hn : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let b := D.min' hn
  have hb : 0 < b := by
    have h : b ∈ D := D.min'_mem hn
    rcases Finset.mem_insert.mp h with he | k
    · rw [he]; exact zero_lt_one
    · exact (Finset.mem_filter.mp k).2
  let t : ℝ≥0 := ⟨b/3, by positivity⟩
  refine ⟨t, ?_, ?_⟩
  · change 0 < b/(3:ℝ)
    positivity
  · intro u hu v hv huv
    have hm : v-u ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, rfl⟩, sub_pos.mpr huv⟩)
    have hd : b ≤ v-u := D.min'_le _ hm
    change u + 2*(b/3) < v
    linarith

namespace Grid

variable {G : Finset ℝ} {x y : ℝ}

/-- A point inside the same cell with a two-step margin to the right.
The extra candidate x-2t handles the unbounded lower tail. -/
private def candidates (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) :=
  insert (x - 2*(t : ℝ)) (G.filter (· ≤ x))

private def anchor (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) :=
  (candidates G t x).max' ⟨_, Finset.mem_insert_self _ _⟩

private lemma anchor_case (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) :
    anchor G t x = x - 2*t ∨ (anchor G t x ∈ G ∧ anchor G t x ≤ x) := by
  have h : anchor G t x ∈ candidates G t x := Finset.max'_mem _ _
  simpa only [candidates, Finset.mem_insert, Finset.mem_filter] using h

private lemma anchor_le (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) : anchor G t x ≤ x := by
  rcases anchor_case G t x with h | h
  · linarith [t.coe_nonneg]
  · exact h.2

private lemma cut_le_anchor (hc : y ∈ G) (h : y ≤ x) (t : ℝ≥0) : y ≤ anchor G t x :=
  Finset.le_max' (candidates G t x) y
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc,h⟩))

private lemma anchor_mono (G : Finset ℝ) (t : ℝ≥0) (h : x ≤ y) :
    anchor G t x ≤ anchor G t y := by
  rcases anchor_case G t x with k | k
  · rw [k]
    exact (show x - 2*t ≤ y - 2*t by linarith).trans
      (Finset.le_max' (candidates G t y) _ (Finset.mem_insert_self _ _))
  · exact cut_le_anchor k.1 (k.2.trans h) t

private lemma gap (s : Small G t) (hc : y ∈ G) (h : anchor G t x < y) :
    anchor G t x + 2*t < y := by
  rcases anchor_case G t x with k | k
  · have : x < y := lt_of_not_ge (fun hyx => h.not_ge (cut_le_anchor hc hyx t))
    linarith
  · exact s _ k.1 y hc h

def proj (G : Finset ℝ) (t : ℝ≥0) (p : Grade d) : Grade d := fun i => anchor G t (p i)

lemma proj_mono (G : Finset ℝ) (t : ℝ≥0) : Monotone (proj (d := d) G t) :=
  fun _ _ h i => anchor_mono _ _ (h i)

lemma proj_le (G : Finset ℝ) (t : ℝ≥0) (p : Grade d) : proj G t p ≤ p :=
  fun _ => anchor_le _ _ _

lemma proj_cell (G : Finset ℝ) (t : ℝ≥0) (p : Grade d) : SameCell G (proj G t p) p :=
  fun i _ hc => ⟨fun h => h.trans (proj_le _ _ _ i), fun h => cut_le_anchor hc h t⟩

lemma proj_room (s : Small G t) (p : Grade d) (h : proj G t p ≤ q)
    (k : q ≤ up (up (proj G t p) t) t) : SameCell G (proj G t p) q := by
  intro i c hc
  refine ⟨fun a => a.trans (h i), fun a => le_of_not_gt ?_⟩
  intro h'
  have l := gap s hc (show anchor G t (p i) < c from h')
  have m := k i
  change q i ≤ anchor G t (p i) + t + t at m
  linarith

end Grid


private def inner (p : Grade d) (t : ℝ≥0) : Window d := ⟨up p t, up p t, le_rfl⟩

private lemma Gridded.legs {G : Finset ℝ} (h : Gridded X G) (s : Small G t) (p : Grade d) :
    Leg X (Grid.proj G t p) p (inner (Grid.proj G t p) t) ∧
    Leg X (Grid.proj G t p) p ((inner (Grid.proj G t p) t).grow t) := by
  let z := Grid.proj G t p
  have hp := Grid.proj_le G t p
  have b := h hp (Grid.proj_cell G t p)
  have m : z ≤ ((inner z t).grow t).lo := by intro i; simp [inner, Window.grow, up, down]
  have k := le_up z t
  exact ⟨⟨hp,k,b,h k (Grid.proj_room s p k (le_up _ _))⟩,
    ⟨hp,m,b,h (k.trans (le_up _ _)) (Grid.proj_room s p (k.trans (le_up _ _)) le_rfl)⟩⟩

/-- Rank-equality comparisons below half the mesh give exact isomorphism.
This argument works directly at the comparison scale, without a rank bound. -/
theorem W.small_iso {G : Finset ℝ} (h : W X Y t) (gx : Gridded X G) (gy : Gridded Y G)
    (s : Small G t) : Iso X Y :=
  h.iso_of_legs (Grid.proj G t) (fun p => inner (Grid.proj G t p) t) (Grid.proj_mono _ _)
    (fun _ _ k => ⟨up_mono _ (Grid.proj_mono _ _ k), up_mono _ (Grid.proj_mono _ _ k)⟩)
    (fun p => (gx.legs s p).1) (fun p => (gx.legs s p).2)
    (fun p => (gy.legs s p).1) (fun p => (gy.legs s p).2)

/-- Right-continuous finite grids have zero distance exactly on isomorphic
modules. The finite sets of cuts on the two sides may differ. -/
theorem dW_zero_iff_iso (cx : Constructible X) (cy : Constructible Y) :
    dW X Y = 0 ↔ Iso X Y := by
  obtain ⟨G,gx⟩ := cx
  obtain ⟨H,gy⟩ := cy
  obtain ⟨t,ht,s⟩ := exists_small (G ∪ H)
  exact ⟨fun h => (W.of_zero h ht).small_iso
    (gx.mono Finset.subset_union_left) (gy.mono Finset.subset_union_right) s, Iso.zero⟩

end Rigidity

section Quotient

abbrev GridModule (K : Type u) [Field K] (d : ℕ) := { X : Diagram K d // Constructible X }

/-- An extended metric space by the separation quotient construction. -/
abbrev GridClass (K : Type u) [Field K] (d : ℕ) := SeparationQuotient (GridModule K d)

def isoClass (X : GridModule K d) : GridClass K d := SeparationQuotient.mk X

theorem isoClass_eq_iff (X Y : GridModule K d) : isoClass X = isoClass Y ↔ Iso X.val Y.val :=
  SeparationQuotient.mk_eq_mk.trans
    (EMetric.inseparable_iff.trans (dW_zero_iff_iso X.property Y.property))

theorem isoClass_edist (X Y : GridModule K d) :
    edist (isoClass X) (isoClass Y) = dW X.val Y.val := SeparationQuotient.edist_mk _ _

/-- The induced ordinary metric on any finite-distance component. -/
abbrev componentMetric (B : GridClass K d) :
    MetricSpace {A : GridClass K d // edist A B ≠ ⊤} :=
  EMetricSpace.toMetricSpace fun X Y => by
    change edist X.val Y.val ≠ ⊤
    have h := edist_triangle X.val B Y.val
    rw [edist_comm B Y.val] at h
    exact ne_of_lt (h.trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr X.property, lt_top_iff_ne_top.mpr Y.property⟩))

end Quotient


section LocalRecovery

/-- A monotone choice of admissible windows gives natural crossings
without adding a separation allowance to the delay. -/
private def Track.along (P : Track X Y) (z : Grade d → Grade d) (E : ℝ≥0)
    (mono : ∀ {p q}, p ≤ q → P.src (z p) ≤ P.src (z q) ∧ P.tgt (z p) ≤ P.tgt (z q))
    (start : ∀ p, p ≤ (P.src (z p)).lo) (stop : ∀ p, (P.tgt (z p)).hi ≤ up p E) :
    Shift X Y E where
  app p := P.via (z p) (start p) (stop p)
  natural := by
    intro p q h x
    rw [P.via_pre, P.via_post]
    exact (P.via_move (mono h).1 (mono h).2 (start p) (stop q) x).symm

/-- Local recovery from a monotone choice of tight windows. -/
theorem W.monotone_interleave (h : W X Y t) (U : Grade d → Window d) (m : Monotone U)
    (start : ∀ p, p ≤ (U p).lo) {B : ℝ≥0} (stop : ∀ p, (U p).hi ≤ up p B)
    (eq : ∀ p, X.rank (U p) = Y.rank ((U p).grow t)) : Interleaved X Y (B+t) := by
  obtain ⟨e⟩ := h.iso
  let w := fun p => (⟨U p, (U p).grow t, Or.inl rfl, eq p⟩ : Tight X Y t)
  let P := e.restrict w
  have mn {p q} (h : p ≤ q) : P.src p ≤ P.src q ∧ P.tgt p ≤ P.tgt q :=
    ⟨m h, Window.grow_mono _ (m h)⟩
  have mn' {p q} (h : p ≤ q) :
      P.flip.src (up p t) ≤ P.flip.src (up q t) ∧ P.flip.tgt (up p t) ≤ P.flip.tgt (up q t) :=
    ⟨(mn (up_mono _ h)).2,(mn (up_mono _ h)).1⟩
  have last (p) : (P.tgt p).hi ≤ up p (B+t) := by
    rw [← up_add]
    exact up_mono t (stop p)
  have first' (p) : p ≤ (P.tgt (up p t)).lo := by
    intro i
    change p i ≤ (U (up p t)).lo i - t
    exact le_sub_iff_add_le.mpr (start (up p t) i)
  have last' (p) : (P.src (up p t)).hi ≤ up p (B+t) := by
    rw [add_comm B t, ← up_add]
    exact stop (up p t)
  let f := P.along id (B+t) mn start last
  let g := P.flip.along (fun p => up p t) (B+t) mn' first' last'
  refine ⟨f,g,?_,?_⟩
  · intro p x
    have k := mn ((le_up p (B+t)).trans (le_up _ t))
    exact P.via_return k.1 k.2 (start p) (last p) (first' _) (last' _) _ x
  · intro p y
    have s : up p t ≤ up p (B+t) := by
      rw [add_comm B t, ← up_add]
      exact le_up _ _
    exact P.flip.via_return (mn s).2 (mn s).1 (first' p) (last' p) (start _) (last _) _ y

/-- Extending the source and target by arrows that are isomorphisms
preserves the rank, without requiring the intervening arrow to be invertible. -/
lemma Diagram.rank_collar (X : Diagram K d) (l : V.lo ≤ U.lo) (k : U.hi ≤ V.hi)
    (bl : Function.Bijective (X.map l)) (bk : Function.Bijective (X.map k)) :
    X.rank V = X.rank U := by
  have eq : X.image V = (X.image U).map (X.map k) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      refine ⟨X.map U.valid (X.map l x), ⟨_,rfl⟩, ?_⟩
      rw [X.comp, X.comp]
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      obtain ⟨v,rfl⟩ := bl.2 x
      refine ⟨v, ?_⟩
      rw [X.comp, X.comp]
  unfold Diagram.rank
  rw [eq]
  exact (LinearEquiv.ofBijective (X.map k) bk).finrank_map_eq (X.image U)

lemma Ranks.tight_of_collar (h : Ranks X Y t) (U : Window d)
    (he : X.rank ((U.grow t).grow t) = X.rank U) :
    X.rank U = Y.rank (U.grow t) :=
  le_antisymm (he.ge.trans (h.left _)) (h.right _)


/-- Per-axis grids keep the relevant gap on each individual axis. -/
def AxisGridded (X : Diagram K d) (G : Fin d → Finset ℝ) : Prop :=
  ∀ {p q : Grade d} (h : p ≤ q),
    (∀ i, ∀ c ∈ G i, c ≤ p i ↔ c ≤ q i) → Function.Bijective (X.map h)

theorem AxisGridded.constructible {G : Fin d → Finset ℝ} (h : AxisGridded X G) :
    Constructible X := by
  refine ⟨Finset.univ.biUnion G, fun k e => h k ?_⟩
  intro i c hc
  exact e i c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)

namespace Grid

private lemma lower (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) :
    x - 2*(t : ℝ) ≤ anchor G t x :=
  Finset.le_max' (candidates G t x) _ (Finset.mem_insert_self _ _)

/-- The first endpoint is the maximum of p and all c+2t with c≤p.
The last is the maximum of that first endpoint and all cuts ≤ first+2t. -/
private def first (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) := anchor G t x + 2*t

private def last (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) := anchor G t (first G t x + 2*t)

private lemma first_le_last (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) :
    first G t x ≤ last G t x := by
  simpa only [last, add_sub_cancel_right] using lower G t (first G t x + 2*t)

private lemma last_four (G : Finset ℝ) (t : ℝ≥0) (x : ℝ) :
    last G t x ≤ x + 4*t := by
  unfold last first
  linarith [anchor_le G t x, anchor_le G t (anchor G t x + 2*t + 2*t)]

private lemma last_two {G : Finset ℝ} (s : Small G (2*t)) (x : ℝ) :
    last G t x ≤ x + 2*t := by
  rcases anchor_case G t x with hx | ⟨hc,hx⟩
  · have h : first G t x = x := by unfold first; linarith
    unfold last
    rw [h]
    exact anchor_le _ _ _
  · rcases anchor_case G t (first G t x + 2*t) with h | ⟨hy,hl⟩
    · unfold last
      unfold first at *
      linarith
    · by_contra! k
      have hxy : anchor G t x < anchor G t (first G t x + 2*t) :=
        lt_of_le_of_lt (hx.trans (le_add_of_nonneg_right (by positivity))) k
      have H := s _ hc _ hy hxy
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, first] at H hl
      linarith

private def localWindow (G : Fin d → Finset ℝ) (t : ℝ≥0) (p : Grade d) : Window d :=
  ⟨fun i => first (G i) t (p i), fun i => last (G i) t (p i),
    fun _ => first_le_last _ _ _⟩

private lemma local_mono (G : Fin d → Finset ℝ) (t : ℝ≥0) : Monotone (localWindow G t) := by
  intro p q h
  have step (i) : first (G i) t (p i) ≤ first (G i) t (q i) :=
    add_le_add_left (anchor_mono _ _ (h i)) _
  exact ⟨step, fun i => anchor_mono _ _ (add_le_add_left (step i) _)⟩

private lemma local_start (G : Fin d → Finset ℝ) (t : ℝ≥0) (p : Grade d) :
    p ≤ (localWindow G t p).lo := by
  intro i
  exact sub_le_iff_le_add.mp (lower (G i) t (p i))

private lemma local_rank {G : Fin d → Finset ℝ} (gx : AxisGridded X G)
    (s : ∀ i, Small (G i) t) (p : Grade d) :
    X.rank (((localWindow G t p).grow t).grow t) = X.rank (localWindow G t p) := by
  let U := localWindow G t p
  let V := (U.grow t).grow t
  have l : V.lo ≤ U.lo := (down_le _ _).trans (down_le _ _)
  have k : U.hi ≤ V.hi := (le_up _ _).trans (le_up _ _)
  refine X.rank_collar l k (gx l ?_) (gx k ?_)
  · intro i c hc
    refine ⟨fun h => h.trans (l i), fun h => ?_⟩
    change c ≤ anchor (G i) t (p i) + 2*t at h
    have e : c ≤ anchor (G i) t (p i) :=
      le_of_not_gt (fun u => (gap (s i) hc u).not_ge h)
    change c ≤ anchor (G i) t (p i) + 2*t - t - t
    linarith
  · intro i c hc
    refine ⟨fun h => h.trans (k i), fun h => le_of_not_gt ?_⟩
    intro u
    have H := gap (s i) hc (show anchor (G i) t (first (G i) t (p i) + 2*t) < c from u)
    change c ≤ anchor (G i) t (first (G i) t (p i) + 2*t) + t + t at h
    linarith

end Grid


variable {G : Fin d → Finset ℝ}

lemma Small.mono {G : Finset ℝ} (s : Small G b) (h : a ≤ b) : Small G a := by
  intro u hu v hv huv
  have h' : (a : ℝ) ≤ b := h
  linarith [s u hu v hv huv]

/-- The local constant is five up to half the grid spacing of the first diagram. -/
theorem W.local_five (h : W X Y t) (gx : AxisGridded X G) (s : ∀ i, Small (G i) t) :
    Interleaved X Y (5*t) := by
  have last (p : Grade d) : (Grid.localWindow G t p).hi ≤ up p (4*t) := by
    intro i
    simpa only [Grid.localWindow, up, NNReal.coe_mul, NNReal.coe_ofNat]
      using Grid.last_four (G i) t (p i)
  have he : 5*t = 4*t + t := by
    rw [show (5 : ℝ≥0) = 4 + 1 by norm_num, add_mul, one_mul]
  rw [he]
  exact h.monotone_interleave _ (Grid.local_mono G t) (Grid.local_start G t) last
    (fun p => h.toRanks.tight_of_collar _ (Grid.local_rank gx s p))

/-- Using asymmetric inner windows reduces five to three in the smaller
neighborhood. No rank bound or common grid is required of the second diagram. -/
theorem W.local_three (h : W X Y t) (gx : AxisGridded X G) (s : ∀ i, Small (G i) (2*t)) :
    Interleaved X Y (3*t) := by
  have last (p : Grade d) : (Grid.localWindow G t p).hi ≤ up p (2*t) := by
    intro i
    simpa only [Grid.localWindow, up, NNReal.coe_mul, NNReal.coe_ofNat]
      using Grid.last_two (s i) (p i)
  have he : 3*t = 2*t + t := by
    rw [show (3 : ℝ≥0) = 2 + 1 by norm_num, add_mul, one_mul]
  have s' (i) := (s i).mono (show t ≤ 2*t by rw [two_mul]; exact le_add_of_nonneg_right zero_le)
  rw [he]
  exact h.monotone_interleave _ (Grid.local_mono G t) (Grid.local_start G t) last
    (fun p => h.toRanks.tight_of_collar _ (Grid.local_rank gx s' p))

private lemma local_inf {C : ℕ} (hc : 0 < C) (h : dW X Y < (b : ℝ≥0∞))
    (recov : ∀ a ≤ b, W X Y a → Interleaved X Y (C*a)) :
    dI X Y ≤ C*dW X Y := by
  have h₀ : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hTop : (C : ℝ≥0∞) ≠ ∞ := by simp
  rw [dW, ENNReal.mul_iInf_of_ne h₀ hTop]
  refine le_iInf fun a => ?_
  rw [ENNReal.mul_iInf_of_ne h₀ hTop]
  refine le_iInf fun ha => ?_
  rcases le_total a b with k | k
  · simpa using (recov a k ha).bound
  · have bound : dI X Y ≤ C*(b : ℝ≥0∞) := by
      simpa using (recov b le_rfl (W.of_lt h)).bound
    exact bound.trans (mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr k) zero_le)

/-- A lower bound on the spacing is imposed per axis, including axes
with zero or one cut, where the condition is vacuous. -/
def Spacing (G : Fin d → Finset ℝ) (γ : ℝ≥0) : Prop :=
  ∀ i, ∀ u ∈ G i, ∀ v ∈ G i, u < v → (γ : ℝ) ≤ v-u

theorem dI_local_five {γ : ℝ≥0} (gx : AxisGridded X G) (s : Spacing G γ)
    (h : dW X Y < (↑(γ/2 : ℝ≥0) : ℝ≥0∞)) : dI X Y ≤ 5*dW X Y := by
  obtain ⟨t,ht,hg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have h' : t < γ/2 := ENNReal.coe_lt_coe.mp hg
  have ht' : (t : ℝ) < (γ : ℝ)/2 := by exact_mod_cast h'
  have sm (i) : Small (G i) t := by intro u hu v hv huv; linarith [s i u hu v hv huv]
  simpa using local_inf (C := 5) (by norm_num) ht
    (fun _ k hw => by simpa using hw.local_five gx (fun i => (sm i).mono k))

theorem dI_local_three {γ : ℝ≥0} (gx : AxisGridded X G) (s : Spacing G γ)
    (h : dW X Y < (↑(γ/4 : ℝ≥0) : ℝ≥0∞)) : dI X Y ≤ 3*dW X Y := by
  obtain ⟨t,ht,hg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have h' : t < γ/4 := ENNReal.coe_lt_coe.mp hg
  have ht' : (t : ℝ) < (γ : ℝ)/4 := by exact_mod_cast h'
  have sm (i) : Small (G i) (2*t) := by
    intro u hu v hv huv
    rw [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [s i u hu v hv huv]
  simpa using local_inf (C := 3) (by norm_num) ht
    (fun _ k hw => by
      simpa using hw.local_three gx (fun i => (sm i).mono (mul_le_mul_of_nonneg_left k zero_le)))

end LocalRecovery


section GridTransport

variable {G : Fin d → Finset ℝ} {U' V' : Window d}

/-- Equal endpoint records in a grid, allowing unbounded cells. -/
structure Cells (G : Fin d → Finset ℝ) (U V : Window d) : Prop where
  lo : ∀ i, ∀ c ∈ G i, c ≤ U.lo i ↔ c ≤ V.lo i
  hi : ∀ i, ∀ c ∈ G i, c ≤ U.hi i ↔ c ≤ V.hi i

namespace Window

def merge (U V : Window d) : Window d :=
  ⟨U.lo ⊔ V.lo, U.hi ⊔ V.hi, sup_le_sup U.valid V.valid⟩

lemma le_merge_left (U V : Window d) : U ≤ merge U V := ⟨le_sup_left, le_sup_left⟩
lemma le_merge_right (U V : Window d) : V ≤ merge U V := ⟨le_sup_right, le_sup_right⟩

lemma merge_mono (h : U ≤ U') (k : V ≤ V') : merge U V ≤ merge U' V' :=
  ⟨sup_le_sup h.1 k.1, sup_le_sup h.2 k.2⟩

end Window

namespace Cells

open Window

lemma symm (c : Cells G U V) : Cells G V U :=
  ⟨fun i u h => (c.lo i u h).symm, fun i u h => (c.hi i u h).symm⟩

lemma merge_left (c : Cells G U V) : Cells G U (merge U V) := by
  constructor
  · intro i u h
    change u ≤ U.lo i ↔ u ≤ max (U.lo i) (V.lo i)
    rw [le_max_iff, ← c.lo i u h, or_self]
  · intro i u h
    change u ≤ U.hi i ↔ u ≤ max (U.hi i) (V.hi i)
    rw [le_max_iff, ← c.hi i u h, or_self]

lemma merge_right (c : Cells G U V) : Cells G V (merge U V) := by
  constructor
  · intro i u h
    change u ≤ V.lo i ↔ u ≤ max (U.lo i) (V.lo i)
    rw [le_max_iff, c.lo i u h, or_self]
  · intro i u h
    change u ≤ V.hi i ↔ u ≤ max (U.hi i) (V.hi i)
    rw [le_max_iff, c.hi i u h, or_self]

/-- Inside a record, every comparable pair induces an actual linear isomorphism. -/
def isoLE (c : Cells G U V) (gx : AxisGridded X G) (h : U ≤ V) :
    X.image U ≃ₗ[K] X.image V :=
  LinearEquiv.ofBijective (X.transport h) (by
    constructor
    · intro x y e
      exact Subtype.ext ((gx h.2 c.hi).1 (congrArg Subtype.val e))
    · rintro ⟨_,y,rfl⟩
      obtain ⟨x,rfl⟩ := (gx h.1 c.lo).2 y
      refine ⟨⟨X.map U.valid x, ⟨x,rfl⟩⟩, Subtype.ext ?_⟩
      change X.map h.2 (X.map U.valid x) = X.map V.valid (X.map h.1 x)
      rw [X.comp, X.comp])

/-- Transport through the common componentwise maximum. -/
def equiv (c : Cells G U V) (gx : AxisGridded X G) : X.image U ≃ₗ[K] X.image V :=
  (c.merge_left.isoLE gx (le_merge_left U V)).trans
    (c.merge_right.isoLE gx (le_merge_right U V)).symm

lemma equiv_spec (c : Cells G U V) (gx : AxisGridded X G) (x : X.image U) :
    X.transport (le_merge_right U V) (c.equiv gx x) = X.transport (le_merge_left U V) x := by
  exact LinearEquiv.apply_symm_apply (c.merge_right.isoLE gx (le_merge_right U V))
    (X.transport (le_merge_left U V) x)

lemma rank (c : Cells G U V) (gx : AxisGridded X G) : X.rank U = X.rank V :=
  (c.equiv gx).finrank_eq

lemma natural (c : Cells G U V) (c' : Cells G U' V') (gx : AxisGridded X G)
    (h : U ≤ U') (k : V ≤ V') (x : X.image U) :
    c'.equiv gx (X.transport h x) = X.transport k (c.equiv gx x) := by
  have l := merge_mono h k
  apply (c'.merge_right.isoLE gx (le_merge_right U' V')).injective
  change X.transport (le_merge_right U' V') _ = X.transport (le_merge_right U' V') _
  rw [c'.equiv_spec, X.transport_comp, X.transport_comp,
    ← X.transport_comp (le_merge_right U V) l, c.equiv_spec, X.transport_comp]

lemma natural_symm (c : Cells G U V) (c' : Cells G U' V') (gx : AxisGridded X G)
    (h : U ≤ U') (k : V ≤ V') (y : X.image V) :
    (c'.equiv gx).symm (X.transport k y) = X.transport h ((c.equiv gx).symm y) := by
  apply (c'.equiv gx).injective
  rw [LinearEquiv.apply_symm_apply, c.natural c' gx h k, LinearEquiv.apply_symm_apply]

end Cells

/-- A realization of the same four endpoint records at a possibly different scale. -/
structure Matches (G : Fin d → Finset ℝ) (P : Tight X Y a) (Q : Tight X Y b) : Prop where
  left : Cells G P.left Q.left
  right : Cells G P.right Q.right

namespace Matches

variable {P P' : Tight X Y a} {Q Q' : Tight X Y b}

def pull (c : Matches G P Q) (gx : AxisGridded X G) (gy : AxisGridded Y G)
    (e : ImageIso X Y b) : X.image P.left ≃ₗ[K] Y.image P.right :=
  ((c.left.equiv gx).trans (e.app Q)).trans (c.right.equiv gy).symm

lemma natural (c : Matches G P Q) (k : Matches G P' Q')
    (gx : AxisGridded X G) (gy : AxisGridded Y G) (e : ImageIso X Y b)
    (h : P ≤ P') (l : Q ≤ Q') (x : X.image P.left) :
    k.pull gx gy e (X.transport h.1 x) = Y.transport h.2 (c.pull gx gy e x) := by
  simp only [pull, LinearEquiv.trans_apply]
  rw [c.left.natural k.left gx h.1 l.1, e.natural l, c.right.natural_symm k.right gy h.2 l.2]

/-- Realizations can depend on the individual arrow, provided the second
endpoint can be taken above its chosen representative. -/
theorem lift_iso (gx : AxisGridded X G) (gy : AxisGridded Y G) (e : ImageIso X Y b)
    (f : Tight X Y a → Tight X Y b) (hf : ∀ P, Matches G P (f P))
    (pair : ∀ {P P' : Tight X Y a}, P ≤ P' →
      ∃ Q', f P ≤ Q' ∧ f P' ≤ Q' ∧ Matches G P' Q') : Nonempty (ImageIso X Y a) := by
  refine ⟨⟨fun P => (hf P).pull gx gy e, ?_⟩⟩
  intro P P' h x
  obtain ⟨Q',hl,hr,hc⟩ := pair h
  have H := (hf P').natural hc gx gy e le_rfl hr (X.transport h.1 x)
  rw [X.transport_id, Y.transport_id] at H
  exact H.symm.trans ((hf P).natural hc gx gy e h hl x)

end Matches

end GridTransport


section ScaleGeometry

/-- No positive cut difference divided by 1, 2 or 3 is crossed on [a,b]. -/
def Clear (F : Finset ℝ) (a b : ℝ≥0) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
    u + n*(a : ℝ) < v → u + n*(b : ℝ) < v

namespace Projection

variable {F : Finset ℝ} {x y u v : ℝ}

/-- Encode all three positions relative to a shifted cut.
The first lower candidate handles coordinates lying below every cut. -/
private def lowerSet (F : Finset ℝ) (a b : ℝ≥0) (x : ℝ) : Finset ℝ :=
  insert (x - 2*((b:ℝ)-a))
    ((((F ×ˢ Finset.Icc (-1:ℤ) 1).filter
      (fun p : ℝ × ℤ => p.1 + p.2*(a:ℝ) ≤ x))).image (fun p : ℝ × ℤ => p.1 + p.2*(b:ℝ)))

private def push (F : Finset ℝ) (a b : ℝ≥0) (x : ℝ) :=
  (lowerSet F a b x).max' ⟨_, Finset.mem_insert_self _ _⟩

private lemma baseline (F : Finset ℝ) (a b : ℝ≥0) (x : ℝ) :
    x - 2*((b:ℝ)-a) ≤ push F a b x :=
  Finset.le_max' (lowerSet F a b x) _ (Finset.mem_insert_self _ _)

private lemma cut_le (hu : u ∈ F) {i : ℤ} (hi : -1 ≤ i) (ki : i ≤ 1)
    (h : u + i*(a:ℝ) ≤ x) (b : ℝ≥0) : u + i*(b:ℝ) ≤ push F a b x := by
  apply Finset.le_max' (lowerSet F a b x)
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(u,i),?_,rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_Icc.mpr ⟨hi,ki⟩⟩,h⟩

private lemma push_cases (F : Finset ℝ) (a b : ℝ≥0) (x : ℝ) :
    push F a b x = x - 2*((b:ℝ)-a) ∨
      ∃ u ∈ F, ∃ i : ℤ, -1 ≤ i ∧ i ≤ 1 ∧ u + i*(a:ℝ) ≤ x ∧
        push F a b x = u + i*(b:ℝ) := by
  have h : push F a b x ∈ lowerSet F a b x := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl h
  · obtain ⟨⟨u,i⟩,hk,he⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hk
    obtain ⟨hu,hi⟩ := Finset.mem_product.mp hm
    exact Or.inr ⟨u,hu,i,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,hl,he.symm⟩

private lemma push_mono (F : Finset ℝ) (a b : ℝ≥0) (h : x ≤ y) :
    push F a b x ≤ push F a b y := by
  rcases push_cases F a b x with e | ⟨u,hu,i,hi,ki,k,e⟩
  · rw [e]
    exact (sub_le_sub_right h _).trans (baseline _ _ _ _)
  · rw [e]
    exact cut_le hu hi ki (k.trans h) _

/-- The only positive coefficients to check are i+r-k with i,k in [-1,1]
and r in {0,1}. A nonpositive coefficient is automatic for a≤b. -/
private lemma strict (ab : a ≤ b) (s : Clear F a b) (hu : u ∈ F) (hv : v ∈ F)
    {j : ℤ} (hj : j ≤ 3) (h : u + j*(a:ℝ) < v) : u + j*(b:ℝ) < v := by
  rcases le_or_gt j 0 with k | k
  · have kj : (j:ℝ) ≤ 0 := by exact_mod_cast k
    have h' := mul_le_mul_of_nonpos_left (show (a:ℝ) ≤ b from ab) kj
    linarith
  · have e : (j.toNat : ℝ) = j := by exact_mod_cast (Int.toNat_of_nonneg k.le)
    rw [← e] at h ⊢
    exact s _ hu _ hv j.toNat (by omega) (by omega) h

private lemma upper (ab : a ≤ b) (s : Clear F a b) (hv : v ∈ F)
    {k r : ℤ} (hk : -1 ≤ k) (hr : r ≤ 1)
    (h : x + r*(a:ℝ) < v + k*(a:ℝ)) :
    push F a b x + r*(b:ℝ) < v + k*(b:ℝ) := by
  rcases push_cases F a b x with e | ⟨u,hu,i,_,ki,kx,e⟩
  · have d : (r:ℝ) - k ≤ 2 := by exact_mod_cast (show r-k ≤ 2 by omega)
    have hb : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr ab
    have := mul_le_mul_of_nonneg_right d hb
    rw [e]
    linarith
  · have m : u + ((i+r-k:ℤ):ℝ)*(a:ℝ) < v := by push_cast; linarith
    have H := strict ab s hu hv (by omega : i+r-k ≤ 3) m
    push_cast at H
    rw [e]
    linarith

private def Good (F : Finset ℝ) (a b : ℝ≥0) (x y : ℝ) : Prop :=
  ∀ v ∈ F, ∀ k : ℤ, -1 ≤ k → k ≤ 1 →
    (v + k*(a:ℝ) ≤ x ↔ v + k*(b:ℝ) ≤ y)

private lemma good (ab : a ≤ b) (s : Clear F a b) (x : ℝ) : Good F a b x (push F a b x) := by
  intro v hv k hk kk
  refine ⟨fun h => cut_le hv hk kk h _, fun h => le_of_not_gt ?_⟩
  intro hx
  have h' := upper ab s hv hk (r := 0) (by omega) (x := x) (by simpa using hx)
  simp only [Int.cast_zero, zero_mul, add_zero] at h'
  exact h'.not_ge h

private lemma good_mixed (ab : a ≤ b) (s : Clear F a b) (hxy : x + a ≤ y) :
    Good F a b y (max (push F a b y) (push F a b x + b)) := by
  intro v hv k hk kk
  refine ⟨fun h => (cut_le hv hk kk h _).trans (le_max_left _ _), ?_⟩
  intro h
  rcases le_max_iff.mp h with h | h
  · exact (good ab s y _ hv _ hk kk).mpr h
  · by_contra! hy
    have hx : x + (↑(1:ℤ):ℝ)*a < v + k*(a:ℝ) := by simpa using hxy.trans_lt hy
    have h' := upper ab s hv hk (by omega : (1:ℤ) ≤ 1) hx
    simp only [Int.cast_one, one_mul] at h'
    exact h'.not_ge h

end Projection


namespace Projection

variable {G : Fin d → Finset ℝ}

private def proj (G : Fin d → Finset ℝ) (a b : ℝ≥0) (U : Window d) : Window d :=
  ⟨fun i => push (G i) a b (U.lo i), fun i => push (G i) a b (U.hi i),
    fun i => push_mono _ _ _ (U.valid i)⟩

private lemma proj_mono (G : Fin d → Finset ℝ) (a b : ℝ≥0) (h : U ≤ V) :
    proj G a b U ≤ proj G a b V :=
  ⟨fun i => push_mono _ _ _ (h.1 i), fun i => push_mono _ _ _ (h.2 i)⟩

private def Four (G : Fin d → Finset ℝ) (a b : ℝ≥0) (U V : Window d) : Prop :=
  Cells G U V ∧ Cells G (U.grow a) (V.grow b)

private lemma records (l : ∀ i, Good (G i) a b (U.lo i) (V.lo i))
    (k : ∀ i, Good (G i) a b (U.hi i) (V.hi i)) : Four G a b U V := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i u hu
    simpa using l i u hu 0 (by omega) (by omega)
  · intro i u hu
    simpa using k i u hu 0 (by omega) (by omega)
  · intro i u hu
    change u ≤ U.lo i - a ↔ u ≤ V.lo i - b
    rw [le_sub_iff_add_le, le_sub_iff_add_le]
    simpa using l i u hu 1 (by omega) (by omega)
  · intro i u hu
    change u ≤ U.hi i + a ↔ u ≤ V.hi i + b
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    simpa [sub_eq_add_neg] using k i u hu (-1) (by omega) (by omega)

private lemma proj_records (ab : a ≤ b) (s : ∀ i, Clear (G i) a b) (U : Window d) :
    Four G a b U (proj G a b U) :=
  records (fun i => good ab (s i) _) (fun i => good ab (s i) _)

private lemma mixed_iff :
    (U ≤ V.grow a ∧ U.grow a ≤ V) ↔ up U.lo a ≤ V.lo ∧ up U.hi a ≤ V.hi := by
  constructor
  · rintro ⟨l,k⟩
    exact ⟨fun i => le_sub_iff_add_le.mp (l.1 i), k.2⟩
  · rintro ⟨l,k⟩
    exact ⟨⟨fun i => le_sub_iff_add_le.mpr (l i),
      (le_up _ _).trans (k.trans (le_up _ _))⟩,
      ⟨(down_le _ _).trans ((le_up _ _).trans l),k⟩⟩

/-- One mixed arrow needs a joint realization. Raise the projected second
endpoint by taking its maximum with the shifted projected first one. -/
private lemma proj_mixed (ab : a ≤ b) (s : ∀ i, Clear (G i) a b)
    (l : U ≤ V.grow a) (k : U.grow a ≤ V) :
    ∃ L, Four G a b V L ∧ proj G a b V ≤ L ∧
      proj G a b U ≤ L.grow b ∧ (proj G a b U).grow b ≤ L := by
  obtain ⟨hlo,hhi⟩ := mixed_iff.mp ⟨l,k⟩
  let X := proj G a b U
  let Y := proj G a b V
  let L : Window d := ⟨Y.lo ⊔ up X.lo b, Y.hi ⊔ up X.hi b, sup_le_sup Y.valid (up_mono _ X.valid)⟩
  refine ⟨L, records ?_ ?_, ⟨le_sup_left, le_sup_left⟩, mixed_iff.mpr ⟨le_sup_right,le_sup_right⟩⟩
  · exact fun i => good_mixed ab (s i) (hlo i)
  · exact fun i => good_mixed ab (s i) (hhi i)

end Projection

end ScaleGeometry


section ScaleTransfer

namespace Projection

variable {G : Fin d → Finset ℝ}

private lemma realize_left (gx : AxisGridded X G) (gy : AxisGridded Y G)
    (P : Tight X Y a) (hp : P.right = P.left.grow a)
    (c : Four G a b P.left V) :
    ∃ Q : Tight X Y b, Matches G P Q ∧ Q.left = V ∧ Q.right = V.grow b := by
  have cy : Cells G P.right (V.grow b) := by rw [hp]; exact c.2
  have he := (c.1.rank gx).symm.trans (P.equal.trans (cy.rank gy))
  exact ⟨⟨V,V.grow b,Or.inl rfl,he⟩,⟨c.1,cy⟩,rfl,rfl⟩

private lemma realize_right (gx : AxisGridded X G) (gy : AxisGridded Y G)
    (P : Tight X Y a) (hp : P.left = P.right.grow a)
    (c : Four G a b P.right V) :
    ∃ Q : Tight X Y b, Matches G P Q ∧ Q.right = V ∧ Q.left = V.grow b := by
  have cx : Cells G P.left (V.grow b) := by rw [hp]; exact c.2
  have he := (cx.rank gx).symm.trans (P.equal.trans (c.1.rank gy))
  exact ⟨⟨V.grow b,V,Or.inr rfl,he⟩,⟨cx,c.1⟩,rfl,rfl⟩

private def Chosen (G : Fin d → Finset ℝ) (P : Tight X Y a) (Q : Tight X Y b) : Prop :=
  (P.right = P.left.grow a ∧ Q.left = proj G a b P.left ∧ Q.right = (proj G a b P.left).grow b) ∨
  (P.left = P.right.grow a ∧ Q.right = proj G a b P.right ∧ Q.left = (proj G a b P.right).grow b)

private lemma choose_one (gx : AxisGridded X G) (gy : AxisGridded Y G)
    (ab : a ≤ b) (s : ∀ i, Clear (G i) a b) (P : Tight X Y a) :
    ∃ Q : Tight X Y b, Matches G P Q ∧ Chosen G P Q := by
  rcases P.aligned with k | k
  · obtain ⟨Q,c,l,r⟩ := realize_left gx gy P k (proj_records ab s _)
    exact ⟨Q,c,Or.inl ⟨k,l,r⟩⟩
  · obtain ⟨Q,c,r,l⟩ := realize_right gx gy P k (proj_records ab s _)
    exact ⟨Q,c,Or.inr ⟨k,r,l⟩⟩

private lemma choose_pair (gx : AxisGridded X G) (gy : AxisGridded Y G)
    (ab : a ≤ b) (s : ∀ i, Clear (G i) a b)
    {P P' : Tight X Y a} {Q Q' : Tight X Y b} (h : P ≤ P')
    (sel : Chosen G P Q) (sel' : Chosen G P' Q') (c' : Matches G P' Q') :
    ∃ S, Q ≤ S ∧ Q' ≤ S ∧ Matches G P' S := by
  have l : P.left ≤ P'.left := h.1
  have r : P.right ≤ P'.right := h.2
  rcases sel with ⟨p,x,y⟩ | ⟨p,y,x⟩ <;> rcases sel' with ⟨p',x',y'⟩ | ⟨p',y',x'⟩
  · refine ⟨Q',?_,le_rfl,c'⟩
    rw [Tight.le_iff,x,y,x',y']
    exact ⟨proj_mono _ _ _ l, Window.grow_mono _ (proj_mono _ _ _ l)⟩
  · rw [p'] at l
    rw [p] at r
    obtain ⟨V,cv,hv,u,v⟩ := proj_mixed ab s l r
    obtain ⟨S,cs,e,f⟩ := realize_right gx gy P' p' cv
    refine ⟨S,?_,?_,cs⟩
    · rw [Tight.le_iff,x,y,e,f]
      exact ⟨u,v⟩
    · rw [Tight.le_iff,x',y',e,f]
      exact ⟨Window.grow_mono _ hv,hv⟩
  · rw [p] at l
    rw [p'] at r
    obtain ⟨V,cv,hv,u,v⟩ := proj_mixed ab s r l
    obtain ⟨S,cs,e,f⟩ := realize_left gx gy P' p' cv
    refine ⟨S,?_,?_,cs⟩
    · rw [Tight.le_iff,x,y,e,f]
      exact ⟨v,u⟩
    · rw [Tight.le_iff,x',y',e,f]
      exact ⟨hv,Window.grow_mono _ hv⟩
  · refine ⟨Q',?_,le_rfl,c'⟩
    rw [Tight.le_iff,x,y,x',y']
    exact ⟨Window.grow_mono _ (proj_mono _ _ _ r), proj_mono _ _ _ r⟩

end Projection

open Projection

/-- The endpoint record transfer works for the full equality poset.
The chosen representatives need not be ordered across orientations. -/
theorem W.transfer {G : Fin d → Finset ℝ} (gx : AxisGridded X G) (gy : AxisGridded Y G)
    (ab : a ≤ b) (s : ∀ i, Clear (G i) a b) (h : W X Y b) : W X Y a := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro U
    obtain ⟨l,k⟩ := proj_records ab s U
    rw [k.rank gy, l.rank gx]
    exact h.right _
  · intro U
    obtain ⟨l,k⟩ := proj_records ab s U
    rw [k.rank gx, l.rank gy]
    exact h.left _
  · obtain ⟨e⟩ := h.iso
    choose f hf sel using choose_one gx gy ab s
    exact Matches.lift_iso gx gy e f hf (fun {_ _} h => choose_pair gx gy ab s h (sel _) (sel _) (hf _))

end ScaleTransfer


section Critical

variable {G : Fin d → Finset ℝ}

/-- The finite candidate set includes zero and each positive same-axis
cut difference divided by one, two or three. -/
def critical (G : Fin d → Finset ℝ) : Finset ℝ≥0 :=
  insert 0 (Finset.univ.biUnion fun i =>
    (((G i ×ˢ G i) ×ˢ Finset.Icc (1:ℕ) 3).image
      (fun p : (ℝ × ℝ) × ℕ => ((p.1.2 - p.1.1) / (p.2:ℝ)).toNNReal)))

lemma mem_critical {i : Fin d} {u v : ℝ} {n : ℕ} (hu : u ∈ G i) (hv : v ∈ G i)
    (hn : 1 ≤ n) (hn' : n ≤ 3) : ((v-u)/(n:ℝ)).toNNReal ∈ critical G := by
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
  exact Finset.mem_image.mpr ⟨((u,v),n),Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hu,hv⟩,Finset.mem_Icc.mpr ⟨hn,hn'⟩⟩,rfl⟩

lemma clear_of_critical (h : ∀ c ∈ critical G, a < c → b < c) (i : Fin d) :
    Clear (G i) a b := by
  intro u hu v hv n hn hn' ha
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have k : a < ((v-u)/(n:ℝ)).toNNReal := by
    rw [Real.lt_toNNReal_iff_coe_lt, lt_div_iff₀ hp]
    linarith
  have l := h _ (mem_critical hu hv hn hn') k
  rw [Real.lt_toNNReal_iff_coe_lt, lt_div_iff₀ hp] at l
  linarith

private lemma right_clear (G : Fin d → Finset ℝ) (a : ℝ≥0) :
    ∃ b, a < b ∧ ∀ i, Clear (G i) a b := by
  let D := insert (a+1) ((critical G).filter (a < ·))
  have hn : D.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have h : a < D.min' hn := by
    have hm := D.min'_mem hn
    rcases Finset.mem_insert.mp hm with e | e
    · rw [e]
      exact lt_add_of_pos_right _ zero_lt_one
    · exact (Finset.mem_filter.mp e).2
  obtain ⟨b,hab,hb⟩ := exists_between h
  refine ⟨b,hab,clear_of_critical ?_⟩
  intro c hc hac
  exact hb.trans_le (D.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc,hac⟩)))

private lemma left_clear (G : Fin d → Finset ℝ) (b : ℝ≥0) :
    ∃ a ∈ critical G, a ≤ b ∧ ∀ i, Clear (G i) a b := by
  let D := (critical G).filter (· ≤ b)
  have hn : D.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, zero_le⟩⟩
  have hm := Finset.mem_filter.mp (D.max'_mem hn)
  refine ⟨D.max' hn, hm.1, hm.2, clear_of_critical ?_⟩
  intro c hc hac
  exact lt_of_not_ge fun h => hac.not_ge (D.le_max' _ (Finset.mem_filter.mpr ⟨hc,h⟩))

/-- Finite-grid comparisons are closed at their infimum. -/
theorem W_iff_le (gx : AxisGridded X G) (gy : AxisGridded Y G) :
    W X Y a ↔ dW X Y ≤ a := by
  refine ⟨W.bound, fun h => ?_⟩
  obtain ⟨b,hab,s⟩ := right_clear G a
  exact W.transfer gx gy hab.le s (W.of_lt (h.trans_lt (ENNReal.coe_lt_coe.mpr hab)))

/-- Every finite distance is attained at a candidate, including distance zero. -/
theorem dW_critical (gx : AxisGridded X G) (gy : AxisGridded Y G) (h : dW X Y ≠ ⊤) :
    ∃ a ∈ critical G, dW X Y = a ∧ W X Y a := by
  have e := ENNReal.coe_toNNReal h
  have w : W X Y (dW X Y).toNNReal := (W_iff_le gx gy).mpr e.ge
  obtain ⟨a,ha,hle,s⟩ := left_clear G (dW X Y).toNNReal
  have hw := W.transfer gx gy hle s w
  exact ⟨a,ha,le_antisymm hw.bound ((ENNReal.coe_le_coe.mpr hle).trans_eq e),hw⟩

/-- The entire infimum reduces to the explicit finite set, including the
case when no delay succeeds. -/
theorem dW_finite_test (gx : AxisGridded X G) (gy : AxisGridded Y G) :
    dW X Y = ⨅ a ∈ critical G, ⨅ _ : W X Y a, (a : ℝ≥0∞) := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun h => h.bound
  · refine le_iInf fun b => le_iInf fun h => ?_
    obtain ⟨a,ha,hle,s⟩ := left_clear G b
    exact iInf_le_of_le a (iInf_le_of_le ha
      (iInf_le_of_le (W.transfer gx gy hle s h) (ENNReal.coe_le_coe.mpr hle)))

end Critical


section QuiverReduction

variable {G H : Fin d → Finset ℝ}

lemma Window.merge_grow (U V : Window d) (t : ℝ≥0) :
    Window.merge (U.grow t) (V.grow t) = (Window.merge U V).grow t := by
  apply Window.ext
  · funext i
    change max (U.lo i - t) (V.lo i - t) = max (U.lo i) (V.lo i) - t
    rcases le_total (U.lo i) (V.lo i) with h | h
    · rw [max_eq_right h, max_eq_right (sub_le_sub_right h _)]
    · rw [max_eq_left h, max_eq_left (sub_le_sub_right h _)]
  · funext i
    change max (U.hi i + t) (V.hi i + t) = max (U.hi i) (V.hi i) + t
    rcases le_total (U.hi i) (V.hi i) with h | h
    · rw [max_eq_right h, max_eq_right (add_le_add_left h _)]
    · rw [max_eq_left h, max_eq_left (add_le_add_left h _)]

namespace Cells

open Window

lemma trans (c : Cells G U V) (k : Cells G V L) : Cells G U L :=
  ⟨fun i u h => (c.lo i u h).trans (k.lo i u h),
    fun i u h => (c.hi i u h).trans (k.hi i u h)⟩

lemma equiv_comp (c : Cells G U V) (k : Cells G V L) (gx : AxisGridded X G)
    (x : X.image U) : k.equiv gx (c.equiv gx x) = (c.trans k).equiv gx x := by
  let d := c.trans k.merge_left
  have hl := c.natural d gx le_rfl (le_merge_left V L) x
  have hr := (c.trans k).natural d gx le_rfl (le_merge_right V L) x
  rw [X.transport_id] at hl hr
  apply (k.merge_right.isoLE gx (le_merge_right V L)).injective
  change X.transport (le_merge_right V L) _ = X.transport (le_merge_right V L) _
  rw [k.equiv_spec, ← hl, hr]

lemma equiv_of_le (c : Cells G U V) (gx : AxisGridded X G) (h : U ≤ V) (x : X.image U) :
    c.equiv gx x = X.transport h x := by
  apply (c.merge_right.isoLE gx (le_merge_right U V)).injective
  change X.transport (le_merge_right U V) _ = X.transport (le_merge_right U V) _
  rw [c.equiv_spec, X.transport_comp]

/-- Any two actual arrows realizing the same source and target records
give the same linear map when expressed in common representative spaces. -/
lemma transport_independent {A B U' V' : Window d} (gx : AxisGridded X G)
    (c : Cells G A U) (c' : Cells G A U') (k : Cells G B V) (k' : Cells G B V')
    (h : U ≤ V) (h' : U' ≤ V') (x : X.image A) :
    (k.equiv gx).symm (X.transport h (c.equiv gx x)) =
    (k'.equiv gx).symm (X.transport h' (c'.equiv gx x)) := by
  let l := c.symm.trans c'
  let r := k.symm.trans k'
  apply (k'.equiv gx).injective
  rw [LinearEquiv.apply_symm_apply, ← k.equiv_comp r gx,
    LinearEquiv.apply_symm_apply, l.natural r gx h h', c.equiv_comp l gx]

end Cells


namespace Records

/-- A grade is encoded using one cut count per coordinate. -/
abbrev Address (G : Fin d → Finset ℝ) := ∀ i, Fin ((G i).card+1)
abbrev WindowAddress (G : Fin d → Finset ℝ) := Address G × Address G

def gridSize (G : Fin d → Finset ℝ) := ∏ i, ((G i).card+1)

def address (G : Fin d → Finset ℝ) (p : Grade d) : Address G :=
  fun i => ⟨((G i).filter (· ≤ p i)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

def record (G : Fin d → Finset ℝ) (U : Window d) : WindowAddress G :=
  (address G U.lo, address G U.hi)

private lemma address_cells (h : address G p = address G q) :
    ∀ i, ∀ c ∈ G i, c ≤ p i ↔ c ≤ q i := by
  intro i c hc
  have e : ((G i).filter (· ≤ p i)).card = ((G i).filter (· ≤ q i)).card :=
    congrArg Fin.val (congrFun h i)
  have eq : (G i).filter (· ≤ p i) = (G i).filter (· ≤ q i) := by
    rcases le_total (p i) (q i) with k | k
    · exact Finset.eq_of_subset_of_card_le (Finset.monotone_filter_right _ (fun _ _ h => h.trans k)) e.ge
    · exact (Finset.eq_of_subset_of_card_le
        (Finset.monotone_filter_right _ (fun _ _ h => h.trans k)) e.le).symm
  have := congrArg (fun S : Finset ℝ => c ∈ S) eq
  simpa [hc] using this

lemma record_cells (h : record G U = record G V) : Cells G U V :=
  ⟨address_cells (congrArg Prod.fst h),address_cells (congrArg Prod.snd h)⟩

abbrev RankRecords (G H : Fin d → Finset ℝ) (t : ℝ≥0) :=
  Set.range (fun U => (record G U, record H (U.grow t)))

def rankRep (r : RankRecords G H t) : Window d := Classical.choose r.property

lemma rankRep_spec (r : RankRecords G H t) :
    (record G (rankRep r), record H ((rankRep r).grow t)) = r.val :=
  Classical.choose_spec r.property

/-- One rank inequality per feasible record of an inner and outer window. -/
def RankTest (G H : Fin d → Finset ℝ) (X Y : Diagram K d) (t : ℝ≥0) : Prop :=
  ∀ r : RankRecords G H t, Y.rank ((rankRep r).grow t) ≤ X.rank (rankRep r)

lemma rank_test_iff (gx : AxisGridded X G) (gy : AxisGridded Y H) :
    RankTest G H X Y t ↔ ∀ U, Y.rank (U.grow t) ≤ X.rank U := by
  refine ⟨fun h U => ?_, fun h r => h _⟩
  let r : RankRecords G H t := ⟨(record G U, record H (U.grow t)), U, rfl⟩
  have l : Cells G (rankRep r) U := record_cells (congrArg Prod.fst (rankRep_spec r))
  have k : Cells H ((rankRep r).grow t) (U.grow t) :=
    record_cells (congrArg Prod.snd (rankRep_spec r))
  rw [← l.rank gx, ← k.rank gy]
  exact h r

lemma ranks_iff (gx : AxisGridded X G) (gy : AxisGridded Y H) :
    Ranks X Y t ↔ RankTest G H X Y t ∧ RankTest H G Y X t := by
  rw [rank_test_iff gx gy, rank_test_iff gy gx]
  exact ⟨fun h => ⟨h.right,h.left⟩, fun h => ⟨h.1,h.2⟩⟩

/-- The orientation bit is retained. Coincident orientations at zero are
identified automatically. -/
def orientation (P : Tight X Y t) : Bool := by
  classical
  exact decide (P.right = P.left.grow t)

def key (G H : Fin d → Finset ℝ) (P : Tight X Y t) :
    Bool × WindowAddress G × WindowAddress H :=
  (orientation P, record G P.left, record H P.right)

abbrev Vertex (G H : Fin d → Finset ℝ) (X Y : Diagram K d) (t : ℝ≥0) :=
  Set.range (key (X := X) (Y := Y) (t := t) G H)

theorem vertex_count (G H : Fin d → Finset ℝ) (X Y : Diagram K d) (t : ℝ≥0) :
    Nat.card (Vertex G H X Y t) ≤ 2 * (gridSize G)^2 * (gridSize H)^2 := by
  classical
  letI := Fintype.ofFinite (Vertex G H X Y t)
  rw [Nat.card_eq_fintype_card]
  have k := Fintype.card_le_of_injective (fun v : Vertex G H X Y t => v.val)
    Subtype.val_injective
  simpa [WindowAddress, Address, gridSize, pow_two, mul_assoc] using k

def label (G H : Fin d → Finset ℝ) (P : Tight X Y t) : Vertex G H X Y t :=
  ⟨key G H P,P,rfl⟩

def rep (A : Vertex G H X Y t) : Tight X Y t := Classical.choose A.property

lemma rep_spec (A : Vertex G H X Y t) : key G H (rep A) = A.val :=
  Classical.choose_spec A.property

variable {P Q : Tight X Y t} {A B : Vertex G H X Y t}

lemma left_cells (h : key G H P = key G H Q) : Cells G P.left Q.left :=
  record_cells (congrArg (fun a => a.2.1) h)

lemma right_cells (h : key G H P = key G H Q) : Cells H P.right Q.right :=
  record_cells (congrArg (fun a => a.2.2) h)

lemma merge_aligned (h : key G H P = key G H Q) :
    Window.Aligned t (Window.merge P.left Q.left) (Window.merge P.right Q.right) := by
  classical
  have k : orientation P = orientation Q := congrArg Prod.fst h
  unfold orientation at k
  by_cases hp : P.right = P.left.grow t
  · have hq : Q.right = Q.left.grow t := by simpa [hp] using k.symm
    exact Or.inl (by rw [hp,hq,Window.merge_grow])
  · have hq : Q.right ≠ Q.left.grow t := by simpa [hp] using k.symm
    exact Or.inr (by rw [P.aligned.resolve_left hp, Q.aligned.resolve_left hq, Window.merge_grow])


/-- Equal records of the same orientation have a common tight upper bound
in their record, so a full natural isomorphism respects change of representative. -/
lemma within_record (gx : AxisGridded X G) (gy : AxisGridded Y H)
    (e : ImageIso X Y t) (h : key G H P = key G H Q) (x : X.image P.left) :
    e.app Q ((left_cells h).equiv gx x) = (right_cells h).equiv gy (e.app P x) := by
  let l := left_cells h
  let k := right_cells h
  have he := (l.merge_left.rank gx).symm.trans (P.equal.trans (k.merge_left.rank gy))
  let R : Tight X Y t := ⟨_,_,merge_aligned h,he⟩
  have m : P ≤ R := ⟨Window.le_merge_left _ _,Window.le_merge_left _ _⟩
  have n : Q ≤ R := ⟨Window.le_merge_right _ _,Window.le_merge_right _ _⟩
  have hl : X.transport n.1 (l.equiv gx x) = X.transport m.1 x := l.equiv_spec gx x
  have hk : Y.transport n.2 (k.equiv gy (e.app P x)) = Y.transport m.2 (e.app P x) :=
    k.equiv_spec gy _
  apply (k.merge_right.isoLE gy (Window.le_merge_right _ _)).injective
  change Y.transport n.2 (e.app Q (l.equiv gx x)) = Y.transport n.2 (k.equiv gy (e.app P x))
  rw [← e.natural n, hl, e.natural m, hk]

/-- A realization of the edge from A to B in the original infinite poset. -/
structure Realization (A B : Vertex G H X Y t) where
  src : Tight X Y t
  tgt : Tight X Y t
  start : key G H src = A.val
  stop : key G H tgt = B.val
  le : src ≤ tgt

def Edge (A B : Vertex G H X Y t) : Prop := Nonempty (Realization A B)

namespace Realization

variable (r : Realization A B)

lemma src_key : key G H (rep A) = key G H r.src := (rep_spec A).trans r.start.symm
lemma tgt_key : key G H (rep B) = key G H r.tgt := (rep_spec B).trans r.stop.symm

/-- The edge maps in the two finite representations act on the actual
image spaces of the chosen representatives. -/
def mapX (gx : AxisGridded X G) : X.image (rep A).left →ₗ[K] X.image (rep B).left :=
  ((left_cells r.tgt_key).equiv gx).symm.toLinearMap.comp
    ((X.transport r.le.1).comp ((left_cells r.src_key).equiv gx).toLinearMap)

def mapY (gy : AxisGridded Y H) : Y.image (rep A).right →ₗ[K] Y.image (rep B).right :=
  ((right_cells r.tgt_key).equiv gy).symm.toLinearMap.comp
    ((Y.transport r.le.2).comp ((right_cells r.src_key).equiv gy).toLinearMap)

lemma mapX_independent (r' : Realization A B) (gx : AxisGridded X G) :
    r.mapX gx = r'.mapX gx := by
  apply LinearMap.ext
  intro x
  exact Cells.transport_independent gx (left_cells r.src_key) (left_cells r'.src_key)
    (left_cells r.tgt_key) (left_cells r'.tgt_key) r.le.1 r'.le.1 x

lemma mapY_independent (r' : Realization A B) (gy : AxisGridded Y H) :
    r.mapY gy = r'.mapY gy := by
  apply LinearMap.ext
  intro y
  exact Cells.transport_independent gy (right_cells r.src_key) (right_cells r'.src_key)
    (right_cells r.tgt_key) (right_cells r'.tgt_key) r.le.2 r'.le.2 y

lemma commute (gx : AxisGridded X G) (gy : AxisGridded Y H) (e : ImageIso X Y t)
    (x : X.image (rep A).left) :
    e.app (rep B) (r.mapX gx x) = r.mapY gy (e.app (rep A) x) := by
  apply ((right_cells r.tgt_key).equiv gy).injective
  rw [← within_record gx gy e r.tgt_key]
  simp only [mapX, mapY, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, e.natural r.le, within_record gx gy e r.src_key]

end Realization

/-- One family of invertible vertex maps commuting with one arrow for
each feasible ordered pair of records. -/
def QuiverIso (gx : AxisGridded X G) (gy : AxisGridded Y H) (t : ℝ≥0) : Prop :=
  ∃ e : ∀ A : Vertex G H X Y t, X.image (rep A).left ≃ₗ[K] Y.image (rep A).right,
    ∀ {A B : Vertex G H X Y t} (h : Edge A B) (x : X.image (rep A).left),
      e B ((Classical.choice h).mapX gx x) = (Classical.choice h).mapY gy (e A x)

theorem to_quiver (gx : AxisGridded X G) (gy : AxisGridded Y H) (e : ImageIso X Y t) :
    QuiverIso gx gy t :=
  ⟨fun A => e.app (rep A), fun {_ _} h x => (Classical.choice h).commute gx gy e x⟩


theorem from_quiver (gx : AxisGridded X G) (gy : AxisGridded Y H) (h : QuiverIso gx gy t) :
    Nonempty (ImageIso X Y t) := by
  obtain ⟨e,he⟩ := h
  have natural {A B : Vertex G H X Y t} (r : Realization A B) (x : X.image (rep A).left) :
      e B (r.mapX gx x) = r.mapY gy (e A x) := by
    have h : Edge A B := ⟨r⟩
    rw [r.mapX_independent (Classical.choice h), r.mapY_independent (Classical.choice h)]
    exact he h x
  let f := label (X := X) (Y := Y) (t := t) G H
  have key_eq (P : Tight X Y t) : key G H (rep (f P)) = key G H P := rep_spec _
  let l := fun P => (left_cells (key_eq P)).equiv gx
  let k := fun P => (right_cells (key_eq P)).equiv gy
  refine ⟨⟨fun P => ((l P).symm.trans (e (f P))).trans (k P), ?_⟩⟩
  intro P Q hpq x
  let r : Realization (f P) (f Q) := ⟨P,Q,rfl,rfl,hpq⟩
  have H := natural r ((l P).symm x)
  change e (f Q) ((l Q).symm (X.transport hpq.1 (l P ((l P).symm x)))) =
    (k Q).symm (Y.transport hpq.2 (k P (e (f P) ((l P).symm x)))) at H
  rw [LinearEquiv.apply_symm_apply] at H
  exact (k Q).eq_symm_apply.mp H

theorem quiver_iff (gx : AxisGridded X G) (gy : AxisGridded Y H) :
    Nonempty (ImageIso X Y t) ↔ QuiverIso gx gy t :=
  ⟨fun h => h.elim (to_quiver gx gy), from_quiver gx gy⟩

/-- Finite predicate at a fixed delay. This is a mathematical reduction,
with classical choices of representatives, not a matrix algorithm. -/
def Test (gx : AxisGridded X G) (gy : AxisGridded Y H) (t : ℝ≥0) : Prop :=
  RankTest G H X Y t ∧ RankTest H G Y X t ∧ QuiverIso gx gy t

theorem test_iff (gx : AxisGridded X G) (gy : AxisGridded Y H) :
    Test gx gy t ↔ W X Y t := by
  rw [Test, ← quiver_iff gx gy, ← and_assoc, ← ranks_iff gx gy]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.toRanks,h.iso⟩⟩

theorem finite_test (gx : AxisGridded X G) (gy : AxisGridded Y H) :
    dW X Y = ⨅ t ∈ critical (fun i => G i ∪ H i), ⨅ _ : Test gx gy t, (t : ℝ≥0∞) := by
  let J := fun i => G i ∪ H i
  have hx : AxisGridded X J := fun k h => gx k
    (fun i c hc => h i c (Finset.mem_union_left _ hc))
  have hy : AxisGridded Y J := fun k h => gy k
    (fun i c hc => h i c (Finset.mem_union_right _ hc))
  simp_rw [test_iff gx gy]
  exact dW_finite_test hx hy

end Records

end QuiverReduction


section MonotoneRanks

variable {s : ℕ}

/-- The largest odd integer at most s, with value one for s=0. -/
def oddFactor (s : ℕ) := 2*((s-1)/2)+1

def InjectiveMaps (X : Diagram K d) : Prop :=
  ∀ {p q : Grade d} (h : p ≤ q), Function.Injective (X.map h)

def SurjectiveMaps (X : Diagram K d) : Prop :=
  ∀ {p q : Grade d} (h : p ≤ q), Function.Surjective (X.map h)

private def point (p : Grade d) : Window d := ⟨p,p,le_rfl⟩

def Diagram.dim (X : Diagram K d) (p : Grade d) := Module.finrank K (X.obj p)

lemma InjectiveMaps.rank_eq (h : InjectiveMaps X) (U : Window d) :
    X.rank U = X.dim U.lo := LinearMap.finrank_range_of_inj (h U.valid)

lemma SurjectiveMaps.rank_eq (h : SurjectiveMaps X) (U : Window d) :
    X.rank U = X.dim U.hi := by
  unfold Diagram.rank Diagram.image Diagram.dim
  rw [LinearMap.range_eq_top.mpr (h U.valid),finrank_top]

@[simp] lemma down_up (p : Grade d) (t : ℝ≥0) : down (up p t) t = p := by
  ext; simp [up,down]

lemma Ranks.dim_up (h : Ranks X Y t) (hx : InjectiveMaps X) (hy : InjectiveMaps Y)
    (p : Grade d) : X.dim p ≤ Y.dim (up p t) := by
  have k := h.left (point (up p t))
  rw [hx.rank_eq,hy.rank_eq] at k
  simpa only [point,Window.grow,down_up] using k

lemma Ranks.dim_down (h : Ranks X Y t) (hx : SurjectiveMaps X) (hy : SurjectiveMaps Y)
    (p : Grade d) : X.dim p ≤ Y.dim (down p t) := by
  have k := h.left (point (down p t))
  rw [hx.rank_eq,hy.rank_eq] at k
  simpa only [point,Window.grow,up_down] using k

lemma Ranks.symm (h : Ranks X Y t) : Ranks Y X t := ⟨h.left,h.right⟩

/-- The increase in alternating dimensions leaves at most s-f(0)
strict steps. The same count works forward for injections and backward
for surjections. -/
private lemma increasing_tie (A B : ℕ → ℕ)
    (ha : ∀ j, A j ≤ s) (hb : ∀ j, B j ≤ s)
    (ab : ∀ j, A j ≤ B (j+1)) (ba : ∀ j, B j ≤ A (j+1)) :
    ∃ j ≤ s - A 0,
      (j % 2 = 0 ∧ A j = B (j+1)) ∨ (j % 2 = 1 ∧ B j = A (j+1)) := by
  let f (j : ℕ) := if j % 2 = 0 then A j else B j
  have bound (j : ℕ) : f j ≤ s := by unfold f; split <;> first | exact ha _ | exact hb _
  by_contra! hn
  have step (j : ℕ) (hj : j ≤ s - A 0) : f j < f (j+1) := by
    have bad := hn j hj
    by_cases h : j % 2 = 0
    · have h' : (j+1)%2 ≠ 0 := by omega
      simp only [f,h,h',if_true,if_false]
      have := ab j
      omega
    · have h' : (j+1)%2 = 0 := by omega
      simp only [f,h,h',if_true,if_false]
      have := ba j
      omega
  have bnd : ∀ j ≤ s-A 0+1, A 0+j ≤ f j := by
    intro j
    induction j with
    | zero => intro; simp [f]
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := step j (by omega)
      omega
  have := bnd _ le_rfl
  have := bound (s-A 0+1)
  omega

private lemma up_index (p : Grade d) (t : ℝ≥0) {i j : ℕ} (h : i ≤ j) :
    up p (i*t) ≤ up p (j*t) :=
  fun _ => add_le_add_right (show ((i*t:ℝ≥0):ℝ) ≤ ↑(j*t:ℝ≥0) from
    (show (i:ℝ≥0)*t ≤ j*t from mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le)) _

private lemma down_index (p : Grade d) (t : ℝ≥0) {i j : ℕ} (h : i ≤ j) :
    down p (j*t) ≤ down p (i*t) :=
  fun _ => sub_le_sub_left (show ((i*t:ℝ≥0):ℝ) ≤ ↑(j*t:ℝ≥0) from
    (show (i:ℝ≥0)*t ≤ j*t from mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le)) _


private lemma rising (h : Ranks X Y t) (hx : InjectiveMaps X) (hy : InjectiveMaps Y)
    (hs : DimBound X s) (p : Grade d) :
    ∃ P : Tight X Y t, p ≤ P.left.lo ∧ p ≤ P.right.lo ∧
      (0 < X.dim p → P.right.lo ≤ up p (oddFactor s*t)) := by
  let z (j : ℕ) := up p (j*t)
  have step (j : ℕ) : z (j+1) = up (z j) t := by
    simp [z,up_add,Nat.cast_add,add_mul]
  have lo (j : ℕ) : ((point (z (j+1))).grow t).lo = z j := by
    change down (z (j+1)) t = _
    rw [step,down_up]
  have h₁ (j) : X.dim (z j) ≤ Y.dim (z (j+1)) := by
    rw [step]; exact h.dim_up hx hy _
  have h₂ (j) : Y.dim (z j) ≤ X.dim (z (j+1)) := by
    rw [step]; exact h.symm.dim_up hy hx _
  obtain ⟨j,hj,eq⟩ := increasing_tie (s := s) (fun j => X.dim (z j)) (fun j => Y.dim (z j))
    (fun _ => hs _) (fun j => (h₂ j).trans (hs _)) h₁ h₂
  have hz : z 0 = p := by simp [z]
  rw [hz] at hj
  rcases eq with ⟨par,eq⟩ | ⟨par,eq⟩
  · have he : X.rank ((point (z (j+1))).grow t) = Y.rank (point (z (j+1))) := by
      rw [hx.rank_eq,hy.rank_eq,lo]; exact eq
    refine ⟨⟨_,_,Or.inr rfl,he⟩,?_,le_up p _,?_⟩
    · change p ≤ ((point (z (j+1))).grow t).lo
      rw [lo]
      exact le_up _ _
    · intro hp
      exact up_index p t (show j+1 ≤ oddFactor s by unfold oddFactor; omega)
  · have he : X.rank (point (z (j+1))) = Y.rank ((point (z (j+1))).grow t) := by
      rw [hx.rank_eq,hy.rank_eq,lo]; exact eq.symm
    refine ⟨⟨_,_,Or.inl rfl,he⟩,le_up p _,?_,?_⟩
    · change p ≤ ((point (z (j+1))).grow t).lo
      rw [lo]
      exact le_up _ _
    · intro hp
      change ((point (z (j+1))).grow t).lo ≤ _
      rw [lo]
      exact up_index p t (show j ≤ oddFactor s by unfold oddFactor; omega)


private lemma falling (h : Ranks X Y t) (hx : SurjectiveMaps X) (hy : SurjectiveMaps Y)
    (hs : DimBound X s) (p : Grade d) :
    ∃ P : Tight X Y t, P.left.hi ≤ p ∧ P.right.hi ≤ p ∧
      (0 < X.dim p → down p (oddFactor s*t) ≤ P.right.hi) := by
  let z (j : ℕ) := down p (j*t)
  have step (j : ℕ) : z (j+1) = down (z j) t := by
    simp [z,down_add,Nat.cast_add,add_mul]
  have hi (j : ℕ) : ((point (z (j+1))).grow t).hi = z j := by
    change up (z (j+1)) t = _
    rw [step,up_down]
  have h₁ (j) : X.dim (z j) ≤ Y.dim (z (j+1)) := by
    rw [step]; exact h.dim_down hx hy _
  have h₂ (j) : Y.dim (z j) ≤ X.dim (z (j+1)) := by
    rw [step]; exact h.symm.dim_down hy hx _
  obtain ⟨j,hj,eq⟩ := increasing_tie (s := s) (fun j => X.dim (z j)) (fun j => Y.dim (z j))
    (fun _ => hs _) (fun j => (h₂ j).trans (hs _)) h₁ h₂
  have hz : z 0 = p := by simp [z]
  rw [hz] at hj
  rcases eq with ⟨par,eq⟩ | ⟨par,eq⟩
  · have he : X.rank ((point (z (j+1))).grow t) = Y.rank (point (z (j+1))) := by
      rw [hx.rank_eq,hy.rank_eq,hi]; exact eq
    refine ⟨⟨_,_,Or.inr rfl,he⟩,?_,down_le p _,?_⟩
    · change ((point (z (j+1))).grow t).hi ≤ p
      rw [hi]
      exact down_le _ _
    · intro hp
      exact down_index p t (show j+1 ≤ oddFactor s by unfold oddFactor; omega)
  · have he : X.rank (point (z (j+1))) = Y.rank ((point (z (j+1))).grow t) := by
      rw [hx.rank_eq,hy.rank_eq,hi]; exact eq.symm
    refine ⟨⟨_,_,Or.inl rfl,he⟩,down_le p _,?_,?_⟩
    · change ((point (z (j+1))).grow t).hi ≤ p
      rw [hi]
      exact down_le _ _
    · intro hp
      change _ ≤ ((point (z (j+1))).grow t).hi
      rw [hi]
      exact down_index p t (show j ≤ oddFactor s by unfold oddFactor; omega)


private def imageOfSource (hx : InjectiveMaps X) (U : Window d) :
    X.obj U.lo ≃ₗ[K] X.image U :=
  LinearEquiv.ofBijective (X.map U.valid).rangeRestrict
    ⟨fun _ _ h => hx U.valid (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict _⟩

private lemma from_source (hx : InjectiveMaps X) (h : U ≤ V) (l : U.lo ≤ p)
    (k : p ≤ V.lo) (y : X.image U) :
    X.enter k (X.map l ((imageOfSource hx U).symm y)) = X.transport h y := by
  obtain ⟨x,rfl⟩ := (imageOfSource hx U).surjective y
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  change X.map _ (X.map l x) = X.map h.2 (X.map U.valid x)
  rw [X.comp,X.comp]

private def High (e : ImageIso X Y t) (z : Grade d) (f : X.obj p →ₗ[K] Y.obj q) : Prop :=
  ∀ (Q : Tight X Y t), z ≤ Q.left.lo → z ≤ Q.right.lo →
    ∀ (hp : p ≤ Q.left.lo) (hq : q ≤ Q.right.lo) (x : X.obj p),
      Y.enter hq (f x) = e.app Q (X.enter hp x)

private lemma high_component (h : Ranks X Y t) (hx : InjectiveMaps X) (hy : InjectiveMaps Y)
    (hs : DimBound X s) (e : ImageIso X Y t) (p : Grade d) :
    ∃ z, ∃ f : X.obj p →ₗ[K] Y.obj (up p (oddFactor s*t)), High e z f := by
  by_cases hp : 0 < X.dim p
  · obtain ⟨P,l,_,k⟩ := rising h hx hy hs p
    let f := (Y.map (k hp)).comp (((imageOfSource hy P.right).symm.toLinearMap).comp
      ((e.app P).toLinearMap.comp (X.enter l)))
    refine ⟨P.left.hi ⊔ P.right.hi, f, ?_⟩
    intro Q m n a b x
    have u : P.left.hi ≤ Q.left.lo := le_sup_left.trans m
    have v : P.right.hi ≤ Q.right.lo := le_sup_right.trans n
    have pq : P ≤ Q := ⟨⟨P.left.valid.trans u, u.trans Q.left.valid⟩,
      ⟨P.right.valid.trans v,v.trans Q.right.valid⟩⟩
    have ex : X.enter a x = X.transport pq.1 (X.enter l x) := by
      apply Subtype.ext
      rw [X.enter_val,X.transport_val,X.enter_val,X.comp]
    change Y.enter b (Y.map (k hp) ((imageOfSource hy P.right).symm (e.app P (X.enter l x)))) = _
    rw [from_source hy pq.2,ex,e.natural pq]
  · have hz : Module.finrank K (X.obj p) = 0 := Nat.eq_zero_of_not_pos hp
    haveI : Subsingleton (X.obj p) := Module.finrank_zero_iff.mp hz
    refine ⟨p,0,?_⟩
    intro Q _ _ _ _ x
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero,map_zero]

private def HighFamily (e : ImageIso X Y t) {D : ℝ≥0} (z : Grade d → Grade d)
    (f : ∀ p, X.obj p →ₗ[K] Y.obj (up p D)) : Prop := ∀ p, High e (z p) (f p)

private lemma exists_above (h : Ranks X Y t) (hx : InjectiveMaps X) (hy : InjectiveMaps Y)
    (hs : DimBound X s) (p : Grade d) :
    ∃ P : Tight X Y t, p ≤ P.left.lo ∧ p ≤ P.right.lo := by
  obtain ⟨P,a,b,_⟩ := rising h hx hy hs p
  exact ⟨P,a,b⟩

private lemma enter_inj (hx : InjectiveMaps X) (h : p ≤ U.lo) :
    Function.Injective (X.enter h) :=
  fun _ _ he => hx (h.trans U.valid) (congrArg Subtype.val he)

private lemma enter_map (h : p ≤ q) (k : q ≤ U.lo) (x : X.obj p) :
    X.enter k (X.map h x) = X.enter (h.trans k) x := by
  apply Subtype.ext
  rw [X.enter_val,X.enter_val,X.comp]

private lemma high_shift (h : Ranks X Y t) (hx : InjectiveMaps X) (hy : InjectiveMaps Y)
    (hs : DimBound X s) (e : ImageIso X Y t) :
    ∃ z, ∃ f : Shift X Y (oddFactor s*t), HighFamily e z f.app := by
  choose z f hf using high_component h hx hy hs e
  refine ⟨z, ⟨f,?_⟩, hf⟩
  intro p q hpq x
  let D := oddFactor s*t
  obtain ⟨Q,l,r⟩ := exists_above h hx hy hs (z p ⊔ z q ⊔ up q D)
  have k : up q D ≤ Q.right.lo := le_sup_right.trans r
  have b : q ≤ Q.left.lo := (le_up _ _).trans (le_sup_right.trans l)
  have kl := sup_le_iff.mp (le_sup_left.trans l)
  have kr := sup_le_iff.mp (le_sup_left.trans r)
  apply enter_inj hy k
  rw [hf q Q kl.2 kr.2 b k, enter_map, enter_map,
    hf p Q kl.1 kr.1 (hpq.trans b) ((up_mono _ hpq).trans k)]

private lemma high_return (h : Ranks X Y t) (hx : InjectiveMaps X) (hy : InjectiveMaps Y)
    (hs : DimBound X s) {e : ImageIso X Y t} {z w : Grade d → Grade d}
    {f : Shift X Y b} {g : Shift Y X b} (hf : HighFamily e z f.app)
    (hg : HighFamily e.symm w g.app) : RoundTrip f g := by
  intro p x
  obtain ⟨Q,l,r⟩ := exists_above h hx hy hs (z p ⊔ w (up p b) ⊔ up (up p b) b)
  have k : up (up p b) b ≤ Q.left.lo := le_sup_right.trans l
  have m : up p b ≤ Q.right.lo := (le_up _ _).trans (le_sup_right.trans r)
  have kl := sup_le_iff.mp (le_sup_left.trans l)
  have kr := sup_le_iff.mp (le_sup_left.trans r)
  apply enter_inj hx k
  have H := hg (up p b) Q.flip kr.2 kl.2 m k (f.app p x)
  change X.enter k (g.app _ (f.app p x)) = (e.app Q).symm (Y.enter m (f.app p x)) at H
  rw [H, hf p Q kl.1 kr.1 (((le_up p b).trans (le_up _ b)).trans k) m,
    LinearEquiv.symm_apply_apply, enter_map]

/-- Injection case, directly on the fibres. Testing a proposed equality
in a common later tight image avoids constructing a colimit. -/
theorem W.of_injective (h : W X Y t) (hx : InjectiveMaps X) (hy : InjectiveMaps Y)
    (hs : DimBound X s) : Interleaved X Y (oddFactor s*t) := by
  have ht : DimBound Y s := fun p => (h.symm.toRanks.dim_up hy hx p).trans (hs _)
  obtain ⟨e⟩ := h.iso
  obtain ⟨z,f,hf⟩ := high_shift h.toRanks hx hy hs e
  obtain ⟨w,g,hg⟩ := high_shift h.symm.toRanks hy hx ht e.symm
  exact ⟨f,g,high_return h.toRanks hx hy hs hf hg,
    high_return h.symm.toRanks hy hx ht hg hf⟩


private def imageOfTarget (hx : SurjectiveMaps X) (U : Window d) :
    X.image U ≃ₗ[K] X.obj U.hi :=
  LinearEquiv.ofBijective (X.image U).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,hx U.valid x⟩,rfl⟩⟩

private lemma to_target (hx : SurjectiveMaps X) (h : U ≤ V) (l : U.hi ≤ p)
    (k : p ≤ V.hi) (x : X.image U) :
    (imageOfTarget hx V).symm (X.map k (X.map l x.val)) = X.transport h x := by
  apply (imageOfTarget hx V).injective
  rw [LinearEquiv.apply_symm_apply, X.comp]
  rfl

private def Low (e : ImageIso X Y t) (z : Grade d) (f : X.obj p →ₗ[K] Y.obj q) : Prop :=
  ∀ (Q : Tight X Y t), Q.left.hi ≤ z → Q.right.hi ≤ z →
    ∀ (hp : Q.left.hi ≤ p) (hq : Q.right.hi ≤ q) (x : X.image Q.left),
      f (X.map hp x.val) = Y.map hq (e.app Q x).val

private lemma low_component (h : Ranks X Y t) (hx : SurjectiveMaps X) (hy : SurjectiveMaps Y)
    (hs : DimBound Y s) (e : ImageIso X Y t) (p : Grade d) :
    ∃ z, ∃ f : X.obj p →ₗ[K] Y.obj (up p (oddFactor s*t)), Low e z f := by
  let q := up p (oddFactor s*t)
  by_cases hp : 0 < Y.dim q
  · obtain ⟨R,l,_,k⟩ := falling h.symm hy hx hs q
    let P := R.flip
    have d : p ≤ P.left.hi := by
      have H := k hp
      unfold q at H
      rw [down_up] at H
      exact H
    have b : P.right.hi ≤ q := l
    let f := ((Y.map b).domRestrict (Y.image P.right)).comp
      ((e.app P).toLinearMap.comp ((imageOfTarget hx P.left).symm.toLinearMap.comp (X.map d)))
    refine ⟨P.left.lo ⊓ P.right.lo, f, ?_⟩
    intro Q m n a c x
    have u : Q.left.hi ≤ P.left.lo := m.trans inf_le_left
    have v : Q.right.hi ≤ P.right.lo := n.trans inf_le_right
    have pq : Q ≤ P := ⟨⟨Q.left.valid.trans u, u.trans P.left.valid⟩,
      ⟨Q.right.valid.trans v,v.trans P.right.valid⟩⟩
    change Y.map b (e.app P ((imageOfTarget hx P.left).symm (X.map d (X.map a x.val)))).val = _
    rw [to_target hx pq.1 a d, e.natural pq,Y.transport_val,Y.comp]
  · have hz : Module.finrank K (Y.obj q) = 0 := Nat.eq_zero_of_not_pos hp
    haveI : Subsingleton (Y.obj q) := Module.finrank_zero_iff.mp hz
    refine ⟨p,0,?_⟩
    intro Q _ _ _ _ x
    exact Subsingleton.elim _ _

private def LowFamily (e : ImageIso X Y t) {D : ℝ≥0} (z : Grade d → Grade d)
    (f : ∀ p, X.obj p →ₗ[K] Y.obj (up p D)) : Prop := ∀ p, Low e (z p) (f p)

private lemma exists_below (h : Ranks X Y t) (hx : SurjectiveMaps X) (hy : SurjectiveMaps Y)
    (hs : DimBound X s) (p : Grade d) :
    ∃ P : Tight X Y t, P.left.hi ≤ p ∧ P.right.hi ≤ p := by
  obtain ⟨P,a,b,_⟩ := falling h hx hy hs p
  exact ⟨P,a,b⟩

private lemma from_image (hx : SurjectiveMaps X) (h : U.hi ≤ p) (x : X.obj p) :
    ∃ v : X.image U, X.map h v.val = x := by
  obtain ⟨v,hv⟩ := hx h x
  exact ⟨⟨v,hx U.valid v⟩,hv⟩

private lemma low_shift (h : Ranks X Y t) (hx : SurjectiveMaps X) (hy : SurjectiveMaps Y)
    (hs : DimBound X s) (ht : DimBound Y s) (e : ImageIso X Y t) :
    ∃ z, ∃ f : Shift X Y (oddFactor s*t), LowFamily e z f.app := by
  choose z f hf using low_component h hx hy ht e
  refine ⟨z, ⟨f,?_⟩, hf⟩
  intro p q hpq x
  let D := oddFactor s*t
  obtain ⟨Q,l,r⟩ := exists_below h hx hy hs (z p ⊓ z q ⊓ p)
  have k : Q.left.hi ≤ p := l.trans inf_le_right
  have b : Q.right.hi ≤ up p D := (r.trans inf_le_right).trans (le_up _ _)
  have kl := le_inf_iff.mp (l.trans inf_le_left)
  have kr := le_inf_iff.mp (r.trans inf_le_left)
  obtain ⟨v,rfl⟩ := from_image hx k x
  rw [X.comp,hf q Q kl.2 kr.2 (k.trans hpq) (b.trans (up_mono _ hpq)),
      hf p Q kl.1 kr.1 k b,Y.comp]

private lemma low_return (h : Ranks X Y t) (hx : SurjectiveMaps X) (hy : SurjectiveMaps Y)
    (hs : DimBound X s) {e : ImageIso X Y t} {z w : Grade d → Grade d}
    {f : Shift X Y b} {g : Shift Y X b} (hf : LowFamily e z f.app)
    (hg : LowFamily e.symm w g.app) : RoundTrip f g := by
  intro p x
  obtain ⟨Q,l,r⟩ := exists_below h hx hy hs (z p ⊓ w (up p b) ⊓ p)
  have k : Q.left.hi ≤ p := l.trans inf_le_right
  have m : Q.right.hi ≤ up p b := (r.trans inf_le_right).trans (le_up _ _)
  have kl := le_inf_iff.mp (l.trans inf_le_left)
  have kr := le_inf_iff.mp (r.trans inf_le_left)
  obtain ⟨v,rfl⟩ := from_image hx k x
  have b' : Q.left.hi ≤ up (up p b) b := (k.trans (le_up _ _)).trans (le_up _ _)
  have H := hg (up p b) Q.flip kr.2 kl.2 m b' (e.app Q v)
  change g.app _ (Y.map m (e.app Q v).val) =
    X.map b' ((e.app Q).symm (e.app Q v)).val at H
  rw [hf p Q kl.1 kr.1 k m, H, LinearEquiv.symm_apply_apply, X.comp]

/-- Surjection case, by lifting any input from a common earlier tight
image. No choice of dual spaces is needed. -/
theorem W.of_surjective (h : W X Y t) (hx : SurjectiveMaps X) (hy : SurjectiveMaps Y)
    (hs : DimBound X s) : Interleaved X Y (oddFactor s*t) := by
  have ht : DimBound Y s := fun p => (h.symm.toRanks.dim_down hy hx p).trans (hs _)
  obtain ⟨e⟩ := h.iso
  obtain ⟨z,f,hf⟩ := low_shift h.toRanks hx hy hs ht e
  obtain ⟨w,g,hg⟩ := low_shift h.symm.toRanks hy hx ht hs e.symm
  exact ⟨f,g,low_return h.toRanks hx hy hs hf hg,
    low_return h.symm.toRanks hy hx ht hg hf⟩

theorem dI_le_oddFactor (hs : DimBound X s)
    (mode : (InjectiveMaps X ∧ InjectiveMaps Y) ∨ (SurjectiveMaps X ∧ SurjectiveMaps Y)) :
    dI X Y ≤ oddFactor s * dW X Y := by
  have hpos : 0 < oddFactor s := by unfold oddFactor; omega
  have h₀ : (oddFactor s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hTop : (oddFactor s : ℝ≥0∞) ≠ ∞ := by simp
  rw [dW, ENNReal.mul_iInf_of_ne h₀ hTop]
  refine le_iInf fun t => ?_
  rw [ENNReal.mul_iInf_of_ne h₀ hTop]
  refine le_iInf fun h => ?_
  rcases mode with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simpa using (h.of_injective hx hy hs).bound
  · simpa using (h.of_surjective hx hy hs).bound

end MonotoneRanks


section Feasibility

namespace Records

/-- A half-open real interval given by all its lower and upper bounds.
Empty lists allow either unbounded end. -/
structure Band where
  lows : Finset ℝ
  highs : Finset ℝ

namespace Band

def Fits (B : Band) (x : ℝ) : Prop :=
  (∀ u ∈ B.lows, u ≤ x) ∧ (∀ v ∈ B.highs, x < v)

def merge (B C : Band) : Band := ⟨B.lows ∪ C.lows, B.highs ∪ C.highs⟩

lemma merge_fits (B C : Band) (x : ℝ) : (B.merge C).Fits x ↔ B.Fits x ∧ C.Fits x := by
  simp only [Fits,merge,Finset.mem_union]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨⟨fun u k => l u (Or.inl k),fun v k => h v (Or.inl k)⟩,
      ⟨fun u k => l u (Or.inr k),fun v k => h v (Or.inr k)⟩⟩
  · rintro ⟨⟨l,h⟩,⟨l',h'⟩⟩
    exact ⟨fun u k => k.elim (l u) (l' u),fun v k => k.elim (h v) (h' v)⟩

def Before (L U : Finset ℝ) : Prop := ∀ u ∈ L, ∀ v ∈ U, u < v

def BeforeGap (L U : Finset ℝ) (t : ℝ) : Prop := ∀ u ∈ L, ∀ v ∈ U, u + t < v

lemma choose (B : Band) (h : Before B.lows B.highs) : ∃ x, B.Fits x := by
  by_cases h₁ : B.lows.Nonempty
  · exact ⟨B.lows.max' h₁, fun u hu => B.lows.le_max' u hu, h _ (B.lows.max'_mem h₁)⟩
  · by_cases h₂ : B.highs.Nonempty
    · refine ⟨B.highs.min' h₂ - 1,fun u hu => (h₁ ⟨u,hu⟩).elim,?_⟩
      intro v hv
      linarith [B.highs.min'_le v hv]
    · exact ⟨0,fun u hu => (h₁ ⟨u,hu⟩).elim,fun v hv => (h₂ ⟨v,hv⟩).elim⟩

end Band

/-- Independent endpoint bands with the additional order x≤y. -/
structure Box where
  lower : Band
  upper : Band

namespace Box

open Band

def Fits (B : Box) (x y : ℝ) : Prop := B.lower.Fits x ∧ B.upper.Fits y ∧ x ≤ y

def Feasible (B : Box) : Prop :=
  Before B.lower.lows B.lower.highs ∧ Before B.upper.lows B.upper.highs ∧
    Before B.lower.lows B.upper.highs

def Link (B C : Box) (t : ℝ) : Prop :=
  BeforeGap B.lower.lows C.lower.highs t ∧ BeforeGap B.upper.lows C.upper.highs t ∧
    BeforeGap B.lower.lows C.upper.highs t

variable {B C : Box} {x y x' y' r : ℝ}

lemma Fits.feasible (h : B.Fits x y) : B.Feasible :=
  ⟨fun u hu v hv => (h.1.1 u hu).trans_lt (h.1.2 v hv),
   fun u hu v hv => (h.2.1.1 u hu).trans_lt (h.2.1.2 v hv),
   fun u hu v hv => ((h.1.1 u hu).trans h.2.2).trans_lt (h.2.1.2 v hv)⟩

lemma Feasible.realize (h : B.Feasible) : ∃ x y, B.Fits x y := by
  obtain ⟨x,lx,hx⟩ := Band.choose ⟨B.lower.lows, B.lower.highs ∪ B.upper.highs⟩
    (fun u hu v hv => (Finset.mem_union.mp hv).elim (h.1 u hu v) (h.2.2 u hu v))
  have hx' (v) (hv : v ∈ B.upper.highs) := hx v (Finset.mem_union_right _ hv)
  obtain ⟨y,ly,hy⟩ := Band.choose ⟨insert x B.upper.lows,B.upper.highs⟩ (by
    intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl | h'
    · exact hx' _ hv
    · exact h.2.1 _ h' _ hv)
  exact ⟨x,y,⟨lx,fun _ hv => hx _ (Finset.mem_union_left _ hv)⟩,
    ⟨fun _ hu => ly _ (Finset.mem_insert_of_mem hu),hy⟩,ly _ (Finset.mem_insert_self _ _)⟩

lemma Fits.link (h : B.Fits x y) (k : C.Fits x' y') (a : x + r ≤ x') (b : y + r ≤ y') :
    B.Link C r :=
  ⟨fun u hu v hv => ((add_le_add_left (h.1.1 u hu) _).trans a).trans_lt (k.1.2 v hv),
   fun u hu v hv => ((add_le_add_left (h.2.1.1 u hu) _).trans b).trans_lt (k.2.1.2 v hv),
   fun u hu v hv => ((add_le_add_left ((h.1.1 u hu).trans h.2.2) _).trans b).trans_lt
      (k.2.1.2 v hv)⟩

/-- Existence of a comparable pair is exactly a finite list of strict
lower-to-upper comparisons, with the same proof for infinite outer cells. -/
lemma Link.realize (h : B.Feasible) (k : C.Feasible) (l : B.Link C r) :
    ∃ x y x' y', B.Fits x y ∧ C.Fits x' y' ∧ x + r ≤ x' ∧ y + r ≤ y' := by
  let trim (L U : Band) : Band := ⟨L.lows,L.highs ∪ U.highs.image (· - r)⟩
  have before {D : Finset ℝ} {L U : Band} (a : Before D L.highs) (b : BeforeGap D U.highs r) :
      Before D (trim L U).highs := by
    intro u hu v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact a u hu v hv
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact lt_sub_iff_add_lt.mpr (b u hu w hw)
  let D : Box := ⟨trim B.lower C.lower,trim B.upper C.upper⟩
  have hd : D.Feasible := ⟨before h.1 l.1,before h.2.1 l.2.1,before h.2.2 l.2.2⟩
  obtain ⟨x,y,hx,hy,xy⟩ := hd.realize
  have back {x : ℝ} {L U : Band} (m : (trim L U).Fits x) :
      L.Fits x ∧ ∀ v ∈ U.highs, x + r < v := by
    refine ⟨⟨m.1, fun v hv => m.2 v (Finset.mem_union_left _ hv)⟩,?_⟩
    exact fun v hv => lt_sub_iff_add_lt.mp (m.2 _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v,hv,rfl⟩)))
  obtain ⟨hx,ux⟩ := back (L := B.lower) (U := C.lower) hx
  obtain ⟨hy,uy⟩ := back (L := B.upper) (U := C.upper) hy
  let E : Box :=
    ⟨⟨insert (x+r) C.lower.lows,C.lower.highs⟩,⟨insert (y+r) C.upper.lows,C.upper.highs⟩⟩
  have add {x : ℝ} {L U : Finset ℝ} (a : Before L U) (b : ∀ v ∈ U, x < v) :
      Before (insert x L) U := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact b
    · exact a _ hu
  have he : E.Feasible := ⟨add k.1 ux,add k.2.1 uy,
    add k.2.2 (fun v hv => (add_le_add_left xy r).trans_lt (uy v hv))⟩
  obtain ⟨x',y',hx',hy',xy'⟩ := he.realize
  exact ⟨x,y,x',y',⟨hx,hy,xy⟩,
    ⟨⟨fun _ hu => hx'.1 _ (Finset.mem_insert_of_mem hu),hx'.2⟩,
     ⟨fun _ hu => hy'.1 _ (Finset.mem_insert_of_mem hu),hy'.2⟩,xy'⟩,
    hx'.1 _ (Finset.mem_insert_self _ _),hy'.1 _ (Finset.mem_insert_self _ _)⟩

end Box


private def count (F : Finset ℝ) (x : ℝ) := (F.filter (· ≤ x)).card
private def initial (F : Finset ℝ) (n : ℕ) := F.filter (fun c => count F c ≤ n)

/-- Use the first n cuts as lower bounds and the rest as strict upper
bounds. This expression also handles n=0 and n equal to the total count. -/
def bounds (F : Finset ℝ) (n : ℕ) (r : ℝ) : Band :=
  ⟨(initial F n).image (· + r), (F \ initial F n).image (· + r)⟩

private lemma initial_count (F : Finset ℝ) (x : ℝ) :
    initial F (count F x) = F.filter (· ≤ x) := by
  ext c
  simp only [initial,count,Finset.mem_filter]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,le_of_not_gt ?_⟩
    intro k
    have e : F.filter (· ≤ x) = F.filter (· ≤ c) :=
      Finset.eq_of_subset_of_card_le (Finset.monotone_filter_right _ (fun _ _ s => s.trans k.le)) h
    have hc' : c ∈ F.filter (· ≤ x) := by rw [e]; exact Finset.mem_filter.mpr ⟨hc,le_rfl⟩
    exact k.not_ge (Finset.mem_filter.mp hc').2
  · rintro ⟨hc,h⟩
    exact ⟨hc,Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ k => k.trans h))⟩

private lemma bounds_iff (F : Finset ℝ) (n : ℕ) (x r : ℝ) :
    count F (x-r) = n ↔ (initial F n).card = n ∧ (bounds F n r).Fits x := by
  constructor
  · intro h
    subst n
    refine ⟨by rw [initial_count]; rfl,?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      rw [initial_count] at hu
      exact le_sub_iff_add_le.mp (Finset.mem_filter.mp hu).2
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hu
      rw [initial_count] at hn
      exact lt_of_not_ge fun h =>
        hn (Finset.mem_filter.mpr ⟨hm, le_sub_iff_add_le.mpr h⟩)
  · rintro ⟨e,l,h⟩
    have k : F.filter (· ≤ x-r) = initial F n := by
      ext c
      constructor
      · intro hc
        obtain ⟨u,v⟩ := Finset.mem_filter.mp hc
        by_contra hn
        exact (h (c+r) (Finset.mem_image.mpr ⟨c,Finset.mem_sdiff.mpr ⟨u,hn⟩,rfl⟩)).not_ge
          (le_sub_iff_add_le.mp v)
      · intro hc
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
          le_sub_iff_add_le.mpr (l (c+r) (Finset.mem_image.mpr ⟨c,hc,rfl⟩))⟩
    unfold count
    rwa [k]

variable {G H : Fin d → Finset ℝ}

/-- A validity check on cut counts, independent of all real variables. -/
def Valid (G : Fin d → Finset ℝ) (A : WindowAddress G) : Prop :=
  ∀ i, (initial (G i) (A.1 i).val).card = (A.1 i).val ∧
    (initial (G i) (A.2 i).val).card = (A.2 i).val

def bandLo (G : Fin d → Finset ℝ) (A : WindowAddress G) (a : ℝ≥0) (i : Fin d) :=
  bounds (G i) (A.1 i).val a

def bandHi (G : Fin d → Finset ℝ) (A : WindowAddress G) (a : ℝ≥0) (i : Fin d) :=
  bounds (G i) (A.2 i).val (-(a:ℝ))

private lemma record_fits (G : Fin d → Finset ℝ) (A : WindowAddress G) (U : Window d)
    (a : ℝ≥0) : record G (U.grow a) = A ↔ Valid G A ∧
    ∀ i, (bandLo G A a i).Fits (U.lo i) ∧ (bandHi G A a i).Fits (U.hi i) := by
  have lo (i) : (address G (U.grow a).lo i).val = (A.1 i).val ↔
      (initial (G i) (A.1 i).val).card = (A.1 i).val ∧ (bandLo G A a i).Fits (U.lo i) :=
    bounds_iff _ _ _ _
  have hi (i) : (address G (U.grow a).hi i).val = (A.2 i).val ↔
      (initial (G i) (A.2 i).val).card = (A.2 i).val ∧ (bandHi G A a i).Fits (U.hi i) := by
    have k := bounds_iff (G i) (A.2 i).val (U.hi i) (-(a:ℝ))
    rw [sub_neg_eq_add] at k
    exact k
  constructor
  · intro e
    have l (i) := (lo i).mp (congrArg Fin.val (congrFun (congrArg Prod.fst e) i))
    have u (i) := (hi i).mp (congrArg Fin.val (congrFun (congrArg Prod.snd e) i))
    exact ⟨fun i => ⟨(l i).1,(u i).1⟩,fun i => ⟨(l i).2,(u i).2⟩⟩
  · rintro ⟨v,h⟩
    apply Prod.ext
    · exact funext fun i => Fin.ext ((lo i).mpr ⟨(v i).1,(h i).1⟩)
    · exact funext fun i => Fin.ext ((hi i).mpr ⟨(v i).2,(h i).2⟩)

/-- A pair of window addresses, specified from an inner interval and
independent expansions a,b on the two layers. -/
def box (G H : Fin d → Finset ℝ) (A : WindowAddress G) (B : WindowAddress H)
    (a b : ℝ≥0) (i : Fin d) : Box :=
  ⟨(bandLo G A a i).merge (bandLo H B b i), (bandHi G A a i).merge (bandHi H B b i)⟩

lemma box_iff (G H : Fin d → Finset ℝ) (A : WindowAddress G) (B : WindowAddress H)
    (a b : ℝ≥0) (U : Window d) :
    (record G (U.grow a) = A ∧ record H (U.grow b) = B) ↔
    Valid G A ∧ Valid H B ∧ ∀ i, (box G H A B a b i).Fits (U.lo i) (U.hi i) := by
  rw [record_fits,record_fits]
  simp only [Box.Fits,box,Band.merge_fits]
  constructor
  · rintro ⟨⟨va,ha⟩,⟨vb,hb⟩⟩
    exact ⟨va,vb,fun i => ⟨⟨(ha i).1,(hb i).1⟩,⟨(ha i).2,(hb i).2⟩,U.valid i⟩⟩
  · rintro ⟨va,vb,h⟩
    exact ⟨⟨va,fun i => ⟨(h i).1.1,(h i).2.1.1⟩⟩,
      ⟨vb,fun i => ⟨(h i).1.2,(h i).2.1.2⟩⟩⟩

theorem feasible_iff (G H : Fin d → Finset ℝ) (A : WindowAddress G) (B : WindowAddress H)
    (a b : ℝ≥0) :
    (∃ U : Window d, record G (U.grow a) = A ∧ record H (U.grow b) = B) ↔
    Valid G A ∧ Valid H B ∧ ∀ i, (box G H A B a b i).Feasible := by
  constructor
  · rintro ⟨U,h⟩
    obtain ⟨v,w,k⟩ := (box_iff _ _ _ _ _ _ U).mp h
    exact ⟨v,w,fun i => (k i).feasible⟩
  · rintro ⟨v,w,k⟩
    choose x y h using fun i => (k i).realize
    let U : Window d := ⟨x,y,fun i => (h i).2.2⟩
    exact ⟨U,(box_iff _ _ _ _ _ _ U).mpr ⟨v,w,h⟩⟩


variable {P Q : Tight X Y t} {A B : Vertex G H X Y t}

/-- leftShift and rightShift give the expansion radii of the left and right windows. -/
def leftShift (e : Bool) (t : ℝ≥0) : ℝ≥0 := if e then 0 else t
def rightShift (e : Bool) (t : ℝ≥0) : ℝ≥0 := if e then t else 0
def delay (e f : Bool) (t : ℝ≥0) : ℝ≥0 := if e = f then 0 else t

def core (P : Tight X Y t) : Window d := if orientation P then P.left else P.right

lemma orient_true (P : Tight X Y t) : orientation P = true ↔ P.right = P.left.grow t := by
  classical
  simp [orientation]

lemma orient_false (P : Tight X Y t) : orientation P = false ↔ P.right ≠ P.left.grow t := by
  classical
  simp [orientation]

lemma endpoints (P : Tight X Y t) :
    (core P).grow (leftShift (orientation P) t) = P.left ∧
    (core P).grow (rightShift (orientation P) t) = P.right := by
  cases h : orientation P with
  | true => simp [leftShift,rightShift,core,h, (orient_true P).mp h]
  | false => simp [leftShift,rightShift,core,h, P.aligned.resolve_left ((orient_false P).mp h)]

private lemma order_form (e f : Bool) (t : ℝ≥0) (U V : Window d) :
    (U.grow (leftShift e t) ≤ V.grow (leftShift f t) ∧ U.grow (rightShift e t) ≤ V.grow (rightShift f t)) ↔
    up U.lo (delay e f t) ≤ V.lo ∧ up U.hi (delay e f t) ≤ V.hi := by
  cases e <;> cases f <;> simp only [leftShift,rightShift,delay, Bool.false_eq_true, Bool.true_eq_false,
    if_false, if_true, Window.grow_zero, up_zero]
  · exact ⟨fun h => h.2,fun h => ⟨Window.grow_mono _ h,h⟩⟩
  · exact and_comm.trans (Projection.mixed_iff (U := U) (V := V) (a := t))
  · exact Projection.mixed_iff (U := U) (V := V) (a := t)
  · exact ⟨fun h => h.1,fun h => ⟨h,Window.grow_mono _ h⟩⟩

lemma order_iff (P Q : Tight X Y t) :
    P ≤ Q ↔ up (core P).lo (delay (orientation P) (orientation Q) t) ≤ (core Q).lo ∧
      up (core P).hi (delay (orientation P) (orientation Q) t) ≤ (core Q).hi := by
  rw [← order_form, (endpoints P).1, (endpoints P).2, (endpoints Q).1, (endpoints Q).2]
  exact Tight.le_iff

def boxOf (G H : Fin d → Finset ℝ) (t : ℝ≥0)
    (v : Bool × WindowAddress G × WindowAddress H) (i : Fin d) : Box :=
  box G H v.2.1 v.2.2 (leftShift v.1 t) (rightShift v.1 t) i

lemma core_fits (P : Tight X Y t) (h : key G H P = A.val) :
    Valid G A.val.2.1 ∧ Valid H A.val.2.2 ∧
    ∀ i, (boxOf G H t A.val i).Fits ((core P).lo i) ((core P).hi i) := by
  rw [← h]
  apply (box_iff G H _ _ (leftShift (orientation P) t) (rightShift (orientation P) t) (core P)).mp
  rw [(endpoints P).1, (endpoints P).2]
  exact ⟨rfl,rfl⟩

private lemma double_grow {U : Window d} (h : U = (U.grow t).grow t) (V : Window d) :
    V = (V.grow t).grow t := by
  apply Window.ext <;> funext i <;>
    have e := congrArg (fun W : Window d => W.hi i) h <;>
    simp only [Window.grow,up,down] at e ⊢ <;> linarith

/-- Any realization of an actual record gives a tight pair of the
prescribed orientation, including in dimension zero and at delay zero. -/
private lemma realize_core (gx : AxisGridded X G) (gy : AxisGridded Y H)
    (A : Vertex G H X Y t) (U : Window d)
    (h : ∀ i, (boxOf G H t A.val i).Fits (U.lo i) (U.hi i)) :
    ∃ P : Tight X Y t, key G H P = A.val ∧ core P = U := by
  obtain ⟨v,w,_⟩ := core_fits (rep A) (rep_spec A)
  obtain ⟨l,r⟩ := (box_iff G H A.val.2.1 A.val.2.2 (leftShift A.val.1 t) (rightShift A.val.1 t) U).mpr ⟨v,w,h⟩
  have k := rep_spec A
  have l' : record G (rep A).left = A.val.2.1 := congrArg (fun z => z.2.1) k
  have r' : record H (rep A).right = A.val.2.2 := congrArg (fun z => z.2.2) k
  have he := ((record_cells (l.trans l'.symm)).rank gx).trans
    ((rep A).equal.trans ((record_cells (r.trans r'.symm)).rank gy).symm)
  have ha : Window.Aligned t (U.grow (leftShift A.val.1 t)) (U.grow (rightShift A.val.1 t)) := by
    cases A.val.1 <;> simp [Window.Aligned,leftShift,rightShift]
  let P : Tight X Y t := ⟨_,_,ha,he⟩
  have hp : orientation P = A.val.1 := by
    cases e : A.val.1 with
    | true =>
      apply (orient_true P).mpr
      change U.grow (rightShift A.val.1 t) = (U.grow (leftShift A.val.1 t)).grow t
      simp [e,leftShift,rightShift]
    | false =>
      apply (orient_false P).mpr
      have m : orientation (rep A) = false := (congrArg Prod.fst k).trans e
      have n := (orient_false (rep A)).mp m
      change U.grow (rightShift A.val.1 t) ≠ (U.grow (leftShift A.val.1 t)).grow t
      simp only [e,leftShift,rightShift,Bool.false_eq_true,if_false,Window.grow_zero]
      intro bad
      apply n
      rw [(rep A).aligned.resolve_left n]
      exact double_grow bad _
  refine ⟨P,Prod.ext hp (Prod.ext l r),?_⟩
  unfold core
  rw [hp]
  change (if A.val.1 then U.grow (leftShift A.val.1 t) else U.grow (rightShift A.val.1 t)) = U
  cases A.val.1 <;> simp [leftShift,rightShift]


/-- Exact finite edge predicate. No witness windows are quantified on
the right-hand side and no endpoint truncation is used. -/
theorem edge_iff (gx : AxisGridded X G) (gy : AxisGridded Y H) (A B : Vertex G H X Y t) :
    Edge A B ↔ ∀ i, (boxOf G H t A.val i).Link (boxOf G H t B.val i)
      (delay A.val.1 B.val.1 t) := by
  constructor
  · rintro ⟨r⟩ i
    have m : orientation r.src = A.val.1 := congrArg Prod.fst r.start
    have n : orientation r.tgt = B.val.1 := congrArg Prod.fst r.stop
    have h := (order_iff r.src r.tgt).mp r.le
    rw [m,n] at h
    exact ((core_fits r.src r.start).2.2 i).link ((core_fits r.tgt r.stop).2.2 i)
      (h.1 i) (h.2 i)
  · intro h
    have ha := (core_fits (rep A) (rep_spec A)).2.2
    have hb := (core_fits (rep B) (rep_spec B)).2.2
    choose x y x' y' k using fun i => (h i).realize (ha i).feasible (hb i).feasible
    let U : Window d := ⟨x,y,fun i => (k i).1.2.2⟩
    let V : Window d := ⟨x',y',fun i => (k i).2.1.2.2⟩
    obtain ⟨P,p,hp⟩ := realize_core gx gy A U (fun i => (k i).1)
    obtain ⟨Q,q,hq⟩ := realize_core gx gy B V (fun i => (k i).2.1)
    have m : orientation P = A.val.1 := congrArg Prod.fst p
    have n : orientation Q = B.val.1 := congrArg Prod.fst q
    refine ⟨⟨P,Q,p,q,?_⟩⟩
    rw [order_iff,m,n,hp,hq]
    exact ⟨fun i => (k i).2.2.1,fun i => (k i).2.2.2⟩

end Records
end Feasibility


namespace Records

theorem rank_record_count (G H : Fin d → Finset ℝ) (t : ℝ≥0) :
    Nat.card (RankRecords G H t) ≤ (gridSize G)^2 * (gridSize H)^2 := by
  classical
  letI := Fintype.ofFinite (RankRecords G H t)
  rw [Nat.card_eq_fintype_card]
  have k := Fintype.card_le_of_injective (fun v : RankRecords G H t => v.val)
    Subtype.val_injective
  simpa [WindowAddress, Address, gridSize, pow_two, mul_assoc] using k

theorem critical_count (G : Fin d → Finset ℝ) :
    (critical G).card ≤ (∑ i, (G i).card^2 * 3) + 1 := by
  unfold critical
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_product,pow_two]
  exact le_rfl

theorem dim_bound {G : Fin d → Finset ℝ} (gx : AxisGridded X G) : ∃ s, DimBound X s := by
  classical
  let r (u : WindowAddress G) :=
    if h : ∃ U, record G U = u then X.rank (Classical.choose h) else 0
  refine ⟨∑ u, r u, ?_⟩
  intro p
  let P : Window d := ⟨p,p,le_rfl⟩
  have e : X.rank P = Module.finrank K (X.obj p) :=
    LinearMap.finrank_range_of_inj (f := X.map (le_refl p)) (by
      intro x y h
      rwa [X.ident,X.ident] at h)
  have bound : X.rank P = r (record G P) := by
    have m : ∃ U, record G U = record G P := ⟨P,rfl⟩
    dsimp only [r]
    rw [dif_pos m]
    exact ((record_cells (Classical.choose_spec m)).rank gx).symm
  rw [← e,bound]
  exact Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem finite_iff {G : Fin d → Finset ℝ} (gx : AxisGridded X G) (Y : Diagram K d) :
    dI X Y ≠ ⊤ ↔ dW X Y ≠ ⊤ := by
  obtain ⟨s,hs⟩ := dim_bound gx
  constructor
  · exact fun h => ne_of_lt ((dW_le_dI X Y).trans_lt (lt_top_iff_ne_top.mpr h))
  · intro h
    exact ne_of_lt ((dI_le_factor_dW hs Y).trans_lt (ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr h)))

end Records

#print axioms Window.Between.mono
#print axioms Ranks.interpolate
#print axioms W.trans
#print axioms W.mono
#print axioms RoundTrip.factor
#print axioms Interleaved.windows
#print axioms dW_self
#print axioms dW_comm
#print axioms dW_triangle
#print axioms dR_le_dW
#print axioms dW_le_dI
#print axioms Track.via_return
#print axioms Track.Fits.interleave
#print axioms W.adaptive
#print axioms W.interleave
#print axioms dI_adaptive
#print axioms dI_le_factor_dW
#print axioms dW_zero_iff_dI_zero
#print axioms W.congr
#print axioms dW_stable
#print axioms W_zero_iff
#print axioms W.small_iso
#print axioms dW_zero_iff_iso
#print axioms isoClass_eq_iff
#print axioms isoClass_edist
#print axioms componentMetric
#print axioms W.monotone_interleave
#print axioms W.local_three
#print axioms W.local_five
#print axioms dI_local_three
#print axioms dI_local_five
#print axioms Cells.natural
#print axioms Matches.lift_iso
#print axioms W.transfer
#print axioms W_iff_le
#print axioms dW_critical
#print axioms dW_finite_test
#print axioms Records.ranks_iff
#print axioms Records.vertex_count
#print axioms Records.within_record
#print axioms Records.Realization.mapX_independent
#print axioms Records.Realization.mapY_independent
#print axioms Records.quiver_iff
#print axioms Records.test_iff
#print axioms Records.finite_test
#print axioms W.of_injective
#print axioms W.of_surjective
#print axioms dI_le_oddFactor
#print axioms Records.Box.Link.realize
#print axioms Records.feasible_iff
#print axioms Records.order_iff
#print axioms Records.edge_iff
#print axioms Records.rank_record_count
#print axioms Records.critical_count
#print axioms Records.dim_bound
#print axioms Records.finite_iff
end PTG.TightWindows
