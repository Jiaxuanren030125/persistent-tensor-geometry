import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-!
# A compact family with uncountably many unit lattice samples

The family is indexed by all binary sequences. Its i-th interval starts at
4(i+1) ± 2^(-i-5) and ends at 4(i+1)+3/2. We use the usual real line, pointwise
linear maps, the infimum of interleaving costs, the lower envelope built from
module direct limits, and the actual image diagram restricted to a scaled lattice.

The core statements are line_theorem, compact_counterexample, and necessity_false.
Allowing a bounded common translation gives simultaneous_counterexample and
metric_counterexample for every translated lattice of positive spacing and all
positive smoothing lengths at most one. The latter works for any section of the
zero-distance quotient.

The target is the necessity direction of Bauer, Gusel and Scoccola, arXiv:2603.12049v1,
Propositions 1.3 (first bullet) and 4.29. No decomposition or isometry theorem is used.
-/

open Filter Set
open scoped ENNReal Topology

noncomputable section
namespace PTG.Compact

universe u

/-- A functor from a poset to vector spaces over the given field. -/
structure Diagram (K : Type u) [Field K] (I : Type) [Preorder I] where
  obj : I → Type u
  [add : ∀ i, AddCommGroup (obj i)]
  [modK : ∀ i, Module K (obj i)]
  map : ∀ {i j}, i ≤ j → obj i →ₗ[K] obj j
  ident : ∀ i (x : obj i), map le_rfl x = x
  comp : ∀ {i j k} (a : i ≤ j) (b : j ≤ k) (x : obj i),
    map b (map a x) = map (a.trans b) x

attribute [instance] Diagram.add Diagram.modK

variable {K : Type u} [Field K]
abbrev ModR (K : Type u) [Field K] := Diagram K ℝ

section Iso

variable {I : Type} [Preorder I] {X Y Z : Diagram K I}

/-- Natural isomorphism of diagrams, with no restriction on fibre dimensions. -/
def Iso (X Y : Diagram K I) : Prop :=
  ∃ e : ∀ p, X.obj p ≃ₗ[K] Y.obj p, ∀ {p q} (h : p ≤ q) (x : X.obj p),
    e q (X.map h x) = Y.map h (e p x)

theorem Iso.refl (X : Diagram K I) : Iso X X :=
  ⟨fun _ => LinearEquiv.refl K _, fun _ _ => rfl⟩

theorem Iso.symm (h : Iso X Y) : Iso Y X := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun p => (e p).symm, ?_⟩
  intro p q hpq x
  apply (e q).injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]

theorem Iso.trans (h : Iso X Y) (k : Iso Y Z) : Iso X Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨fun p => (e p).trans (f p), ?_⟩
  intro p q hpq x
  simp only [LinearEquiv.trans_apply, he, hf]

def isoSetoid (K : Type u) [Field K] (I : Type) [Preorder I] : Setoid (Diagram K I) where
  r := Iso
  iseqv := ⟨Iso.refl, Iso.symm, Iso.trans⟩

end Iso

/-- Strictly forward structure maps have finite rank. -/
def QTame (X : ModR K) : Prop :=
  ∀ {p q : ℝ} (h : p < q), FiniteDimensional K (LinearMap.range (X.map h.le))

abbrev QT (K : Type u) [Field K] := {X : ModR K // QTame X}

section Interleaving

variable {X Y Z : ModR K} {s t : ℝ}

/-- A family on admissible pairs of grades, natural in both arguments. -/
structure Arrow (X Y : ModR K) (R : ℝ → ℝ → Prop) where
  app : ∀ {p q}, R p q → X.obj p →ₗ[K] Y.obj q
  comm : ∀ {p q r s} (a : p ≤ r) (b : q ≤ s) (h : R p q) (k : R r s) (x : X.obj p),
    app k (X.map a x) = Y.map b (app h x)

def Lag (t p q : ℝ) := p + t ≤ q

/-- The two-step composites agree on all triples of admissible grades. -/
def Undo {R : ℝ → ℝ → Prop} (f : Arrow X Y R) (g : Arrow Y X R) : Prop :=
  ∀ {p q r} (h : R p q) (k : R q r) (l : p ≤ r) (x : X.obj p),
    g.app k (f.app h x) = X.map l x

def Interleaved (X Y : ModR K) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (f : Arrow X Y (Lag t)) (g : Arrow Y X (Lag t)), Undo f g ∧ Undo g f

/-- Observable isomorphism in the strict-pair description of Definition 2.6. -/
def ObsIso (X Y : ModR K) : Prop :=
  ∃ (f : Arrow X Y (· < ·)) (g : Arrow Y X (· < ·)), Undo f g ∧ Undo g f

/-- An ordinary shifted natural transformation. -/
structure Shift (X Y : ModR K) (t : ℝ) where
  app : ∀ p, X.obj p →ₗ[K] Y.obj (p + t)
  comm : ∀ {p q} (a : p ≤ q) (x : X.obj p),
    app q (X.map a x) = Y.map (add_le_add_left a t) (app p x)

def RoundTrip (f : Shift X Y t) (g : Shift Y X t) (ht : 0 ≤ t) : Prop :=
  ∀ (p : ℝ) (x : X.obj p), g.app (p + t) (f.app p x) =
    X.map (show p ≤ p + t + t by linarith) x

def Shift.extend (f : Shift X Y t) : Arrow X Y (Lag t) where
  app h := (Y.map h).comp (f.app _)
  comm a b h k x := by
    simp only [LinearMap.comp_apply, f.comm a, Y.comp]

theorem RoundTrip.extend {f : Shift X Y t} {g : Shift Y X t}
    {ht : 0 ≤ t} (u : RoundTrip f g ht) : Undo f.extend g.extend := by
  intro p q r h k l x
  change X.map k (g.app q (Y.map h (f.app p x))) = _
  rw [g.comm h, u, X.comp, X.comp]

def Arrow.restrict (f : Arrow X Y (Lag t)) : Shift X Y t where
  app p := f.app (p := p) (q := p + t) le_rfl
  comm a x := f.comm a (add_le_add_left a t) le_rfl le_rfl x

/-- Equivalence with the usual two shifted transformations and the two
round-trip identities. The auxiliary maps on larger pairs cost no extra assumption. -/
theorem interleaved_iff :
    Interleaved X Y t ↔ ∃ (ht : 0 ≤ t) (f : Shift X Y t) (g : Shift Y X t),
      RoundTrip f g ht ∧ RoundTrip g f ht := by
  constructor
  · rintro ⟨ht, f, g, u, v⟩
    refine ⟨ht, f.restrict, g.restrict, ?_, ?_⟩
    · intro p x
      exact u (q := p + t) le_rfl le_rfl (by linarith) x
    · intro p x
      exact v (q := p + t) le_rfl le_rfl (by linarith) x
  · rintro ⟨ht, f, g, u, v⟩
    exact ⟨ht, f.extend, g.extend, u.extend, v.extend⟩

theorem Interleaved.symm (h : Interleaved X Y t) : Interleaved Y X t := by
  obtain ⟨a, f, g, u, v⟩ := h
  exact ⟨a, g, f, v, u⟩

def identity (X : ModR K) : Arrow X X (Lag 0) where
  app h := X.map (by simpa [Lag] using h)
  comm a b h k x := by rw [X.comp, X.comp]

theorem Interleaved.refl (X : ModR K) : Interleaved X X 0 := by
  have h : Undo (identity X) (identity X) := by
    intro p q r a b l x
    exact X.comp _ _ x
  exact ⟨le_rfl, _, _, h, h⟩

def Arrow.chain (f : Arrow X Y (Lag t)) (g : Arrow Y Z (Lag s)) {u : ℝ}
    (cost : u = t + s) : Arrow X Z (Lag u) where
  app {p q} h := (g.app (p := p + t) (q := q) (by
    unfold Lag at h ⊢
    linarith)).comp (f.app (p := p) (q := p + t) le_rfl)
  comm a b h k x := by
    simp only [LinearMap.comp_apply]
    rw [f.comm a (add_le_add_left a t) le_rfl le_rfl, g.comm (add_le_add_left a t) b _ _]


theorem Undo.chain {f : Arrow X Y (Lag t)} {g : Arrow Y X (Lag t)}
    {f' : Arrow Y Z (Lag s)} {g' : Arrow Z Y (Lag s)}
    (u : Undo f g) (v : Undo f' g') (hs : 0 ≤ s) {d : ℝ} (a : d = t + s) (b : d = s + t) :
    Undo (f.chain f' a) (g'.chain g b) := by
  intro p q r h k l x
  have hm : p + t ≤ q + s := by unfold Lag at h; linarith
  have H := f.comm (le_refl p) hm (show Lag t p (p+t) from le_rfl)
    (show Lag t p (q+s) from hm) x
  rw [X.ident] at H
  simp only [Arrow.chain, LinearMap.comp_apply]
  rw [v _ _ hm, ← H, u _ _ l]

theorem Interleaved.trans (h : Interleaved X Y t) (k : Interleaved Y Z s) :
    Interleaved X Z (t + s) := by
  obtain ⟨ht, f, g, u, v⟩ := h
  obtain ⟨hs, f', g', u', v'⟩ := k
  exact ⟨add_nonneg ht hs, _, _, u.chain u' hs rfl (add_comm t s), v'.chain v ht (add_comm t s) rfl⟩

def Arrow.delay (f : Arrow X Y (· < ·)) (ht : 0 < t) : Arrow X Y (Lag t) where
  app {p q} h := f.app (p := p) (q := q) (by unfold Lag at h; linarith)
  comm a b h k x := f.comm a b _ _ x

theorem ObsIso.interleaved (h : ObsIso X Y) (ht : 0 < t) : Interleaved X Y t := by
  obtain ⟨f, g, u, v⟩ := h
  refine ⟨ht.le, f.delay ht, g.delay ht, ?_, ?_⟩
  · intro p q r h k l x
    exact u (q := q) (by unfold Lag at h; linarith) (by unfold Lag at k; linarith) l x
  · intro p q r h k l x
    exact v (q := q) (by unfold Lag at h; linarith) (by unfold Lag at k; linarith) l x

/-- Extended interleaving distance on all diagrams. An empty infimum is infinity. -/
def dI (X Y : ModR K) : ℝ≥0∞ :=
  ⨅ t : ℝ, ⨅ _ : Interleaved X Y t, ENNReal.ofReal t

theorem Interleaved.bound (h : Interleaved X Y t) : dI X Y ≤ ENNReal.ofReal t :=
  iInf_le_of_le t (iInf_le_of_le h le_rfl)

theorem dI_comm (X Y : ModR K) : dI X Y = dI Y X := by
  apply le_antisymm <;> refine le_iInf fun t => le_iInf fun h => h.symm.bound

theorem dI_triangle (X Y Z : ModR K) : dI X Z ≤ dI X Y + dI Y Z := by
  unfold dI
  rw [ENNReal.iInf_add]
  refine le_iInf fun t => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun h => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun s => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun k => ?_
  rw [← ENNReal.ofReal_add h.1 k.1]
  exact (h.trans k).bound

instance : PseudoEMetricSpace (ModR K) where
  edist := dI
  edist_self X := le_antisymm (by simpa using (Interleaved.refl X).bound) bot_le
  edist_comm := dI_comm
  edist_triangle := dI_triangle

theorem ObsIso.zero (h : ObsIso X Y) : dI X Y = 0 := by
  by_contra hn
  obtain ⟨t, _, ht, k⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hn)
  exact k.not_ge (h.interleaved (ENNReal.ofReal_pos.mp ht)).bound

end Interleaving

section NestedPairs

variable {X Y : ModR K}

/-- The nested-interval compatibility of BGS Definition 2.6, stated directly. -/
structure Nested (X Y : ModR K) where
  app : ∀ {p q : ℝ}, p < q → X.obj p →ₗ[K] Y.obj q
  compat : ∀ {p r s q : ℝ} (a : p ≤ r) (h : r < s) (b : s ≤ q) (x : X.obj p),
    app ((a.trans_lt h).trans_le b) x = Y.map b (app h (X.map a x))

def Nested.arrow (f : Nested X Y) : Arrow X Y (· < ·) where
  app h := f.app h
  comm {p q r s} a b h k x := by
    have l := f.compat a k (le_refl s) x
    have m := f.compat (le_refl p) h b x
    rw [Y.ident] at l
    rw [X.ident] at m
    exact l.symm.trans m

def Arrow.nested (f : Arrow X Y (· < ·)) : Nested X Y where
  app h := f.app h
  compat {p r s q} a h b x := by
    have l := f.comm a (le_refl s) (a.trans_lt h) h x
    have m := f.comm (le_refl p) b (a.trans_lt h) ((a.trans_lt h).trans_le b) x
    rw [Y.ident] at l
    rw [X.ident] at m
    exact m.trans (congrArg (Y.map b) l.symm)

/-- For a strict pair the inverse equations hold through every intermediate grade. -/
def Nested.returns (f : Nested X Y) (g : Nested Y X) : Prop :=
  ∀ {p q r : ℝ} (a : p < q) (b : q < r) (x : X.obj p),
    g.app b (f.app a x) = X.map (a.trans b).le x

theorem obsIso_iff_nested :
    ObsIso X Y ↔ ∃ (f : Nested X Y) (g : Nested Y X), f.returns g ∧ g.returns f := by
  constructor
  · rintro ⟨f,g,u,v⟩
    refine ⟨f.nested,g.nested,?_,?_⟩
    · intro p q r a b x
      exact u a b (a.trans b).le x
    · intro p q r a b x
      exact v a b (a.trans b).le x
  · rintro ⟨f,g,u,v⟩
    refine ⟨f.arrow,g.arrow,?_,?_⟩
    · intro p q r a b _ x
      exact u a b x
    · intro p q r a b _ x
      exact v a b x

end NestedPairs

section Envelope

variable (X : ModR K) {p q r : ℝ}

/-- The directed system on the preceding open half-line. -/
def prev (p : ℝ) (i j : Iio p) (a : i ≤ j) : X.obj i.1 →ₗ[K] X.obj j.1 := X.map a

/-- The lower envelope uses a direct limit over all real grades below p. -/
abbrev Past (p : ℝ) := Module.DirectLimit (fun i : Iio p => X.obj i.1) (prev X p)

def leg (h : p < q) : X.obj p →ₗ[K] Past X q :=
  Module.DirectLimit.of K (Iio q) _ (prev X q) ⟨p,h⟩

theorem leg_map (a : p ≤ q) (b : q < r) (x : X.obj p) :
    leg X b (X.map a x) = leg X (a.trans_lt b) x :=
  Module.DirectLimit.of_f (f := prev X r) (i := ⟨p,a.trans_lt b⟩) (j := ⟨q,b⟩)
    (hij := a) (x := x)

theorem exists_leg (x : Past X p) : ∃ (q : ℝ) (h : q < p) (y : X.obj q), leg X h y = x := by
  obtain ⟨i, y, e⟩ := Module.DirectLimit.exists_of x
  exact ⟨i.1, i.2, y, e⟩

def raise (h : p ≤ q) : Past X p →ₗ[K] Past X q :=
  Module.DirectLimit.lift K (Iio p) _ (prev X p)
    (fun i => leg X (i.2.trans_le h)) (fun _ _ a x => leg_map X a _ x)

theorem raise_leg (a : p < q) (b : q ≤ r) (x : X.obj p) :
    raise X b (leg X a x) = leg X (a.trans_le b) x :=
  by unfold raise leg; rw [Module.DirectLimit.lift_of]

abbrev lower : ModR K where
  obj := Past X
  map := raise X
  ident p x := by
    obtain ⟨q, h, y, rfl⟩ := exists_leg X x
    exact raise_leg X h le_rfl y
  comp a b x := by
    obtain ⟨q, h, y, rfl⟩ := exists_leg X x
    rw [raise_leg, raise_leg, raise_leg]

theorem lower_leg (a : p < q) (b : q ≤ r) (x : X.obj p) :
    (lower X).map b (leg X a x) = leg X (a.trans_le b) x := raise_leg X a b x

def toNow (p : ℝ) : Past X p →ₗ[K] X.obj p :=
  Module.DirectLimit.lift K (Iio p) _ (prev X p)
    (fun i => X.map i.2.le) (fun _ _ a x => X.comp a _ x)

theorem toNow_leg (h : p < q) (x : X.obj p) : toNow X q (leg X h x) = X.map h.le x :=
  by unfold toNow leg; rw [Module.DirectLimit.lift_of]

theorem lower_factors (h : p < q) : (lower X).map h.le = (leg X h).comp (toNow X p) := by
  apply LinearMap.ext
  intro z
  obtain ⟨r, a, y, rfl⟩ := exists_leg X z
  change (lower X).map h.le (leg X a y) = leg X h (toNow X p (leg X a y))
  rw [lower_leg, toNow_leg, leg_map]

end Envelope

section LowerInterleaving

variable {X Y : ModR K} {t p q : ℝ}

/-- A shifted map acts on all representatives of the direct limit. -/
def Shift.onPast (f : Shift X Y t) (p : ℝ) : Past X p →ₗ[K] Past Y (p + t) :=
  Module.DirectLimit.lift K (Iio p) _ (prev X p)
    (fun i => (leg Y (add_lt_add_left i.2 t)).comp (f.app i.1)) (by
      intro i j h x
      change leg Y (add_lt_add_left j.2 t) (f.app j.1 (X.map h x)) = _
      rw [f.comm h, leg_map]
      rfl)

theorem Shift.onPast_leg (f : Shift X Y t) (a : p < q) (x : X.obj p) :
    f.onPast q (leg X a x) = leg Y (add_lt_add_left a t) (f.app p x) := by
  unfold Shift.onPast leg
  rw [Module.DirectLimit.lift_of]
  rfl

def Shift.toLower (f : Shift X Y t) : Shift (lower X) (lower Y) t where
  app := f.onPast
  comm a z := by
    obtain ⟨s,b,x,rfl⟩ := exists_leg X z
    rw [lower_leg, onPast_leg, onPast_leg, lower_leg]

theorem RoundTrip.toLower {f : Shift X Y t} {g : Shift Y X t} {ht : 0 ≤ t}
    (u : RoundTrip f g ht) : RoundTrip f.toLower g.toLower ht := by
  intro p z
  obtain ⟨q,a,x,rfl⟩ := exists_leg X z
  change g.onPast (p+t) (f.onPast p (leg X a x)) = _
  rw [Shift.onPast_leg, Shift.onPast_leg, u, leg_map, lower_leg]

theorem Interleaved.toLower (h : Interleaved X Y t) :
    Interleaved (lower X) (lower Y) t := by
  obtain ⟨ht,f,g,u,v⟩ := interleaved_iff.mp h
  exact interleaved_iff.mpr ⟨ht,_,_,u.toLower,v.toLower⟩

end LowerInterleaving

section Observable

variable {X Y : ModR K} {p q r s : ℝ}

theorem toNow_map (X : ModR K) (a : p ≤ q) (z : Past X p) :
    toNow X q ((lower X).map a z) = X.map a (toNow X p z) := by
  obtain ⟨r, h, y, rfl⟩ := exists_leg X z
  rw [lower_leg, toNow_leg, toNow_leg, X.comp]

/-- An observable map evaluated at an intermediate grade and sent to the colimit. -/
def via (f : Arrow X Y (· < ·)) (h : p < q) : X.obj p →ₗ[K] Past Y q :=
  have a := (exists_between h).choose_spec
  (leg Y a.2).comp (f.app a.1)

theorem via_mono (f : Arrow X Y (· < ·)) (a : p < r) (b : r < q)
    (c : p < s) (d : s < q) (k : r ≤ s) (x : X.obj p) :
    leg Y b (f.app a x) = leg Y d (f.app c x) := by
  have h := f.comm (le_refl p) k a c x
  rw [X.ident] at h
  rw [h, leg_map]

theorem via_eq (f : Arrow X Y (· < ·)) (a : p < r) (b : r < q) (x : X.obj p) :
    via f (a.trans b) x = leg Y b (f.app a x) := by
  have h := (exists_between (a.trans b)).choose_spec
  rcases le_total (exists_between (a.trans b)).choose r with k | k
  · exact via_mono f h.1 h.2 a b k x
  · exact (via_mono f a b h.1 h.2 k x).symm

theorem via_map (f : Arrow X Y (· < ·)) (a : p ≤ q) (b : q < r) (x : X.obj p) :
    via f b (X.map a x) = via f (a.trans_lt b) x := by
  obtain ⟨s, c, d⟩ := exists_between b
  have h := f.comm a (le_refl s) (a.trans_lt c) c x
  rw [Y.ident] at h
  rw [via_eq f c d, via_eq f (a.trans_lt c) d, h]

def onLower (f : Arrow X Y (· < ·)) (p : ℝ) : Past X p →ₗ[K] Past Y p :=
  Module.DirectLimit.lift K (Iio p) _ (prev X p)
    (fun i => via f i.2) (fun _ _ a x => via_map f a _ x)

theorem onLower_leg (f : Arrow X Y (· < ·)) (a : p < q) (b : q < r) (x : X.obj p) :
    onLower f r (leg X (a.trans b) x) = leg Y b (f.app a x) := by
  unfold onLower leg
  rw [Module.DirectLimit.lift_of]
  exact via_eq f a b x

theorem onLower_comm (f : Arrow X Y (· < ·)) (a : p ≤ q) (z : Past X p) :
    onLower f q ((lower X).map a z) = (lower Y).map a (onLower f p z) := by
  obtain ⟨r,h,x,rfl⟩ := exists_leg X z
  obtain ⟨s,b,c⟩ := exists_between h
  rw [lower_leg, onLower_leg f b (c.trans_le a), onLower_leg f b c, lower_leg]

theorem onLower_inv {f : Arrow X Y (· < ·)} {g : Arrow Y X (· < ·)}
    (u : Undo f g) (p : ℝ) (z : Past X p) : onLower g p (onLower f p z) = z := by
  obtain ⟨r,h,x,rfl⟩ := exists_leg X z
  obtain ⟨s,b,c⟩ := exists_between h
  obtain ⟨t,d,e⟩ := exists_between c
  rw [onLower_leg f b c, onLower_leg g d e, u b d (b.trans d).le, leg_map]

theorem ObsIso.lower (h : ObsIso X Y) : Iso (lower X) (lower Y) := by
  obtain ⟨f,g,u,v⟩ := h
  refine ⟨fun p => { onLower f p with
    invFun := onLower g p
    left_inv := onLower_inv u p
    right_inv := onLower_inv v p }, ?_⟩
  intro p q a z
  exact onLower_comm f a z

def fromLower (e : ∀ p, Past X p ≃ₗ[K] Past Y p)
    (he : ∀ {p q : ℝ} (a : p ≤ q) (x : Past X p),
      e q ((lower X).map a x) = (lower Y).map a (e p x)) :
    Arrow X Y (· < ·) where
  app {p q} a := (toNow Y q).comp ((e q).toLinearMap.comp (leg X a))
  comm a b h k x := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [leg_map, ← toNow_map, ← he, lower_leg]

theorem fromLower_undo (e : ∀ p, Past X p ≃ₗ[K] Past Y p)
    (he : ∀ {p q : ℝ} (a : p ≤ q) (x : Past X p),
      e q ((lower X).map a x) = (lower Y).map a (e p x))
    (hi : ∀ {p q : ℝ} (a : p ≤ q) (y : Past Y p),
      (e q).symm ((lower Y).map a y) = (lower X).map a ((e p).symm y)) :
    Undo (fromLower e he) (fromLower (fun p => (e p).symm) hi) := by
  intro p q r a b c x
  change toNow X r ((e r).symm (leg Y b (toNow Y q (e q (leg X a x))))) = _
  have h := he b.le (leg X a x)
  rw [lower_factors Y b, LinearMap.comp_apply] at h
  rw [← h, LinearEquiv.symm_apply_apply, lower_leg, toNow_leg]

theorem obsIso_iff_lower : ObsIso X Y ↔ Iso (lower X) (lower Y) := by
  refine ⟨ObsIso.lower, ?_⟩
  rintro ⟨e,he⟩
  have hi : ∀ {p q : ℝ} (a : p ≤ q) (y : Past Y p),
      (e q).symm ((lower Y).map a y) = (lower X).map a ((e p).symm y) := by
    intro p q a y
    apply (e q).injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
  exact ⟨_, _, fromLower_undo e he hi, fromLower_undo (fun p => (e p).symm) hi he⟩

end Observable

section Sampling

variable (X : ModR K) {δ p q : ℝ}

/-- Image of the *uncentred* structure map. -/
def win (hδ : 0 < δ) (p : ℝ) : Submodule K (X.obj (p + δ)) :=
  LinearMap.range (X.map (le_add_of_nonneg_right hδ.le))

def winMap (hδ : 0 < δ) (a : p ≤ q) : win X hδ p →ₗ[K] win X hδ q :=
  (X.map (add_le_add_left a δ)).restrict (by
    rintro _ ⟨x,rfl⟩
    exact ⟨X.map a x, by rw [X.comp, X.comp]⟩)

/-- The image diagram before restriction. -/
abbrev smooth (hδ : 0 < δ) : ModR K where
  obj p := win X hδ p
  map := winMap X hδ
  ident _ x := Subtype.ext (X.ident _ x.1)
  comp a b x := Subtype.ext (X.comp (add_le_add_left a δ) (add_le_add_left b δ) x.1)

def scale (hδ : 0 < δ) : ℤ →o ℝ where
  toFun n := δ * (n : ℝ)
  monotone' _ _ h := mul_le_mul_of_nonneg_left (Int.cast_le.mpr h) hδ.le

abbrev lattice (hδ : 0 < δ) : Diagram K ℤ where
  obj n := X.obj (scale hδ n)
  map h := X.map ((scale hδ).monotone h)
  ident _ := X.ident _
  comp _ _ := X.comp _ _

/-- First take the lower envelope, then the image, then restrict to δℤ. -/
abbrev sample (hδ : 0 < δ) := lattice (smooth (lower X) hδ) hδ

variable {X} {Y : ModR K}

theorem Iso.smooth (h : Iso X Y) (hδ : 0 < δ) : Iso (smooth X hδ) (smooth Y hδ) := by
  obtain ⟨e,he⟩ := h
  have w (p : ℝ) :
      (win X hδ p).map (e (p + δ)).toLinearMap = win Y hδ p := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e p x, (he _ x).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := (e p).surjective y
      exact ⟨_, ⟨x, rfl⟩, he _ x⟩
  refine ⟨fun p => (e (p + δ)).ofSubmodules _ _ (w p), ?_⟩
  intro p q a x
  exact Subtype.ext (he (add_le_add_left a δ) x.1)

theorem Iso.lattice (h : Iso X Y) (hδ : 0 < δ) : Iso (lattice X hδ) (lattice Y hδ) := by
  obtain ⟨e,he⟩ := h
  refine ⟨fun n => e (scale hδ n), ?_⟩
  intro p q a x
  exact he ((scale hδ).monotone a) x

theorem ObsIso.sample (h : ObsIso X Y) (hδ : 0 < δ) : Iso (sample X hδ) (sample Y hδ) :=
  (h.lower.smooth hδ).lattice hδ

end Sampling

section Spaces

/-- The relation on q-tame representatives is observable isomorphism. -/
def obsSetoid (K : Type u) [Field K] : Setoid (QT K) where
  r X Y := ObsIso X.1 Y.1
  iseqv := by
    constructor
    · intro X
      exact obsIso_iff_lower.mpr (Iso.refl _)
    · intro X Y h
      exact obsIso_iff_lower.mpr h.lower.symm
    · intro X Y Z h k
      exact obsIso_iff_lower.mpr (h.lower.trans k.lower)

/-- Observable isomorphism classes of q-tame real persistence modules. -/
structure Obs (K : Type u) [Field K] where
  cls : Quotient (obsSetoid K)

def observe (X : QT K) : Obs K := ⟨Quotient.mk _ X⟩

/-- The canonical map to the zero-distance quotient. Injectivity here is unnecessary. -/
def separate (x : Obs K) : SeparationQuotient (QT K) :=
  Quotient.lift (fun X : QT K => SeparationQuotient.mk X) (by
    intro X Y h
    apply SeparationQuotient.mk_eq_mk.mpr
    apply EMetric.inseparable_iff.mpr
    exact ObsIso.zero h) x.cls

/-- The distance is computed on representatives. This needs no separation theorem. -/
instance : PseudoEMetricSpace (Obs K) := PseudoEMetricSpace.induced separate inferInstance

theorem observed_edist (X Y : QT K) : edist (observe X) (observe Y) = dI X.1 Y.1 := rfl

/-- Ordinary isomorphism classes of lattice diagrams. -/
def Classes (K : Type u) [Field K] := Quotient (isoSetoid K ℤ)

def sampleClass {δ : ℝ} (hδ : 0 < δ) (x : Obs K) : Classes K :=
  Quotient.lift (fun X : QT K => Quotient.mk (isoSetoid K ℤ) (sample X.1 hδ))
    (fun _ _ h => Quotient.sound (ObsIso.sample h hδ)) x.cls

theorem sampleClass_eq_iff {δ : ℝ} (hδ : 0 < δ) (X Y : QT K) :
    sampleClass hδ (observe X) = sampleClass hδ (observe Y) ↔
      Iso (sample X.1 hδ) (sample Y.1 hδ) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

end Spaces

section Bars

/-- Bit i chooses the sign of the displacement at the (i+1)-st bar.
The value true means an earlier birth. -/
abbrev Bits := ℕ → Bool

def centre (i : ℕ) : ℝ := 4 * ((i : ℝ) + 1)

def ε (i : ℕ) : ℝ := (1 / 32) * (1 / 2) ^ i

def birth (σ : Bits) (i : ℕ) := if σ i then centre i - ε i else centre i + ε i

def death (i : ℕ) := centre i + 3 / 2

def Active (σ : Bits) (p : ℝ) (i : ℕ) : Prop := birth σ i ≤ p ∧ p < death i

theorem ε_pos (i : ℕ) : 0 < ε i := by unfold ε; positivity

theorem ε_anti : Antitone ε := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by norm_num)

theorem ε_small (i : ℕ) : ε i ≤ 1 / 32 := by
  simpa [ε] using ε_anti (Nat.zero_le i)

theorem birth_bounds (σ : Bits) (i : ℕ) :
    centre i - ε i ≤ birth σ i ∧ birth σ i ≤ centre i + ε i := by
  unfold birth
  split <;> constructor <;> linarith [ε_pos i]

/-- A point in two of the surrounding windows must have the same bar label. -/
theorem label_unique {i j : ℕ} {p : ℝ}
    (a : centre i - 1 ≤ p) (b : p ≤ centre i + 2)
    (c : centre j - 1 ≤ p) (d : p ≤ centre j + 2) : i = j := by
  unfold centre at *
  rcases lt_trichotomy i j with h|h|h
  · have e : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · exact h
  · have e : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith

variable {σ τ υ : Bits} {p q r : ℝ} {i j : ℕ}

theorem Active.bounds (a : Active σ p i) : centre i - 1 ≤ p ∧ p ≤ centre i + 2 := by
  unfold Active death at a
  constructor <;> linarith [(birth_bounds σ i).1, ε_small i]

theorem Active.unique (a : Active σ p i) (b : Active σ p j) : i = j :=
  label_unique a.bounds.1 a.bounds.2 b.bounds.1 b.bounds.2

/-- Every vector has support in the active labels, hence at most one nonzero coordinate. -/
def fibre (K : Type u) [Field K] (σ : Bits) (p : ℝ) : Submodule K (ℕ → K) where
  carrier := {x | ∀ i, ¬Active σ p i → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y a b i h
    exact (Pi.add_apply x y i).trans (by rw [a i h, b i h, add_zero])
  smul_mem' := by
    intro c x a i h
    exact (Pi.smul_apply c x i).trans (by rw [a i h, smul_zero])

open scoped Classical in
/-- Project from one allowed support onto another. -/
def project (K : Type u) [Field K] (σ τ : Bits) (p q : ℝ) :
    fibre K σ p →ₗ[K] fibre K τ q where
  toFun x := ⟨fun i => if Active τ q i then x.1 i else 0, fun i h => if_neg h⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    by_cases h : Active τ q i <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    funext i
    by_cases h : Active τ q i <;> simp [h]

theorem project_yes (h : Active τ q i) (x : fibre K σ p) :
    (project K σ τ p q x).1 i = x.1 i := by
  classical
  exact if_pos h

theorem project_self (x : fibre K σ p) : project K σ σ p p x = x := by
  apply Subtype.ext
  funext i
  by_cases h : Active σ p i
  · exact project_yes h x
  · exact ((project K σ σ p p x).2 i h).trans (x.2 i h).symm

theorem project_project (middle : ∀ i, Active σ p i → Active υ r i → Active τ q i)
    (x : fibre K σ p) :
    project K τ υ q r (project K σ τ p q x) = project K σ υ p r x := by
  apply Subtype.ext
  funext i
  by_cases b : Active υ r i
  · rw [project_yes b, project_yes b]
    by_cases a : Active σ p i
    · exact project_yes (middle i a b) x
    · by_cases c : Active τ q i
      · exact project_yes c x
      · exact ((project K σ τ p q x).2 i c).trans (x.2 i a).symm
  · exact ((project K τ υ q r (project K σ τ p q x)).2 i b).trans
      ((project K σ υ p r x).2 i b).symm

/-- The persistence module of the separated half-open intervals. -/
abbrev bars (K : Type u) [Field K] (σ : Bits) : ModR K where
  obj := fun p => fibre K σ p
  map {p q} _ := project K σ σ p q
  ident _ := project_self
  comp a b x := project_project
    (fun _ h k => ⟨h.1.trans a, b.trans_lt k.2⟩) x

def readCoord (K : Type u) [Field K] (σ : Bits) (p : ℝ) (i : ℕ) : fibre K σ p →ₗ[K] K where
  toFun x := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fibre_embedding (K : Type u) [Field K] (σ : Bits) (p : ℝ) :
    ∃ i, Function.Injective (readCoord K σ p i) := by
  have h : ∃ i, ∀ j, Active σ p j → j = i := by
    by_cases w : ∃ i, Active σ p i
    · obtain ⟨i,a⟩ := w
      exact ⟨i, fun _ b => b.unique a⟩
    · exact ⟨0, fun j a => (w ⟨j,a⟩).elim⟩
  obtain ⟨i,hi⟩ := h
  refine ⟨i, ?_⟩
  intro x y e
  apply Subtype.ext
  funext j
  by_cases a : Active σ p j
  · rw [hi j a]
    exact e
  · exact (x.2 j a).trans (y.2 j a).symm

theorem pfd (K : Type u) [Field K] (σ : Bits) (p : ℝ) :
    FiniteDimensional K ((bars K σ).obj p) := by
  obtain ⟨i,hi⟩ := fibre_embedding K σ p
  exact Module.Finite.of_injective _ hi

theorem rank_le_one (K : Type u) [Field K] (σ : Bits) (p : ℝ) :
    Module.finrank K ((bars K σ).obj p) ≤ 1 := by
  obtain ⟨i,hi⟩ := fibre_embedding K σ p
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem qtame (K : Type u) [Field K] (σ : Bits) : QTame (bars K σ) := by
  intro p q h
  letI := pfd K σ p
  infer_instance

def rep (K : Type u) [Field K] (σ : Bits) : QT K := ⟨bars K σ, qtame K σ⟩

def spike (K : Type u) [Field K] (h : Active σ p i) : fibre K σ p :=
  ⟨fun j => if j = i then 1 else 0,
    fun j a => if_neg (show j ≠ i from fun e => a (e.symm ▸ h))⟩

theorem survives (K : Type u) [Field K] (a : Active σ p i) (b : Active σ q i)
    (h : p ≤ q) : (bars K σ).map h (spike K a) ≠ 0 := by
  intro e
  have w := congrArg (fun x : fibre K σ q => x.1 i) e
  change (project K σ σ p q (spike K a)).1 i = 0 at w
  rw [project_yes b] at w
  simp [spike] at w

theorem vanishes {j : ℕ} (a : centre j - 1 ≤ p) (b : p ≤ centre j + 2)
    (h : p < birth σ j) (x : fibre K σ p) : x = 0 := by
  apply Subtype.ext
  funext i
  refine x.2 i ?_
  intro c
  have e := label_unique c.bounds.1 c.bounds.2 a b
  subst i
  exact h.not_ge c.1

end Bars

section DirectSum

open scoped DirectSum

variable (K : Type u) [Field K] (σ : Bits) (i : ℕ)

/-- A single interval fibre, the full scalar line when active and zero otherwise. -/
def line (p : ℝ) : Submodule K K where
  carrier := {v | ¬Active σ p i → v = 0}
  zero_mem' _ := rfl
  add_mem' := by intro x y a b h; rw [a h, b h, add_zero]
  smul_mem' := by intro c x a h; rw [a h, smul_zero]

open scoped Classical in
def lineMap (p q : ℝ) : line K σ i p →ₗ[K] line K σ i q where
  toFun x := ⟨if Active σ q i then x.1 else 0, fun h => if_neg h⟩
  map_add' x y := by
    apply Subtype.ext
    by_cases h : Active σ q i <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    by_cases h : Active σ q i <;> simp [h]

abbrev interval : ModR K where
  obj p := line K σ i p
  map {p q} _ := lineMap K σ i p q
  ident p x := by
    apply Subtype.ext
    by_cases a : Active σ p i
    · simp [lineMap,a]
    · exact ((lineMap K σ i p p x).2 a).trans (x.2 a).symm
  comp {p q r} a b x := by
    apply Subtype.ext
    by_cases e : Active σ r i
    · by_cases d : Active σ q i
      · simp [lineMap, d, e]
      · have z : ¬Active σ p i := fun c => d ⟨c.1.trans a, b.trans_lt e.2⟩
        simp [lineMap, e, d, x.2 z]
    · simp [lineMap, e]

/-- The countable direct sum, built using finitely supported dependent functions. -/
abbrev barcode : ModR K where
  obj p := ⨁ j : ℕ, (interval K σ j).obj p
  map a := DirectSum.lmap (fun j => (interval K σ j).map a)
  ident p x := DFinsupp.ext fun j => (interval K σ j).ident p (x j)
  comp a b x := DFinsupp.ext fun j => (interval K σ j).comp a b (x j)

def gather (p : ℝ) : (barcode K σ).obj p →ₗ[K] fibre K σ p where
  toFun x := ⟨fun j => (x j).1, fun j h => (x j).2 h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gather_bijective (p : ℝ) : Function.Bijective (gather K σ p) := by
  constructor
  · intro x y h
    exact DFinsupp.ext fun j => Subtype.ext (congrFun (congrArg Subtype.val h) j)
  · intro x
    obtain ⟨j,hj⟩ := fibre_embedding K σ p
    let v : line K σ j p := ⟨x.1 j, x.2 j⟩
    refine ⟨DirectSum.lof K ℕ (fun m => line K σ m p) j v, ?_⟩
    apply hj
    change ((DirectSum.lof K ℕ (fun m => line K σ m p) j v) j).1 = x.1 j
    simp [v]

/-- The coordinate construction is exactly the countable sum of interval modules. -/
theorem barcode_iso : Iso (barcode K σ) (bars K σ) := by
  refine ⟨fun p => LinearEquiv.ofBijective (gather K σ p) (gather_bijective K σ p), ?_⟩
  intro p q h x
  exact Subtype.ext rfl

/-- There is no common bounded support. Each individual support is unbounded above. -/
theorem unbounded (R : ℝ) : ∃ p : ℝ, R < p ∧ Nontrivial ((bars K σ).obj p) := by
  obtain ⟨j,hj⟩ := exists_nat_gt R
  have w : Active σ (centre j + 1) j := by
    unfold Active death
    constructor <;> linarith [ε_small j, (birth_bounds σ j).2]
  refine ⟨centre j + 1, ?_, ⟨⟨_, 0, survives K w w le_rfl⟩⟩⟩
  unfold centre
  linarith [Nat.cast_nonneg (α := ℝ) j]

end DirectSum

section Bounds

variable {σ τ : Bits} {t : ℝ}

/-- Every matching by label satisfying this directed birth bound supplies a shifted map. -/
def shiftBars (K : Type u) [Field K] (ht : 0 ≤ t)
    (h : ∀ i, birth τ i ≤ birth σ i + t) : Arrow (bars K σ) (bars K τ) (Lag t) where
  app {p q} _ := project K σ τ p q
  comm {p q r s} a b h₁ h₂ x := by
    unfold Lag at h₁ h₂
    change project K σ τ r s (project K σ σ p r x) =
      project K τ τ q s (project K σ τ p q x)
    have m : ∀ i, Active σ p i → Active τ s i → Active σ r i := by
      intro i u v
      exact ⟨u.1.trans a, (show r ≤ s by linarith).trans_lt v.2⟩
    have n : ∀ i, Active σ p i → Active τ s i → Active τ q i := by
      intro i u v
      exact ⟨by linarith [h i, u.1], b.trans_lt v.2⟩
    exact (project_project m x).trans (project_project n x).symm

theorem undo_bars (K : Type u) [Field K] (ht : 0 ≤ t)
    (h : ∀ i, birth τ i ≤ birth σ i + t) (k : ∀ i, birth σ i ≤ birth τ i + t) :
    Undo (shiftBars K ht h) (shiftBars K ht k) := by
  intro p q r a b l x
  unfold Lag at a b
  apply project_project (τ := τ) (q := q)
  intro i u v
  exact ⟨by linarith [h i, u.1], (show q ≤ r by linarith).trans_lt v.2⟩

theorem interleave_bits (K : Type u) [Field K] (ht : 0 ≤ t)
    (h : ∀ i, σ i ≠ τ i → 2 * ε i ≤ t) : Interleaved (bars K σ) (bars K τ) t := by
  have side {σ τ : Bits} (w : ∀ i, σ i ≠ τ i → 2 * ε i ≤ t) (i : ℕ) :
      birth τ i ≤ birth σ i + t := by
    by_cases e : σ i = τ i
    · simp only [birth, e]
      exact le_add_of_nonneg_right ht
    · linarith [w i e, (birth_bounds σ i).1, (birth_bounds τ i).2]
  have h' := side (σ := τ) (τ := σ) (fun i e => h i (Ne.symm e))
  exact ⟨ht, _, _, undo_bars K ht (side h) h', undo_bars K ht h' (side h)⟩

theorem interleave_prefix (K : Type u) [Field K] (n : ℕ) (h : ∀ i < n, σ i = τ i) :
    Interleaved (bars K σ) (bars K τ) (2 * ε n) := by
  apply interleave_bits K (by linarith [ε_pos n])
  intro i e
  have hi : n ≤ i := le_of_not_gt (fun a => e (h i a))
  exact mul_le_mul_of_nonneg_left (ε_anti hi) (by norm_num)

theorem common_middle (K : Type u) [Field K] (σ τ : Bits) :
    Interleaved (bars K σ) (bars K τ) (1/2) :=
  interleave_bits K (by norm_num) (fun i _ => by linarith [ε_small i])

/-- A bar born before the opposite sign cannot complete a short round trip
through the empty fibre of the other module. -/
theorem lag_lower {K : Type u} [Field K] {i : ℕ}
    (a : σ i = true) (b : τ i = false) (h : Interleaved (bars K σ) (bars K τ) t) :
    2 * ε i ≤ t := by
  by_contra! ht
  obtain ⟨ht0, f, g, u, _⟩ := h
  let p := centre i - ε i
  have t0 := ε_pos i
  have t1 := ε_small i
  have hp : Active σ p i := by
    simp only [Active, birth, a, death, p, if_true]
    constructor <;> linarith
  have hr : Active σ (p+t+t) i := by
    simp only [Active, birth, a, death, p, if_true]
    constructor <;> linarith
  have hq : p+t < birth τ i := by
    simp only [birth, b, Bool.false_eq_true, if_false, p]
    linarith
  have he := u (p := p) (q := p+t) (r := p+t+t) le_rfl le_rfl
    (show p ≤ p+t+t by linarith) (spike K hp)
  have hw := vanishes (K := K) (by dsimp [p]; linarith) (by dsimp [p]; linarith) hq
    (f.app (p := p) (q := p+t) le_rfl (spike K hp))
  apply survives K hp hr (show p ≤ p+t+t by linarith)
  rw [← he, hw, map_zero]

theorem interleave_bits_iff (K : Type u) [Field K] :
    Interleaved (bars K σ) (bars K τ) t ↔
      0 ≤ t ∧ ∀ i, σ i ≠ τ i → 2 * ε i ≤ t := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => interleave_bits K h.1 h.2⟩
  intro i w
  cases a : σ i <;> cases b : τ i
  · exact (w (a.trans b.symm)).elim
  · exact lag_lower b a h.symm
  · exact lag_lower a b h
  · exact (w (a.trans b.symm)).elim

theorem cost_lower (K : Type u) [Field K] {i : ℕ} (e : σ i ≠ τ i) :
    ENNReal.ofReal (2 * ε i) ≤ dI (bars K σ) (bars K τ) := by
  refine le_iInf fun t => le_iInf fun h => ENNReal.ofReal_le_ofReal ?_
  exact ((interleave_bits_iff K).mp h).2 i e

/-- The interleaving cost is attained and determined by the first different bit. -/
theorem cost_first (K : Type u) [Field K] {i : ℕ}
    (h : ∀ j < i, σ j = τ j) (e : σ i ≠ τ i) :
    dI (bars K σ) (bars K τ) = ENNReal.ofReal (2 * ε i) :=
  le_antisymm (interleave_prefix K i h).bound (cost_lower K e)

theorem cost_zero_iff (K : Type u) [Field K] :
    dI (bars K σ) (bars K τ) = 0 ↔ σ = τ := by
  constructor
  · intro h
    funext i
    by_contra e
    have a := cost_lower K e
    rw [h] at a
    exact (ENNReal.ofReal_pos.mpr (show 0 < 2 * ε i by linarith [ε_pos i])).not_ge a
  · rintro rfl
    exact edist_self (bars K σ)

end Bounds

section SharedMiddle

/-- Even on lower-envelope representatives the entire family admits a common
middle at half the sampling delay. Both natural transformations may vary. -/
theorem lower_middle (K : Type u) [Field K] (σ τ : Bits) :
    Interleaved (lower (bars K σ)) (lower (bars K τ)) (1/2) :=
  (common_middle K σ τ).toLower

theorem shared_factor (K : Type u) [Field K] (σ τ : Bits) :
    ∃ (f : Arrow (lower (bars K σ)) (lower (bars K τ)) (Lag (1/2)))
      (g : Arrow (lower (bars K τ)) (lower (bars K σ)) (Lag (1/2))),
      ∀ p, (lower (bars K σ)).map (show p ≤ p + 1 from le_add_of_nonneg_right zero_le_one) =
        (g.app (p := p + 1/2) (q := p + 1) (by unfold Lag; linarith)).comp
          (f.app (p := p) (q := p + 1/2) le_rfl) := by
  obtain ⟨_,f,g,u,_⟩ := lower_middle K σ τ
  refine ⟨f,g,?_⟩
  intro p
  apply LinearMap.ext
  intro x
  exact (u (q := p+1/2) le_rfl (by unfold Lag; linarith) (by linarith) x).symm

end SharedMiddle

section WindowTests

variable {h : ℝ}

/-- Nonzero windows are detected by a vector sent from a strictly earlier grade. -/
theorem win_survives {X : ModR K} {t p : ℝ} (hh : 0 < h) (a : t < p)
    (v : X.obj t) (w : X.map (a.trans (lt_add_of_pos_right p hh)).le v ≠ 0) :
    Nontrivial (win (lower X) hh p) := by
  let b := lt_add_of_pos_right p hh
  let z := leg X a v
  let y := (lower X).map b.le z
  have k : y ≠ 0 := by
    intro e
    have l := congrArg (toNow X (p+h)) e
    unfold y z at l
    rw [lower_leg, toNow_leg, map_zero] at l
    exact w l
  exact ⟨⟨⟨y, ⟨z,rfl⟩⟩, 0, fun e => k (congrArg Subtype.val e)⟩⟩

theorem win_vanishes {X : ModR K} {p : ℝ} (hh : 0 < h) (w : ∀ x : X.obj p, x = 0) :
    Subsingleton (win (lower X) hh p) := by
  have z (x : win (lower X) hh p) : x = 0 := by
    apply Subtype.ext
    obtain ⟨_, ⟨y,rfl⟩⟩ := x
    have a := lt_add_of_pos_right p hh
    change (lower X).map a.le y = 0
    rw [lower_factors _ a, LinearMap.comp_apply, w (toNow X p y), map_zero]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

end WindowTests

section WindowRanks

variable {X : ModR K} {p q : ℝ}

/-- A factorisation through a finite-dimensional middle bounds the image rank. -/
theorem finite_middle {U V W : Type u}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) :
    FiniteDimensional K (LinearMap.range (g.comp f)) ∧
      Module.finrank K (LinearMap.range (g.comp f)) ≤ Module.finrank K V := by
  have h := LinearMap.range_comp_le_range f g
  exact ⟨Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans g.finrank_range_le⟩

/-- A positive-length lower window factors through a strictly forward
structure image of the original module. -/
theorem qtame_lower (h : QTame X) : QTame (lower X) := by
  intro p q hpq
  obtain ⟨r,a,b⟩ := exists_between hpq
  letI := h a
  let f := ((X.map a.le).rangeRestrict).comp (toNow X p)
  let g := (leg X b).comp (LinearMap.range (X.map a.le)).subtype
  have w : (lower X).map hpq.le = g.comp f := by
    apply LinearMap.ext
    intro z
    rw [lower_factors X hpq]
    exact (leg_map X a.le b (toNow X p z)).symm
  rw [w]
  exact (finite_middle f g).1

theorem sample_pfd (h : QTame X) {δ : ℝ} (hδ : 0 < δ) (n : ℤ) :
    FiniteDimensional K ((sample X hδ).obj n) :=
  qtame_lower h (show scale hδ n < scale hδ n + δ from lt_add_of_pos_right _ hδ)

theorem win_rank (X : ModR K) (p : ℝ) (h : FiniteDimensional K (X.obj p)) :
    Module.finrank K (win (lower X) one_pos p) ≤ Module.finrank K (X.obj p) := by
  have a : p < p + 1 := lt_add_of_pos_right _ one_pos
  unfold win
  rw [lower_factors X a]
  exact (finite_middle (toNow X p) (leg X a)).2

/-- The actual sampled grade in the unit lattice. -/
def site (i : ℕ) : ℤ := 4 * ((i : ℤ) + 1)

theorem site_real (i : ℕ) : scale one_pos (site i) = centre i := by
  simp [scale, site, centre]

theorem unit_nonzero (K : Type u) [Field K] (σ : Bits) (i : ℕ) (e : σ i = true) :
    Nontrivial (win (lower (bars K σ)) one_pos (centre i)) := by
  let p := centre i - ε i
  have a : p < centre i := by dsimp [p]; linarith [ε_pos i]
  have b : centre i < centre i + 1 := lt_add_of_pos_right _ one_pos
  have c : Active σ p i := by
    simp only [Active, birth, e, p, death, if_true]
    constructor <;> linarith [ε_pos i]
  have d : Active σ (centre i + 1) i := by
    simp only [Active, birth, e, death, if_true]
    constructor <;> linarith [ε_pos i]
  exact win_survives (X := bars K σ) one_pos a (spike K c) (survives K c d (a.trans b).le)

theorem unit_zero (K : Type u) [Field K] (σ : Bits) (i : ℕ) (e : σ i = false) :
    Subsingleton (win (lower (bars K σ)) one_pos (centre i)) := by
  have b : centre i < birth σ i := by simp [birth, e, ε_pos]
  exact win_vanishes one_pos (vanishes (by linarith) (by linarith) b)

/-- The rank at the tested grade is exactly the corresponding bit. -/
theorem sampled_rank (K : Type u) [Field K] (σ : Bits) (i : ℕ) :
    Module.finrank K ((sample (bars K σ) one_pos).obj (site i)) =
      if σ i then 1 else 0 := by
  change Module.finrank K (win (lower (bars K σ)) one_pos (scale one_pos (site i))) = _
  rw [site_real]
  haveI : FiniteDimensional K (win (lower (bars K σ)) one_pos (centre i)) :=
    qtame_lower (qtame K σ) (lt_add_of_pos_right _ one_pos)
  split
  · rename_i e
    have h := (win_rank (bars K σ) (centre i) (pfd K σ _)).trans (rank_le_one K σ _)
    exact le_antisymm h (Module.finrank_pos_iff.mpr (unit_nonzero K σ i e))
  · rename_i e
    exact Module.finrank_zero_iff.mpr (unit_zero K σ i (Bool.eq_false_iff.mpr e))

theorem sampled_iso_iff (K : Type u) [Field K] {σ τ : Bits} :
    Iso (sample (bars K σ) one_pos) (sample (bars K τ) one_pos) ↔ σ = τ := by
  constructor
  · rintro ⟨e,_⟩
    funext i
    have h := (e (site i)).finrank_eq
    rw [sampled_rank, sampled_rank] at h
    cases a : σ i <;> cases b : τ i <;> simp_all
  · rintro rfl
    exact Iso.refl _

end WindowRanks

section Compactness

theorem limits : Tendsto (fun i => ENNReal.ofReal (2 * ε i)) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => ((1:ℝ)/2)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [ε] using ENNReal.tendsto_ofReal ((h.const_mul ((1:ℝ)/32)).const_mul 2)

theorem eventually_agree (σ : Bits) (n : ℕ) :
    ∀ᶠ τ in 𝓝 σ, ∀ i < n, τ i = σ i := by
  have h (i : ℕ) : ∀ᶠ τ in 𝓝 σ, τ i = σ i := by
    have a : ContinuousAt (fun τ : Bits => τ i) σ := (continuous_apply i).continuousAt
    exact a.preimage_mem_nhds (isOpen_discrete ({σ i} : Set Bool) |>.mem_nhds (mem_singleton _))
  exact (eventually_all_finite (Set.finite_Iio n) (p := fun i (τ : Bits) => τ i = σ i)).mpr
    (fun i _ => h i)

def family (K : Type u) [Field K] (σ : Bits) : Obs K := observe (rep K σ)

/-- The whole product space of signs maps continuously to observable classes. -/
theorem family_continuous (K : Type u) [Field K] : Continuous (family K) := by
  apply EMetric.continuous_iff'.mpr
  intro σ r hr
  obtain ⟨n,hn⟩ := (limits.eventually (gt_mem_nhds hr)).exists
  filter_upwards [eventually_agree σ n] with τ hτ
  exact (interleave_prefix K n hτ).bound.trans_lt hn

theorem family_compact (K : Type u) [Field K] : IsCompact (range (family K)) :=
  isCompact_range (family_continuous K)

/-- Even after identifying all pairs at zero distance the family is a closed
embedded copy of binary sequence space. -/
theorem metric_copy (K : Type u) [Field K] :
    Topology.IsClosedEmbedding (fun σ => separate (family K σ)) := by
  have h : Continuous (fun σ => separate (family K σ)) := by
    apply EMetric.continuous_iff'.mpr
    have a := EMetric.continuous_iff'.mp (family_continuous K)
    exact a
  apply h.isClosedEmbedding
  intro σ τ e
  apply (cost_zero_iff K).mp
  change edist (separate (family K σ)) (separate (family K τ)) = 0
  change separate (family K σ) = separate (family K τ) at e
  rw [e, edist_self]

theorem bits_uncountable : Uncountable Bits := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f h
  obtain ⟨n,e⟩ := h (fun i => !(f i i))
  have k := congrFun e n
  change f n n = !(f n n) at k
  cases a : f n n <;> simp [a] at k

theorem sampled_injective (K : Type u) [Field K] :
    Function.Injective (fun σ => sampleClass one_pos (family K σ)) := by
  intro σ τ e
  exact (sampled_iso_iff K).mp ((sampleClass_eq_iff one_pos (rep K σ) (rep K τ)).mp e)

/-- A bijection from all binary sequences to the set of sampled isomorphism classes. -/
def sampleBijection (K : Type u) [Field K] :
    Bits ≃ ↥(sampleClass one_pos '' range (family K)) :=
  Equiv.ofBijective
    (fun σ => ⟨sampleClass one_pos (family K σ), ⟨_, mem_range_self σ, rfl⟩⟩) (by
      constructor
      · intro σ τ h
        exact sampled_injective K (congrArg Subtype.val h)
      · rintro ⟨_, _, ⟨σ,rfl⟩, rfl⟩
        exact ⟨σ,rfl⟩)

/-- Precompactness is compactness of the closure in the ambient space.
At unit scale the sample classes are uncountable. -/
theorem compact_counterexample (K : Type u) [Field K] :
    ∃ A : Set (Obs K), IsCompact A ∧ IsCompact (closure A) ∧
      ¬ (sampleClass one_pos '' A).Countable := by
  refine ⟨range (family K), family_compact K, (family_compact K).closure, ?_⟩
  intro h
  haveI := bits_uncountable
  exact (Uncountable.of_equiv _ (sampleBijection K)).not_countable h.to_subtype

/-- Negation of the necessity assertion for one-parameter q-tame observable modules. -/
theorem necessity_false (K : Type u) [Field K] :
    ¬ ∀ A : Set (Obs K), IsCompact (closure A) →
      ∀ δ : ℝ, ∀ hδ : 0 < δ, (sampleClass hδ '' A).Finite := by
  intro h
  obtain ⟨A,_,ha,hb⟩ := compact_counterexample K
  exact hb (h A ha 1 one_pos).countable

end Compactness

section LocalFailure

/-- Any neighbourhood of any point in the original compact family still
exhibits uncountably many isomorphism classes at the unit test. -/
theorem local_failure (K : Type u) [Field K] (σ : Bits) {r : ℝ≥0∞} (hr : 0 < r) :
    ¬ (sampleClass one_pos '' (range (family K) ∩ {y | edist y (family K σ) < r})).Countable := by
  obtain ⟨n,hn⟩ := (limits.eventually (gt_mem_nhds hr)).exists
  let put (τ : Bits) (i : ℕ) := if i < n then σ i else τ (i-n)
  have inj : Function.Injective put := by
    intro τ υ e
    funext j
    have k := congrFun e (j+n)
    simpa [put] using k
  let A := range (family K) ∩ {y | edist y (family K σ) < r}
  have mem (τ : Bits) : family K (put τ) ∈ A := by
    refine ⟨mem_range_self _, ?_⟩
    have k : ∀ i < n, put τ i = σ i := fun i hi => if_pos hi
    exact (interleave_prefix K n k).bound.trans_lt hn
  let g : Bits → ↥(sampleClass one_pos '' A) := fun τ => ⟨_,⟨_, mem τ, rfl⟩⟩
  have hg : Function.Injective g := fun _ _ e =>
    inj (sampled_injective K (congrArg Subtype.val e))
  haveI := bits_uncountable
  exact fun h => hg.uncountable.not_countable h.to_subtype

end LocalFailure

section Line

theorem common_ball (K : Type u) [Field K] (σ τ : Bits) :
    dI (bars K σ) (bars K τ) < ENNReal.ofReal (1 / 2) := by
  have k := interleave_prefix (σ := σ) (τ := τ) K 0 (fun i hi => (Nat.not_lt_zero i hi).elim)
  apply k.bound.trans_lt
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [ε_small 0])

/-- The one-parameter theorem in a single statement, including dimension,
unbounded support, separation, compactness, the exact sampled ranks, and
the bijection with all binary sequences. -/
theorem line_theorem (K : Type u) [Field K] :
    ∃ V : Bits → QT K,
      (∀ σ p, FiniteDimensional K ((V σ).1.obj p) ∧
        Module.finrank K ((V σ).1.obj p) ≤ 1) ∧
      (∀ σ R, ∃ p, R < p ∧ Nontrivial ((V σ).1.obj p)) ∧
      (∀ σ τ, σ ≠ τ → 0 < dI (V σ).1 (V τ).1) ∧
      IsCompact (range (fun σ => observe (V σ))) ∧
      (∀ σ i, Module.finrank K ((sample (V σ).1 one_pos).obj (site i)) =
        if σ i then 1 else 0) ∧
      Nonempty (Bits ≃ ↥(sampleClass one_pos '' range (fun σ => observe (V σ)))) := by
  refine ⟨rep K, fun σ p => ⟨pfd K σ p, rank_le_one K σ p⟩, unbounded K, ?_,
    family_compact K, sampled_rank K, ⟨sampleBijection K⟩⟩
  intro σ τ e
  exact pos_iff_ne_zero.mpr (fun h => e ((cost_zero_iff K).mp h))

end Line

section Alignment

/-- A positive jump of the bar index can move the phase by arbitrarily little. -/
theorem close_return {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    ∃ (k : ℕ) (m : ℤ), 0 < k ∧ |s * (m : ℝ) - 4 * (k : ℝ)| < d := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (div_pos hd hs)
  obtain ⟨k,hk,_,hw⟩ := Real.exists_nat_abs_mul_sub_round_le (4 / s) (Nat.succ_pos n)
  let m := round ((k : ℝ) * (4 / s))
  refine ⟨k,m,hk,?_⟩
  have h : |(k : ℝ) * (4 / s) - (m : ℝ)| < d / s := by
    apply lt_of_le_of_lt hw
    apply lt_of_le_of_lt _ hn
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have hz := (lt_div_iff₀ hs).mp h
  have eq : ((k : ℝ) * (4 / s) - (m : ℝ)) * s = 4 * (k : ℝ) - s * (m : ℝ) := by
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hs.ne']
    ring
  rw [abs_sub_comm, ← eq, abs_mul, abs_of_pos hs]
  exact hz

/-- Centre of the admissible translation interval for bar i and lattice site n. -/
def offset (z s : ℝ) (x : ℕ × ℤ) := z + s * (x.2 : ℝ) - centre x.1

def shifts (z s : ℝ) (x : ℕ × ℤ) :=
  Icc (offset z s x - ε x.1 / 2) (offset z s x + ε x.1 / 2)

theorem start_shift (z : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ x, shifts z s x ⊆ Icc (-1:ℝ) 5 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((4 - z) / s)
  have h₁ : 4 ≤ z + s * (n : ℝ) := by linarith [(div_lt_iff₀ hs).mp hn]
  let a := (z + s * (n : ℝ) - 4) / 4
  let i := ⌊a⌋₊
  have hi : (i : ℝ) ≤ a := Nat.floor_le (by unfold a; linarith)
  have hj : a < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(i, (n : ℤ)), ?_⟩
  intro t ht
  simp only [shifts, mem_Icc, offset, centre, Int.cast_natCast] at ht
  unfold a at hi hj
  constructor <;> linarith [ε_small i]

theorem next_shift (z : ℝ) {s : ℝ} (hs : 0 < s) (x : ℕ × ℤ) :
    ∃ y : ℕ × ℤ, x.1 < y.1 ∧ shifts z s y ⊆ shifts z s x := by
  obtain ⟨k,m,hk,hw⟩ := close_return hs (show 0 < ε x.1 / 4 by linarith [ε_pos x.1])
  let y : ℕ × ℤ := (x.1 + k, x.2 + m)
  have a : x.1 < y.1 := Nat.lt_add_of_pos_right hk
  refine ⟨y,a,?_⟩
  have hε : ε y.1 ≤ ε x.1 / 2 := by
    have b := ε_anti (show x.1 + 1 ≤ y.1 from a)
    unfold ε at *
    rw [pow_succ] at b
    linarith
  have e : offset z s y = offset z s x + (s * (m : ℝ) - 4 * (k : ℝ)) := by
    simp only [offset, y, centre, Int.cast_add, Nat.cast_add]
    ring
  intro t ht
  simp only [shifts, mem_Icc, e] at ht ⊢
  constructor <;> linarith [(abs_lt.mp hw).1, (abs_lt.mp hw).2]

/-- For any translated lattice, one bounded common translation aligns
infinitely many different bars to within half their own displacement. -/
theorem align (z : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (a : Icc (-1:ℝ) 5) (ι : ℕ → ℕ) (n : ℕ → ℤ), StrictMono ι ∧
      ∀ j, |z + s * (n j : ℝ) - a.val - centre (ι j)| ≤ ε (ι j) / 2 := by
  obtain ⟨x,hx⟩ := start_shift z hs
  choose step hstep hsub using next_shift z hs
  let u : ℕ → ℕ × ℤ := Nat.rec x (fun _ y => step y)
  have h (j : ℕ) : shifts z s (u (j+1)) ⊆ shifts z s (u j) := hsub (u j)
  have w (j : ℕ) : (shifts z s (u j)).Nonempty := by
    exact ⟨offset z s (u j), by
      simp only [shifts, mem_Icc]
      constructor <;> linarith [ε_pos (u j).1]⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j => shifts z s (u j)) h w isCompact_Icc (fun _ => isClosed_Icc)
  have k := mem_iInter.mp ha
  refine ⟨⟨a,hx (k 0)⟩, fun j => (u j).1, fun j => (u j).2,
    strictMono_nat_of_lt_succ (fun j => hstep (u j)), ?_⟩
  intro j
  have b := k j
  simp only [shifts, mem_Icc, offset] at b
  rw [abs_le]
  constructor <;> linarith

end Alignment

section Translations

variable {X Y : ModR K} {t d : ℝ}

/-- Real translation, so an interval born at p is now born at p+a. -/
abbrev move (a : ℝ) (X : ModR K) : ModR K where
  obj p := X.obj (p - a)
  map {p q} h := X.map (show p - a ≤ q - a by linarith)
  ident _ := X.ident _
  comp _ _ := X.comp _ _

theorem Iso.move (a : ℝ) (h : Iso X Y) : Iso (move a X) (move a Y) := by
  obtain ⟨e,he⟩ := h
  refine ⟨fun p => e (p - a), ?_⟩
  intro p q k x
  exact he (show p - a ≤ q - a by linarith) x

theorem moved_qt (a : ℝ) (h : QTame X) : QTame (move a X) := by
  intro p q hpq
  exact h (show p - a < q - a by linarith)

def Arrow.move (f : Arrow X Y (Lag t)) {a b : ℝ} (h : t + (b-a) ≤ d) :
    Arrow (move a X) (move b Y) (Lag d) where
  app {p q} k := f.app (p := p - a) (q := q - b) (by unfold Lag at k ⊢; linarith)
  comm _ _ _ _ x := f.comm _ _ _ _ x

theorem moved_interleaving (a b : ℝ) (h : Interleaved X Y t) :
    Interleaved (move a X) (move b Y) (t + |a-b|) := by
  obtain ⟨ht,f,g,u,v⟩ := h
  have l : t + (b-a) ≤ t + |a-b| := by linarith [neg_le_abs (a-b)]
  have r : t + (a-b) ≤ t + |a-b| := by linarith [le_abs_self (a-b)]
  refine ⟨add_nonneg ht (abs_nonneg _), f.move l, g.move r, ?_, ?_⟩
  · intro p q s c e k x
    unfold Lag at c e
    exact u (p := p-a) (q := q-b) (r := s-a)
      (by unfold Lag; linarith) (by unfold Lag; linarith) (by linarith) x
  · intro p q s c e k x
    unfold Lag at c e
    exact v (p := p-b) (q := q-a) (r := s-b)
      (by unfold Lag; linarith) (by unfold Lag; linarith) (by linarith) x

abbrev Parameters := (Icc (-1:ℝ) 5) × Bits

def spread (K : Type u) [Field K] (x : Parameters) : Obs K :=
  observe ⟨move x.1.val (bars K x.2), moved_qt x.1.val (qtame K x.2)⟩

theorem spread_continuous (K : Type u) [Field K] : Continuous (spread K) := by
  apply EMetric.continuous_iff'.mpr
  intro x r hr
  obtain ⟨d,_,hd,hd'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  have dp := ENNReal.ofReal_pos.mp hd
  have hp : 0 < d / 2 := by linarith
  obtain ⟨n,hn⟩ := (limits.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp))).exists
  have hn' := (ENNReal.ofReal_lt_ofReal_iff hp).mp hn
  have hs : ∀ᶠ y : Parameters in 𝓝 x, ∀ i < n, y.2 i = x.2 i :=
    (continuous_snd.continuousAt.tendsto (x := x)).eventually (eventually_agree x.2 n)
  have ha : ∀ᶠ y : Parameters in 𝓝 x, |y.1.val - x.1.val| < d/2 := by
    have h : Continuous (fun y : Parameters => |y.1.val - x.1.val|) :=
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa using hp))
  filter_upwards [hs,ha] with y hy hq
  refine (moved_interleaving y.1.val x.1.val (interleave_prefix K n hy)).bound.trans_lt ?_
  apply lt_trans _ hd'
  exact (ENNReal.ofReal_lt_ofReal_iff dp).mpr (by linarith)

theorem spread_compact (K : Type u) [Field K] : IsCompact (range (spread K)) :=
  isCompact_range (spread_continuous K)

end Translations

section AllLattices

variable {s h : ℝ}

/-- Smoothing length h and lattice spacing s are independent.
The grade of the n-th sample is z+s*n. -/
abbrev affineSample (z : ℝ) (hs : 0 < s) (hh : 0 < h) (X : ModR K) :=
  lattice (move (-z) (smooth (lower X) hh)) hs

def affineClass (z : ℝ) (hs : 0 < s) (hh : 0 < h) (x : Obs K) : Classes K :=
  Quotient.lift (fun X : QT K => Quotient.mk (isoSetoid K ℤ) (affineSample z hs hh X.1))
    (fun _ _ w => Quotient.sound
      (((ObsIso.lower w).smooth hh).move (-z) |>.lattice hs)) x.cls

theorem affine_eq_iff (z : ℝ) (hs : 0 < s) (hh : 0 < h) (X Y : QT K) :
    affineClass z hs hh (observe X) = affineClass z hs hh (observe Y) ↔
      Iso (affineSample z hs hh X.1) (affineSample z hs hh Y.1) :=
  ⟨fun w => Quotient.exact w, fun w => Quotient.sound w⟩

end AllLattices

section MetricRobustness

variable {X Y : ModR K} {s h : ℝ} {i : ℕ}

theorem exists_interleaving {d : ℝ} (hd : dI X Y < ENNReal.ofReal d) :
    ∃ t, t < d ∧ Interleaved X Y t := by
  by_contra! hn
  apply hd.not_ge
  exact le_iInf fun t => le_iInf fun h =>
    ENNReal.ofReal_le_ofReal (le_of_not_gt (fun e => hn t e h))

theorem win_killed {p r : ℝ} (hh : 0 < h) (a : p ≤ r) (b : r < p + h)
    (w : ∀ x : X.obj p, X.map a x = 0) : Subsingleton (win (lower X) hh p) := by
  have z (x : win (lower X) hh p) : x = 0 := by
    apply Subtype.ext
    obtain ⟨_, ⟨v,rfl⟩⟩ := x
    have k := lt_add_of_pos_right p hh
    change (lower X).map k.le v = 0
    rw [lower_factors _ k]
    change leg X k (toNow X p v) = 0
    rw [← leg_map X a b, w, map_zero]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

/-- A robust detector. Each tested bit survives arbitrary perturbations below
the indicated radius, even for a nearby diagram of unrelated form. -/
theorem robust_detect (σ : Bits) (hh : 0 < h) (hu : h ≤ 1)
    {a p : ℝ} (w : |p - a - centre i| ≤ ε i / 2)
    (hd : dI (move a (bars K σ)) Y < ENNReal.ofReal (min (h/4) (ε i/2))) :
    Nontrivial (win (lower Y) hh p) ↔ σ i = true := by
  obtain ⟨u,hu',hu0,f,g,v,w'⟩ := exists_interleaving hd
  obtain ⟨uh,ue⟩ := lt_min_iff.mp hu'
  obtain ⟨wl,wu⟩ := abs_le.mp w
  have t0 := ε_pos i
  have t1 := ε_small i
  constructor
  · intro hn
    by_contra e
    have he : p+u-a < birth σ i := by simp only [birth, if_neg e]; linarith
    have z : ∀ x : (move a (bars K σ)).obj (p+u), x = 0 :=
      vanishes (by linarith) (by linarith) he
    have ha : p ≤ p + h/2 := by linarith
    have hb : p + h/2 < p + h := by linarith
    have kill (x : Y.obj p) : Y.map ha x = 0 := by
      have hg : Lag u p (p+u) := le_rfl
      have hf : Lag u (p+u) (p+h/2) := by unfold Lag; linarith
      rw [← w' hg hf ha, z (g.app hg x), map_zero]
    exact (not_nontrivial_iff_subsingleton.mpr (win_killed hh ha hb kill)) hn
  · intro e
    let t := centre i - ε i + a
    have b : t + u < p := by dsimp [t]; linarith
    have c : Active σ (t - a) i := by
      simp only [Active, birth, death, e, if_true, t]
      constructor <;> linarith
    have d : Active σ (p + h + u - a) i := by
      simp only [Active, birth, death, e, if_true]
      constructor <;> linarith
    have h₁ : Lag u t (t+u) := le_rfl
    have h₂ : Lag u t (p+h) := by unfold Lag; linarith
    have h₃ : Lag u (p+h) (p+h+u) := le_rfl
    have h₄ : t ≤ p+h+u := by linarith
    apply win_survives hh b (f.app h₁ (spike K c))
    intro he
    have z := f.comm (le_refl t) h₂ h₁ h₂ (spike K c)
    rw [Diagram.ident, he] at z
    have j := v h₂ h₃ h₄ (spike K c)
    rw [z, map_zero] at j
    exact survives K c d (by linarith) j.symm

theorem zero_detect (σ : Bits) (hh : 0 < h) (hu : h ≤ 1)
    {a p : ℝ} (w : |p - a - centre i| ≤ ε i / 2)
    (hd : dI (move a (bars K σ)) Y = 0) :
    Nontrivial (win (lower Y) hh p) ↔ σ i = true := by
  apply robust_detect σ hh hu w
  rw [hd, ENNReal.ofReal_pos, lt_min_iff]
  constructor <;> linarith [ε_pos i]

end MetricRobustness

section Simultaneous

abbrev Spaced (K : Type u) [Field K] := SeparationQuotient (QT K)

def metricFamily (K : Type u) [Field K] (x : Parameters) : Spaced K := separate (spread K x)

theorem metricFamily_compact (K : Type u) [Field K] :
    IsCompact (range (metricFamily K)) := by
  apply isCompact_range
  apply EMetric.continuous_iff'.mpr
  have h := EMetric.continuous_iff'.mp (spread_continuous K)
  exact h

variable {s h : ℝ}

/-- The detector still works if an arbitrary zero-distance representative is
chosen for each module. This does not require the global separation theorem. -/
theorem all_lattices (K : Type u) [Field K] (z : ℝ) (hs : 0 < s) (hh : 0 < h) (hu : h ≤ 1)
    (P : Parameters → QT K)
    (hp : ∀ x, dI (move x.1.val (bars K x.2)) (P x).1 = 0) :
    ∃ f : Bits → Parameters, Function.Injective
      (fun σ => affineClass z hs hh (observe (P (f σ)))) := by
  obtain ⟨a,ι,n,hi,hw⟩ := align z hs
  let F (σ : Bits) := Function.extend ι σ (fun _ => false)
  let m (σ : Bits) : Parameters := (a, F σ)
  refine ⟨m, ?_⟩
  intro σ τ e
  obtain ⟨v,_⟩ := (affine_eq_iff z hs hh (P (m σ)) (P (m τ))).mp e
  funext j
  have w : |scale hs (n j) - -z - a.val - centre (ι j)| ≤ ε (ι j) / 2 := by
    have q : scale hs (n j) - -z = z + s * (n j : ℝ) := by simp [scale, add_comm]
    rw [q]
    exact hw j
  have r : F σ (ι j) = F τ (ι j) := by
    apply Bool.eq_iff_iff.mpr
    rw [← zero_detect (F σ) hh hu w (hp (m σ)), ← zero_detect (F τ) hh hu w (hp (m τ))]
    exact (v (n j)).toEquiv.nontrivial_congr
  simpa only [F, hi.injective.extend_apply] using r

/-- One compact family works simultaneously for every translated lattice of
every positive spacing and for every positive smoothing length at most one. -/
theorem simultaneous_counterexample (K : Type u) [Field K] :
    ∃ A : Set (Obs K), IsCompact A ∧
      ∀ (z s h : ℝ) (hs : 0 < s) (hh : 0 < h), h ≤ 1 →
        ¬ (affineClass z hs hh '' A).Countable := by
  refine ⟨range (spread K), spread_compact K, ?_⟩
  intro z s h hs hh hu hc
  let P (x : Parameters) : QT K := ⟨move x.1.val (bars K x.2), moved_qt _ (qtame K x.2)⟩
  obtain ⟨f,hf⟩ := all_lattices K z hs hh hu P (fun x => edist_self (P x).1)
  haveI := bits_uncountable
  let g : Bits → ↥(affineClass z hs hh '' range (spread K)) :=
    fun σ => ⟨_, ⟨_, mem_range_self (f σ), rfl⟩⟩
  have hg : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
  exact hg.uncountable.not_countable hc.to_subtype

/-- Such choices of representatives exist by surjectivity of the quotient map. -/
theorem representatives (K : Type u) [Field K] :
    ∃ f : Spaced K → QT K, ∀ y, SeparationQuotient.mk (f y) = y := by
  exact ⟨Function.surjInv SeparationQuotient.surjective_mk,
    Function.surjInv_eq SeparationQuotient.surjective_mk⟩

/-- A second formulation in the genuine extended metric quotient.
Any section of the quotient map gives uncountably many sample classes.
In particular the conclusion cannot be avoided by selecting other representatives. -/
theorem metric_counterexample (K : Type u) [Field K] :
    ∃ A : Set (Spaced K), IsCompact A ∧ IsCompact (closure A) ∧
      ∀ f : Spaced K → QT K, (∀ y, SeparationQuotient.mk (f y) = y) →
      ∀ (z s h : ℝ) (hs : 0 < s) (hh : 0 < h), h ≤ 1 →
        ¬ ((fun y => affineClass z hs hh (observe (f y))) '' A).Countable := by
  refine ⟨range (metricFamily K), metricFamily_compact K, (metricFamily_compact K).closure, ?_⟩
  intro f hf z s h hs hh hu hc
  let P (x : Parameters) : QT K := f (metricFamily K x)
  have hp (x : Parameters) : dI (move x.1.val (bars K x.2)) (P x).1 = 0 := by
    change edist (metricFamily K x) (SeparationQuotient.mk (f (metricFamily K x))) = 0
    rw [hf, edist_self]
  obtain ⟨g,hg⟩ := all_lattices K z hs hh hu P hp
  haveI := bits_uncountable
  let b : Bits → ↥((fun y => affineClass z hs hh (observe (f y))) '' range (metricFamily K)) :=
    fun σ => ⟨_, ⟨_, mem_range_self (g σ), rfl⟩⟩
  have hb : Function.Injective b := fun _ _ e => hg (congrArg Subtype.val e)
  exact hb.uncountable.not_countable hc.to_subtype

end Simultaneous

section SameScale

/-- Translation by zero is a natural isomorphism. -/
theorem move_zero_iso (X : ModR K) : Iso (move 0 X) X := by
  have a (p : ℝ) : p - 0 ≤ p := by simp
  have b (p : ℝ) : p ≤ p - 0 := by simp
  let e (p : ℝ) : X.obj (p - 0) ≃ₗ[K] X.obj p :=
    { X.map (a p) with
      invFun := X.map (b p)
      left_inv := fun x => (X.comp (a p) (b p) x).trans (X.ident _ x)
      right_inv := fun x => (X.comp (b p) (a p) x).trans (X.ident _ x) }
  refine ⟨e,?_⟩
  intro p q k x
  change X.map (a q) (X.map (show p - 0 ≤ q - 0 by simpa using k) x) =
    X.map k (X.map (a p) x)
  rw [X.comp, X.comp]

theorem same_scale {δ : ℝ} (hδ : 0 < δ) :
    (affineClass 0 hδ hδ : Obs K → Classes K) = sampleClass hδ := by
  funext x
  obtain ⟨x⟩ := x
  obtain ⟨V,rfl⟩ := Quotient.exists_rep x
  apply Quotient.sound
  change Iso (affineSample 0 hδ hδ V.1) (sample V.1 hδ)
  unfold affineSample sample
  rw [neg_zero]
  exact (move_zero_iso _).lattice hδ

/-- In the original equal-scale test even an arbitrarily fine sequence of
scales fails on this one compact family. -/
theorem every_fine_scale (K : Type u) [Field K] :
    ∃ A : Set (Obs K), IsCompact A ∧
      ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → ¬ (sampleClass hδ '' A).Countable := by
  obtain ⟨A,hA,h⟩ := simultaneous_counterexample K
  refine ⟨A,hA,?_⟩
  intro δ hδ hd
  rw [← same_scale hδ]
  exact h 0 δ δ hδ hδ hd

end SameScale

end PTG.Compact
end

#print axioms PTG.Compact.interleaved_iff
#print axioms PTG.Compact.dI_triangle
#print axioms PTG.Compact.obsIso_iff_nested
#print axioms PTG.Compact.obsIso_iff_lower
#print axioms PTG.Compact.ObsIso.sample
#print axioms PTG.Compact.Interleaved.toLower
#print axioms PTG.Compact.barcode_iso
#print axioms PTG.Compact.pfd
#print axioms PTG.Compact.rank_le_one
#print axioms PTG.Compact.qtame
#print axioms PTG.Compact.interleave_bits_iff
#print axioms PTG.Compact.common_middle
#print axioms PTG.Compact.lower_middle
#print axioms PTG.Compact.shared_factor
#print axioms PTG.Compact.common_ball
#print axioms PTG.Compact.cost_first
#print axioms PTG.Compact.cost_zero_iff
#print axioms PTG.Compact.sample_pfd
#print axioms PTG.Compact.sampled_rank
#print axioms PTG.Compact.sampled_iso_iff
#print axioms PTG.Compact.family_compact
#print axioms PTG.Compact.metric_copy
#print axioms PTG.Compact.sampleBijection
#print axioms PTG.Compact.compact_counterexample
#print axioms PTG.Compact.necessity_false
#print axioms PTG.Compact.local_failure
#print axioms PTG.Compact.line_theorem
#print axioms PTG.Compact.align
#print axioms PTG.Compact.spread_compact
#print axioms PTG.Compact.robust_detect
#print axioms PTG.Compact.all_lattices
#print axioms PTG.Compact.simultaneous_counterexample
#print axioms PTG.Compact.representatives
#print axioms PTG.Compact.metric_counterexample
#print axioms PTG.Compact.same_scale
#print axioms PTG.Compact.every_fine_scale
