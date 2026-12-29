import PTGInterpolation
import Mathlib.Analysis.Convex.Function

/-!
# Reconstructing image spaces between two slices

A middle rectangle takes both of its inputs from the earlier source
rectangles and retains both output coordinates at the later targets.
The induced factorization is onto followed by one-to-one.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]
variable {h : ℝ}

namespace Squares

variable {S U V : Type u} [AddCommGroup S] [AddCommGroup U] [AddCommGroup V]
  [Module k S] [Module k U] [Module k V]

def rangeEquiv (f : S →ₗ[k] U) (g : U →ₗ[k] V) (T : S →ₗ[k] V)
    (hf : Surjective f) (hg : Injective g) (fac : ∀ x, T x = g (f x)) :
    U ≃ₗ[k] T.range := by
  have hg' : ∀ y, g y ∈ T.range := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, fac x⟩
  refine LinearEquiv.ofBijective (g.codRestrict T.range hg') ⟨?_, ?_⟩
  · intro x y he
    exact hg (congrArg Subtype.val he)
  · rintro ⟨_, x, rfl⟩
    exact ⟨f x, Subtype.ext (fac x).symm⟩

variable (W : Twin.{u,u} d k h) {A B Q C D : Frame d h}

theorem move_column (a : Moves A Q) (x : W.obj A.i × W.obj A.j) :
    W.transport a ((W.T A).rangeRestrict x) =
      (W.T Q).rangeRestrict ((W.arr a.i).prodMap (W.arr a.j) x) :=
  Subtype.ext (square W a x).symm

theorem reach_back {z w : Node d} (e : z = w) : reach h w z := by
  subst w
  exact reach_refl _ _

def merge (a : Moves A Q) (b : Moves B Q) :
    (W.T A).range × (W.T B).range →ₗ[k] (W.T Q).range :=
  (W.transport a).coprod (W.transport b)

def branch (c : Moves Q C) (f : Moves Q D) :
    (W.T Q).range →ₗ[k] (W.T C).range × (W.T D).range :=
  (W.transport c).prod (W.transport f)

theorem merge_onto (a : Moves A Q) (b : Moves B Q) (ha : A.i = Q.i) (hb : B.j = Q.j) :
    Surjective (merge W a b) := by
  rintro ⟨_, ⟨x, y⟩, rfl⟩
  obtain ⟨s, hs⟩ := (arr_bijective W a.i (reach_back ha)).surjective x
  obtain ⟨t, ht⟩ := (arr_bijective W b.j (reach_back hb)).surjective y
  refine ⟨((W.T A).rangeRestrict (s,0), (W.T B).rangeRestrict (0,t)), ?_⟩
  change W.transport a ((W.T A).rangeRestrict (s,0)) +
    W.transport b ((W.T B).rangeRestrict (0,t)) = (W.T Q).rangeRestrict (x,y)
  rw [move_column, move_column, ← map_add]
  simp only [LinearMap.prodMap_apply, map_zero, hs, ht, Prod.mk_add_mk,
    add_zero, zero_add]

theorem branch_injective (c : Moves Q C) (f : Moves Q D) (hc : C.l = Q.l) (hf : D.m = Q.m) :
    Injective (branch W c f) := by
  intro x y hxy
  apply Subtype.ext
  apply Prod.ext
  · exact (arr_bijective W c.l (reach_back hc.symm)).injective
      (congrArg (fun z => z.1.val.1) hxy)
  · exact (arr_bijective W f.m (reach_back hf.symm)).injective
      (congrArg (fun z => z.2.val.2) hxy)

def resquare (a : Moves A Q) (b : Moves B Q) (c : Moves Q C) (f : Moves Q D) :
    (W.T A).range × (W.T B).range →ₗ[k] (W.T C).range × (W.T D).range :=
  block (W.transport (moves_trans W.delay a c)) (W.transport (moves_trans W.delay b c))
    (W.transport (moves_trans W.delay a f)) (W.transport (moves_trans W.delay b f))

theorem resquare_apply (a : Moves A Q) (b : Moves B Q) (c : Moves Q C) (f : Moves Q D)
    (x : (W.T A).range × (W.T B).range) :
    resquare W a b c f x = branch W c f (merge W a b x) := by
  apply Prod.ext
  · change W.transport (moves_trans W.delay a c) x.1 + W.transport (moves_trans W.delay b c) x.2 =
      W.transport c (W.transport a x.1 + W.transport b x.2)
    rw [map_add, W.transport_comp a c (moves_trans W.delay a c),
      W.transport_comp b c (moves_trans W.delay b c)]
  · change W.transport (moves_trans W.delay a f) x.1 + W.transport (moves_trans W.delay b f) x.2 =
      W.transport f (W.transport a x.1 + W.transport b x.2)
    rw [map_add, W.transport_comp a f (moves_trans W.delay a f),
      W.transport_comp b f (moves_trans W.delay b f)]

def resquareEquiv (a : Moves A Q) (b : Moves B Q) (c : Moves Q C) (f : Moves Q D)
    (ha : A.i = Q.i) (hb : B.j = Q.j) (hc : C.l = Q.l) (hf : D.m = Q.m) :
    (W.T Q).range ≃ₗ[k] (resquare W a b c f).range :=
  rangeEquiv (merge W a b) (branch W c f) _ (merge_onto W a b ha hb)
    (branch_injective W c f hc hf) (resquare_apply W a b c f)

theorem diamond {E : Frame d h} (a : Moves A B) (b : Moves B E)
    (c : Moves A C) (f : Moves C E) (x : (W.T A).range) :
    W.transport b (W.transport a x) = W.transport f (W.transport c x) :=
  (W.transport_comp a b (moves_trans W.delay a b) x).trans
    (W.transport_comp c f (moves_trans W.delay a b) x).symm

end Squares
end TensorTDA.R3.Interpolation
end

/-!
# Coherence under restriction to every subinterval

Take the chosen comparison between the slices at a and b. Interpolating
it again at local time u-a recovers the original slice at u, naturally
both in the spatial parameters and for every compatible change of time.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]
open Grid
variable {h : ℝ} {X Y : Grid d k}

structure Arc (h : ℝ) where
  a : ℝ
  b : ℝ
  ha : a ∈ Icc 0 h
  hb : b ∈ Icc 0 h
  le : a ≤ b

namespace Arc
variable (A : Arc h)

abbrev Pt := ↥(Icc A.a A.b)
def len := A.b - A.a
def dt (u : A.Pt) := u.val - A.a
def rest (u : A.Pt) := A.len - A.dt u

theorem globalTime (u : A.Pt) : u.val ∈ Icc 0 h :=
  ⟨A.ha.1.trans u.property.1, u.property.2.trans A.hb.2⟩

theorem localTime (u : A.Pt) : A.dt u ∈ Icc 0 A.len :=
  ⟨sub_nonneg.mpr u.property.1, sub_le_sub u.property.2 le_rfl⟩

theorem right_dist (u : A.Pt) : A.rest u = A.b - u.val := by
  unfold rest len dt
  ring

def sublink (F : Link h X Y) : Link A.len (F.image A.ha) (F.image A.hb) :=
  F.compare A.ha A.hb (abs_of_nonneg (sub_nonneg.mpr A.le)).le

def center (u : A.Pt) (p : Grade d) := frame p u.val (A.globalTime u)
def inL (u : A.Pt) (p : Grade d) := frame (p - diag d (A.dt u)) A.a A.ha
def inR (u : A.Pt) (p : Grade d) := frame (p - diag d (A.rest u)) A.b A.hb
def outL (u : A.Pt) (p : Grade d) := frame (p + diag d (A.dt u)) A.a A.ha
def outR (u : A.Pt) (p : Grade d) := frame (p + diag d (A.rest u)) A.b A.hb

theorem fromL (u : A.Pt) (p : Grade d) : Moves (A.inL u p) (A.center u p) := by
  apply frame_moves
  intro i
  change p i - (u.val - A.a) + |u.val - A.a| ≤ p i
  rw [abs_of_nonneg (sub_nonneg.mpr u.property.1), sub_add_cancel]

theorem fromR (u : A.Pt) (p : Grade d) : Moves (A.inR u p) (A.center u p) := by
  apply frame_moves
  intro i
  change p i - A.rest u + |u.val - A.b| ≤ p i
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr u.property.2), right_dist, sub_add_cancel]

theorem toL (u : A.Pt) (p : Grade d) : Moves (A.center u p) (A.outL u p) := by
  apply frame_moves
  intro i
  change p i + |A.a - u.val| ≤ p i + (u.val - A.a)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr u.property.1)]

theorem toR (u : A.Pt) (p : Grade d) : Moves (A.center u p) (A.outR u p) := by
  apply frame_moves
  intro i
  change p i + |A.b - u.val| ≤ p i + A.rest u
  rw [abs_of_nonneg (sub_nonneg.mpr u.property.2), right_dist]

theorem inL_eq (u : A.Pt) (p : Grade d) : (A.inL u p).i = (A.center u p).i := by
  refine Prod.ext rfl ?_
  funext i
  change p i - (u.val - A.a) - A.a = p i - u.val
  ring

theorem inR_eq (u : A.Pt) (p : Grade d) : (A.inR u p).j = (A.center u p).j := by
  refine Prod.ext rfl ?_
  funext i
  change p i - A.rest u - (h - A.b) = p i - (h - u.val)
  rw [right_dist]
  ring

theorem outL_eq (u : A.Pt) (p : Grade d) : (A.outL u p).l = (A.center u p).l := by
  refine Prod.ext rfl ?_
  funext i
  change p i + (u.val - A.a) + A.a = p i + u.val
  ring

theorem outR_eq (u : A.Pt) (p : Grade d) : (A.outR u p).m = (A.center u p).m := by
  refine Prod.ext rfl ?_
  funext i
  change p i + A.rest u + (h - A.b) = p i + (h - u.val)
  rw [right_dist]
  ring

variable (F : Link h X Y)

/-- The resquared block is definitionally the block for the new comparison. -/
theorem sub_block (u : A.Pt) (p : Grade d) :
    (A.sublink F).twin.T (frame p (A.dt u) (A.localTime u)) =
      Squares.resquare F.twin (A.fromL u p) (A.fromR u p) (A.toL u p) (A.toR u p) :=
  rfl

def squareIso (W : Twin.{u,u} d k h) (Q : Frame d h) (U : ModuleCat.{u} k)
    (f : W.obj Q.i × W.obj Q.j →ₗ[k] U) (g : U →ₗ[k] W.obj Q.l × W.obj Q.m)
    (hf : Surjective f) (hg : Injective g) (fac : ∀ x, W.T Q x = g (f x)) :
    U ≃ₗ[k] (W.T Q).range :=
  Squares.rangeEquiv f g (W.T Q) hf hg fac

def fibreIso (u : A.Pt) (p : Grade d) :
    (F.image (A.globalTime u)).obj p ≃ₗ[k]
      ((A.sublink F).twin.T (frame p (A.dt u) (A.localTime u))).range :=
  squareIso (A.sublink F).twin (frame p (A.dt u) (A.localTime u))
    ((F.image (A.globalTime u)).obj p)
    (Squares.merge F.twin (A.fromL u p) (A.fromR u p))
    (Squares.branch F.twin (A.toL u p) (A.toR u p))
    (Squares.merge_onto F.twin (A.fromL u p) (A.fromR u p) (A.inL_eq u p) (A.inR_eq u p))
    (Squares.branch_injective F.twin (A.toL u p) (A.toR u p) (A.outL_eq u p) (A.outR_eq u p))
    (Squares.resquare_apply F.twin (A.fromL u p) (A.fromR u p) (A.toL u p) (A.toR u p))

def recover (u : A.Pt) :
    Iso (F.image (A.globalTime u)) ((A.sublink F).image (A.localTime u)) where
  app p := A.fibreIso F u p
  nat {p q} a x := by
    apply Subtype.ext
    apply Prod.ext
    · exact Squares.diamond F.twin (stationary (A.globalTime u) a) (A.toL u q)
        (A.toL u p) (stationary A.ha (up_mono a (A.dt u))) x
    · exact Squares.diamond F.twin (stationary (A.globalTime u) a) (A.toR u q)
        (A.toR u p) (stationary A.hb (up_mono a (A.rest u))) x

theorem local_delay {e : ℝ} (u v : A.Pt) (he : |v.val-u.val| ≤ e) :
    |A.dt v - A.dt u| ≤ e := by
  unfold dt
  rwa [sub_sub_sub_cancel_right]

/-- The recovery isomorphisms also intertwine comparisons across time. -/
theorem recover_move {p q : Grade d} {e : ℝ} (u v : A.Pt)
    (he : |v.val-u.val| ≤ e) (a : Gap e p q) (x : (F.image (A.globalTime u)).obj p) :
    (A.recover F v).app q ((F.move (A.globalTime u) (A.globalTime v) he).app a x) =
      ((A.sublink F).move (A.localTime u) (A.localTime v) (A.local_delay u v he)).app a
        ((A.recover F u).app p x) := by
  let m := mobile (A.localTime u) (A.localTime v) (A.local_delay u v he) a
  apply Subtype.ext
  apply Prod.ext
  · exact Squares.diamond F.twin (mobile (A.globalTime u) (A.globalTime v) he a)
      (A.toL v q) (A.toL u p) (stationary A.ha (reach_same m.l)) x
  · exact Squares.diamond F.twin (mobile (A.globalTime u) (A.globalTime v) he a)
      (A.toR v q) (A.toR u p) (stationary A.hb (reach_same m.m)) x

theorem pair_reindexed {l t s : ℝ} {P Q : Grid d k} (G : Link l P Q)
    (ht : t ∈ Icc 0 l) (hs : s ∈ Icc 0 l) (eq : s = l-t) :
    (G.image ht).mass + (G.image hs).mass ≤ P.mass + Q.mass := by
  subst s
  exact G.image_mass_pair ht

theorem pair (u v : A.Pt) (huv : u.val + v.val = A.a + A.b) :
    (F.image (A.globalTime u)).mass + (F.image (A.globalTime v)).mass ≤
      (F.image A.ha).mass + (F.image A.hb).mass := by
  have eq : A.dt v = A.len - A.dt u := by unfold dt len; linarith only [huv]
  rw [(A.recover F u).mass_eq, (A.recover F v).mass_eq]
  exact pair_reindexed (A.sublink F) (A.localTime u) (A.localTime v) eq

end Arc
end TensorTDA.R3.Interpolation
end

/-!
# Convexity of the mass of the image interpolation

For each chord, any positive violation of convexity can be doubled by
reflecting the nearer endpoint. Boundedness makes this impossible.
-/

noncomputable section
namespace TensorTDA.R3.Interpolation
open TensorTDA.R2.Mass TensorTDA.R2.Mass.Twin
open MeasureTheory Module Function Set
universe u
variable {d : ℕ} {k : Type u} [Field k]

variable {h : ℝ}

/-- A bounded nonnegative midpoint-convex function on a compact interval is convex.
The proof uses a supremum of chord errors and needs no regularity hypotheses. -/
theorem convex_of_mid {f : ℝ → ℝ} (B : ℝ) (bound : ∀ t ∈ Icc 0 h, f t ∈ Icc 0 B)
    (half : ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, 2 * f ((s+t)/2) ≤ f s + f t) :
    ConvexOn ℝ (Icc 0 h) f := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let point (t : ℝ) := (1-t)*x + t*y
  let err (t : ℝ) := f (point t) - ((1-t)*f x + t*f y)
  let E := err '' Icc (0 : ℝ) 1
  have mem (t : ℝ) (ht : t ∈ Icc 0 1) : point t ∈ Icc 0 h :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) h) hx hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith only [ha, hab]⟩
  have elem : err b ∈ E := mem_image_of_mem _ ht
  have bdd : BddAbove E := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, h₁, rfl⟩
    exact (sub_le_self _ (add_nonneg
      (mul_nonneg (sub_nonneg.mpr h₁.2) (bound x hx).1)
      (mul_nonneg h₁.1 (bound y hy).1))).trans (bound _ (mem t h₁)).2
  have small : sSup E ≤ sSup E / 2 := by
    apply csSup_le ⟨_, elem⟩
    rintro _ ⟨t, h₁, rfl⟩
    rcases le_total (2*t) 1 with hl | hr
    · have hc : 2*t ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [h₁.1], hl⟩
      have up := le_csSup bdd (show err (2*t) ∈ E from mem_image_of_mem _ hc)
      have H := half x hx _ (mem (2*t) hc)
      have mid : (x + point (2*t))/2 = point t := by unfold point; ring
      rw [mid] at H
      unfold err at up ⊢
      linarith only [up, H]
    · have hc : 2*t-1 ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr, by linarith only [h₁.2]⟩
      have up := le_csSup bdd (show err (2*t-1) ∈ E from mem_image_of_mem _ hc)
      have H := half y hy _ (mem (2*t-1) hc)
      have mid : (y + point (2*t-1))/2 = point t := by unfold point; ring
      rw [mid] at H
      unfold err at up ⊢
      linarith only [up, H]
  have nonpos : err b ≤ 0 := (le_csSup bdd elem).trans (by linarith only [small])
  rw [show a = 1-b by linarith only [hab]]
  exact sub_nonpos.mp nonpos

namespace Grid.Link

variable {X Y : Grid d k} (F : Link h X Y)

def profile (t : ℝ) := total d k (F.curve t)

theorem profile_at {t : ℝ} (ht : t ∈ Icc 0 h) : F.profile t = (F.image ht).mass := by
  rw [profile, F.curve_at ht, total_cls]

theorem profile_bound (t : ℝ) (ht : t ∈ Icc 0 h) : F.profile t ∈ Icc 0 (X.mass + Y.mass) := by
  rw [F.profile_at ht]
  exact ⟨(F.image ht).mass_nonneg, (le_add_of_nonneg_right
    (F.image (opposite ht)).mass_nonneg).trans (F.image_mass_pair ht)⟩

/-- Every subinterval has its own complementary-time estimate. -/
theorem profile_pair {a b u v : ℝ} (ha : a ∈ Icc 0 h) (hb : b ∈ Icc 0 h)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hs : u+v = a+b) :
    F.profile u + F.profile v ≤ F.profile a + F.profile b := by
  let A : Arc h := ⟨a, b, ha, hb, hu.1.trans hu.2⟩
  have uq : u ∈ Icc 0 h := A.globalTime ⟨u,hu⟩
  have vq : v ∈ Icc 0 h := A.globalTime ⟨v,hv⟩
  rw [F.profile_at uq, F.profile_at vq, F.profile_at ha, F.profile_at hb]
  exact A.pair F ⟨u,hu⟩ ⟨v,hv⟩ hs

theorem profile_mid {s t : ℝ} (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) (hst : s ≤ t) :
    2 * F.profile ((s+t)/2) ≤ F.profile s + F.profile t := by
  have hm : (s+t)/2 ∈ Icc s t := ⟨by linarith, by linarith⟩
  rw [two_mul]
  exact F.profile_pair hs ht hm hm (by ring)

theorem profile_convex : ConvexOn ℝ (Icc 0 h) F.profile := by
  apply convex_of_mid (X.mass + Y.mass) F.profile_bound
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact F.profile_mid hs ht hst
  · rw [add_comm s t, add_comm (F.profile s)]
    exact F.profile_mid ht hs hts

/-- Explicit chord bound, including both endpoints and the zero delay. -/
theorem image_chord {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ht : b*h ∈ Icc 0 h) :
    (F.image ht).mass ≤ a * X.mass + b * Y.mass := by
  have hc := F.profile_convex.2 (start F.nn) (finish F.nn) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, F.profile_at ht, F.profile_at (start F.nn),
    F.profile_at (finish F.nn), F.left.mass_eq, F.right.mass_eq] at hc
  exact hc

end Grid.Link
end TensorTDA.R3.Interpolation
end

/-! ## Kernel dependency reports -/
#print axioms TensorTDA.R3.Interpolation.Squares.rangeEquiv
#print axioms TensorTDA.R3.Interpolation.Squares.move_column
#print axioms TensorTDA.R3.Interpolation.Squares.reach_back
#print axioms TensorTDA.R3.Interpolation.Squares.merge
#print axioms TensorTDA.R3.Interpolation.Squares.branch
#print axioms TensorTDA.R3.Interpolation.Squares.merge_onto
#print axioms TensorTDA.R3.Interpolation.Squares.branch_injective
#print axioms TensorTDA.R3.Interpolation.Squares.resquare
#print axioms TensorTDA.R3.Interpolation.Squares.resquare_apply
#print axioms TensorTDA.R3.Interpolation.Squares.resquareEquiv
#print axioms TensorTDA.R3.Interpolation.Squares.diamond
#print axioms TensorTDA.R3.Interpolation.Arc.len
#print axioms TensorTDA.R3.Interpolation.Arc.dt
#print axioms TensorTDA.R3.Interpolation.Arc.rest
#print axioms TensorTDA.R3.Interpolation.Arc.globalTime
#print axioms TensorTDA.R3.Interpolation.Arc.localTime
#print axioms TensorTDA.R3.Interpolation.Arc.right_dist
#print axioms TensorTDA.R3.Interpolation.Arc.sublink
#print axioms TensorTDA.R3.Interpolation.Arc.center
#print axioms TensorTDA.R3.Interpolation.Arc.inL
#print axioms TensorTDA.R3.Interpolation.Arc.inR
#print axioms TensorTDA.R3.Interpolation.Arc.outL
#print axioms TensorTDA.R3.Interpolation.Arc.outR
#print axioms TensorTDA.R3.Interpolation.Arc.fromL
#print axioms TensorTDA.R3.Interpolation.Arc.fromR
#print axioms TensorTDA.R3.Interpolation.Arc.toL
#print axioms TensorTDA.R3.Interpolation.Arc.toR
#print axioms TensorTDA.R3.Interpolation.Arc.inL_eq
#print axioms TensorTDA.R3.Interpolation.Arc.inR_eq
#print axioms TensorTDA.R3.Interpolation.Arc.outL_eq
#print axioms TensorTDA.R3.Interpolation.Arc.outR_eq
#print axioms TensorTDA.R3.Interpolation.Arc.sub_block
#print axioms TensorTDA.R3.Interpolation.Arc.squareIso
#print axioms TensorTDA.R3.Interpolation.Arc.fibreIso
#print axioms TensorTDA.R3.Interpolation.Arc.recover
#print axioms TensorTDA.R3.Interpolation.Arc.local_delay
#print axioms TensorTDA.R3.Interpolation.Arc.recover_move
#print axioms TensorTDA.R3.Interpolation.Arc.pair_reindexed
#print axioms TensorTDA.R3.Interpolation.Arc.pair
#print axioms TensorTDA.R3.Interpolation.convex_of_mid
#print axioms TensorTDA.R3.Interpolation.Grid.Link.profile
#print axioms TensorTDA.R3.Interpolation.Grid.Link.profile_at
#print axioms TensorTDA.R3.Interpolation.Grid.Link.profile_bound
#print axioms TensorTDA.R3.Interpolation.Grid.Link.profile_pair
#print axioms TensorTDA.R3.Interpolation.Grid.Link.profile_mid
#print axioms TensorTDA.R3.Interpolation.Grid.Link.profile_convex
#print axioms TensorTDA.R3.Interpolation.Grid.Link.image_chord
