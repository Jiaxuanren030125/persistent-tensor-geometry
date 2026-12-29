import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace TensorTDA.R2.Mass

open Filter Set Topology

universe u v



/-!
# The limiting mass of common stabilizers

The analytic result is about an arbitrary real cost obeying a discrete refinement
inequality. The abstract geometric part uses finite sums, a mass and a family
of symmetric comparisons admitting paths of paired mass. It does not assume a
minimizing stabilizer or any continuity of the finite-scale cost.

In the intended application the objects are isomorphism classes of bounded
finite-grid persistence modules, addition is direct sum, and a comparison is
an actual interleaving. The paired rank inequality for the image interpolation
is given separately as a finite-dimensional statement.
-/

/-- All positive scales enter the infimum. -/
def values (K : ℝ → ℝ) (A : ℝ) : Set ℝ :=
  {x | ∃ h : ℝ, 0 < h ∧ h * (K h + A) = x}

/-- The candidate limit with endpoint correction. -/
def envelope (K : ℝ → ℝ) (A : ℝ) : ℝ := sInf (values K A)

/-- Each delay can be divided into any positive integral number of steps.
The real arguments are only constrained on the positive ray. -/
def Refines (K : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ (e h : ℝ) (J : ℕ), 0 < e → 0 < h → 0 < J → h ≤ J * e →
    K e ≤ (J : ℝ) * K h + ((J : ℝ) - 1) * A

section Analytic

variable {K : ℝ → ℝ} {A : ℝ}

theorem values_nonempty (K : ℝ → ℝ) (A : ℝ) : (values K A).Nonempty :=
  ⟨1 * (K 1 + A), 1, one_pos, rfl⟩

theorem values_below (hn : ∀ h, 0 < h → 0 ≤ K h) (ha : 0 ≤ A) :
    BddBelow (values K A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact mul_nonneg hh.le (add_nonneg (hn h hh) ha)

theorem envelope_nonneg (hn : ∀ h, 0 < h → 0 ≤ K h) (ha : 0 ≤ A) :
    0 ≤ envelope K A := by
  apply le_csInf (values_nonempty K A)
  rintro _ ⟨h, hh, rfl⟩
  exact mul_nonneg hh.le (add_nonneg (hn h hh) ha)

theorem envelope_le (hn : ∀ h, 0 < h → 0 ≤ K h) (ha : 0 ≤ A) {h : ℝ} (hh : 0 < h) :
    envelope K A ≤ h * (K h + A) :=
  csInf_le (values_below hn ha) ⟨h, hh, rfl⟩

theorem le_envelope {x : ℝ} (hb : ∀ h, 0 < h → x ≤ h * (K h + A)) :
    x ≤ envelope K A := by
  apply le_csInf (values_nonempty K A)
  rintro _ ⟨h, hh, rfl⟩
  exact hb h hh

/-- Explicit finite-scale comparison by rounding the ratio upwards. -/
theorem rounded_bound (hn : ∀ h, 0 < h → 0 ≤ K h) (ha : 0 ≤ A)
    (hr : Refines K A) {e h : ℝ} (he : 0 < e) (hh : 0 < h) :
    e * K e ≤ h * (K h + A) + e * K h := by
  let J := ⌈h / e⌉₊
  have hp : 0 < h / e := div_pos hh he
  have hj : 0 < J := Nat.ceil_pos.mpr hp
  have hlo : h ≤ (J : ℝ) * e := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hup : (J : ℝ) * e ≤ h + e := by
    have htest : (J : ℝ) ≤ h / e + 1 := (Nat.ceil_lt_add_one hp.le).le
    have hprod := mul_le_mul_of_nonneg_right htest he.le
    rwa [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at hprod
  calc
    e * K e ≤ e * (J * K h + ((J : ℝ) - 1) * A) :=
      mul_le_mul_of_nonneg_left (hr e h J he hh hj hlo) he.le
    _ = ((J : ℝ) * e) * (K h + A) - e * A := by ring
    _ ≤ (h + e) * (K h + A) - e * A :=
      by linarith only [mul_le_mul_of_nonneg_right hup (add_nonneg (hn h hh) ha)]
    _ = h * (K h + A) + e * K h := by ring

theorem tends_zero_right : Tendsto (fun e : ℝ => e) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem eventually_pos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin

/-- No monotonicity or existence of minimizers is needed. -/
theorem stabilization_limit (hn : ∀ h, 0 < h → 0 ≤ K h) (ha : 0 ≤ A)
    (hr : Refines K A) :
    Tendsto (fun e : ℝ => e * K e) (𝓝[>] (0 : ℝ)) (𝓝 (envelope K A)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have ht : Tendsto (fun e : ℝ => envelope K A - e * A) (𝓝[>] (0 : ℝ))
        (𝓝 (envelope K A)) := by
      simpa only [zero_mul, sub_zero] using
        (tendsto_const_nhds (x := envelope K A)).sub (tends_zero_right.mul_const A)
    filter_upwards [eventually_pos, ht.eventually_const_lt hc] with e he hce
    exact hce.trans_le (by linarith [envelope_le hn ha he])
  · intro c hc
    obtain ⟨_, ⟨h, hh, rfl⟩, hsmall⟩ :=
      exists_lt_of_csInf_lt (values_nonempty K A) hc
    have ht : Tendsto (fun e : ℝ => h * (K h + A) + e * K h) (𝓝[>] (0 : ℝ))
        (𝓝 (h * (K h + A))) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := h * (K h + A))).add (tends_zero_right.mul_const (K h))
    filter_upwards [eventually_pos, ht.eventually_lt_const hsmall] with e he hec
    exact (rounded_bound hn ha hr he hh).trans_lt hec

end Analytic


/-- A family of comparisons with finite distance to zero. The subdivision
condition uses a chain of J+1 steps; paired records i and J-1-i in the
interior have total mass at most the sum of endpoint masses. -/
structure Geometry (D : Type u) [AddCommMonoid D] where
  mass : D →+ ℝ
  nonnegative : ∀ X, 0 ≤ mass X
  step : ℝ → D → D → Prop
  same : ∀ {h}, 0 < h → ∀ X, step h X X
  reverse : ∀ {h X Y}, step h X Y → step h Y X
  direct : ∀ {h X Y X' Y'}, step h X Y → step h X' Y' → step h (X + X') (Y + Y')
  increase : ∀ {e h X Y}, 0 < e → e ≤ h → step e X Y → step h X Y
  compose : ∀ {e h X Y Z}, 0 < e → 0 < h → step e X Y → step h Y Z → step (e+h) X Z
  bounded : ∀ X, ∃ h, 0 < h ∧ step h X 0
  divide : ∀ {e h X Y} (J : ℕ), 0 < e → 0 < h → h ≤ ((J : ℝ) + 1) * e →
      step h X Y → ∃ P : ℕ → D,
        P 0 = X ∧ P (J+1) = Y ∧
        (∀ i ≤ J, step e (P i) (P (i+1))) ∧
        (∀ i < J, mass (P (i+1)) + mass (P (J-1-i+1)) ≤ mass X + mass Y)

namespace Geometry

variable {D : Type u} [AddCommMonoid D] (G : Geometry D)
variable {X Y Z W : D} {e h : ℝ}

def mean (X Y : D) : ℝ := (G.mass X + G.mass Y) / 2

theorem mean_nonneg (X Y : D) : 0 ≤ G.mean X Y :=
  div_nonneg (add_nonneg (G.nonnegative X) (G.nonnegative Y)) (by norm_num)

theorem mean_add (X Y Z : D) :
    G.mean (X + Z) (Y + Z) = G.mean X Y + G.mass Z := by
  rw [mean, mean, map_add, map_add]
  ring

/-- A common comparison at some positive budget, without stabilization. -/
theorem step_exists (X Y : D) : ∃ h, 0 < h ∧ G.step h X Y := by
  obtain ⟨a, ha, hX⟩ := G.bounded X
  obtain ⟨b, hb, hY⟩ := G.bounded Y
  refine ⟨max a b, lt_max_of_lt_left ha, ?_⟩
  have p := G.direct (G.increase ha (le_max_left a b) hX)
    (G.increase hb (le_max_right a b) (G.reverse hY))
  simpa only [add_zero, zero_add] using p

/-- The auxiliary object obtained by listing all interior points with multiplicity. -/
def inside (P : ℕ → D) (J : ℕ) : D :=
  ∑ i ∈ Finset.range J, P (i+1)

/-- Concatenating comparisons at the same cost by adding interior terms
to both endpoints. Cancellation is not assumed at finite delay. -/
theorem telescope (P : ℕ → D) (J : ℕ)
    (hs : ∀ i ≤ J, G.step e (P i) (P (i+1))) :
    G.step e (P 0 + inside P J) (P (J+1) + inside P J) := by
  induction J with
  | zero => simpa [inside] using hs 0 le_rfl
  | succ J ih =>
    have first := ih (fun i hi => hs i (Nat.le_succ_of_le hi))
    have last := hs (J+1) le_rfl
    have hsum : inside P (J+1) = inside P J + P (J+1) :=
      Finset.sum_range_succ _ J
    rw [hsum]
    convert G.direct first last using 1 <;> ac_rfl

/-- The sum estimate does not discard a middle term when the number of
interior vertices is odd. -/
theorem mass_inside (P : ℕ → D) (J : ℕ)
    (hp : ∀ i < J, G.mass (P (i+1)) + G.mass (P (J-1-i+1)) ≤ G.mass X + G.mass Y) :
    G.mass (inside P J) ≤ (J : ℝ) * G.mean X Y := by
  let a : ℕ → ℝ := fun i => G.mass (P (i+1))
  have tot : (∑ i ∈ Finset.range J, (a i + a (J-1-i))) ≤
      ∑ _i ∈ Finset.range J, (G.mass X + G.mass Y) :=
    Finset.sum_le_sum (fun i hi => hp i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect a J, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at tot
  rw [inside, map_sum, mean]
  change (∑ i ∈ Finset.range J, a i) ≤ _
  linarith only [tot]

theorem stabilizer_exists (he : 0 < e) (X Y : D) :
    ∃ Z, G.step e (X + Z) (Y + Z) := by
  obtain ⟨h, hh, c⟩ := G.step_exists X Y
  let J := ⌈h / e⌉₊
  have hj : h ≤ ((J : ℝ) + 1) * e :=
    (div_le_iff₀ he).mp ((Nat.le_ceil (h / e)).trans (le_add_of_nonneg_right one_pos.le))
  obtain ⟨P, hx, hy, hs, _⟩ := G.divide J he hh hj c
  refine ⟨inside P J, ?_⟩
  have q := G.telescope P J hs
  rwa [hx, hy] at q

def admissible (X Y : D) (e : ℝ) : Set ℝ :=
  {a | ∃ Z, G.step e (X + Z) (Y + Z) ∧ G.mass Z = a}

/-- The auxiliary mass needed at one fixed scale. -/
def cost (X Y : D) (e : ℝ) : ℝ := sInf (G.admissible X Y e)

theorem admissible_nonempty (he : 0 < e) (X Y : D) :
    (G.admissible X Y e).Nonempty := by
  obtain ⟨Z, hs⟩ := G.stabilizer_exists he X Y
  exact ⟨G.mass Z, Z, hs, rfl⟩

theorem admissible_below (X Y : D) (e : ℝ) : BddBelow (G.admissible X Y e) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Z, _, rfl⟩
  exact G.nonnegative Z

theorem cost_nonneg (X Y : D) (e : ℝ) (he : 0 < e) : 0 ≤ G.cost X Y e := by
  apply le_csInf (G.admissible_nonempty he X Y)
  rintro _ ⟨Z, _, rfl⟩
  exact G.nonnegative Z

theorem cost_le (hs : G.step e (X + Z) (Y + Z)) :
    G.cost X Y e ≤ G.mass Z :=
  csInf_le (G.admissible_below X Y e) ⟨Z, hs, rfl⟩

theorem le_cost (he : 0 < e) {b : ℝ}
    (hb : ∀ Z, G.step e (X + Z) (Y + Z) → b ≤ G.mass Z) :
    b ≤ G.cost X Y e := by
  apply le_csInf (G.admissible_nonempty he X Y)
  rintro _ ⟨Z, hs, rfl⟩
  exact hb Z hs

theorem cost_step_zero (he : 0 < e) (hs : G.step e X Y) :
    G.cost X Y e = 0 := by
  have hz : G.step e (X + 0) (Y + 0) := by simpa using hs
  exact le_antisymm ((G.cost_le hz).trans (map_zero G.mass).le) (G.cost_nonneg X Y e he)

theorem cost_symm (X Y : D) (e : ℝ) : G.cost X Y e = G.cost Y X e := by
  have h : G.admissible X Y e = G.admissible Y X e := by
    ext a
    constructor <;> rintro ⟨Z, hs, rfl⟩ <;> exact ⟨Z, G.reverse hs, rfl⟩
  exact congrArg sInf h

theorem cost_triangle (he : 0 < e) (X Y Z : D) :
    G.cost X Z e ≤ G.cost X Y e + G.cost Y Z e + G.mass Y := by
  suffices h : G.cost X Z e - G.cost Y Z e - G.mass Y ≤ G.cost X Y e by linarith only [h]
  apply G.le_cost he
  intro U hu
  suffices h : G.cost X Z e - G.mass U - G.mass Y ≤ G.cost Y Z e by linarith only [h]
  apply G.le_cost he
  intro V hv
  have hs : G.step e (X + (U+V+Y)) (Z + (U+V+Y)) := by
    convert G.direct hu hv using 1 <;> ac_rfl
  have hl := G.cost_le hs
  rw [map_add, map_add] at hl
  linarith only [hl]

theorem cost_cancel (he : 0 < e) (X Y Z : D) :
    G.cost (X + Z) (Y + Z) e ≤ G.cost X Y e ∧
    G.cost X Y e ≤ G.cost (X + Z) (Y + Z) e + G.mass Z := by
  constructor
  · apply G.le_cost he
    intro U hu
    have hs : G.step e (X + Z + U) (Y + Z + U) := by
      convert G.direct hu (G.same he Z) using 1 <;> ac_rfl
    exact G.cost_le hs
  · suffices h : G.cost X Y e - G.mass Z ≤ G.cost (X+Z) (Y+Z) e by linarith only [h]
    apply G.le_cost he
    intro U hu
    rw [add_assoc, add_assoc] at hu
    have hl := G.cost_le hu
    rw [map_add] at hl
    linarith only [hl]

theorem cost_refines (X Y : D) : Refines (G.cost X Y) (G.mean X Y) := by
  intro e h J he hh hJ hle
  cases J with
  | zero => exact False.elim ((lt_irrefl _) hJ)
  | succ j =>
    have hj : 0 < (j : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) one_pos
    push_cast at hle ⊢
    suffices hs : (G.cost X Y e - (j : ℝ) * G.mean X Y) / ((j : ℝ)+1) ≤ G.cost X Y h by
      have hl := (div_le_iff₀ hj).mp hs
      linarith only [hl]
    apply G.le_cost hh
    intro Z hz
    obtain ⟨P, hx, hy, hstep, hp⟩ := G.divide j he hh hle hz
    have ht := G.telescope P j hstep
    rw [hx, hy, add_assoc, add_assoc] at ht
    have hcost := G.cost_le ht
    rw [map_add] at hcost
    have hmass := G.mass_inside P j hp
    rw [G.mean_add] at hmass
    apply (div_le_iff₀ hj).mpr
    linarith only [hcost, hmass]


/-- Distance before stabilization. Taking strictly positive admissible
delays also handles the case of zero distance. -/
def raw (X Y : D) : ℝ := sInf {e : ℝ | 0 < e ∧ G.step e X Y}

/-- Integrated cost of stabilization, equivalently its infinitesimal limit. -/
def dist (X Y : D) : ℝ := envelope (G.cost X Y) (G.mean X Y)

theorem dist_limit (X Y : D) :
    Tendsto (fun e => e * G.cost X Y e) (𝓝[>] (0 : ℝ)) (𝓝 (G.dist X Y)) :=
  stabilization_limit (G.cost_nonneg X Y) (G.mean_nonneg X Y) (G.cost_refines X Y)

theorem dist_nonneg (X Y : D) : 0 ≤ G.dist X Y :=
  envelope_nonneg (G.cost_nonneg X Y) (G.mean_nonneg X Y)

theorem dist_le_scale (he : 0 < e) (X Y : D) :
    G.dist X Y ≤ e * (G.cost X Y e + G.mean X Y) :=
  envelope_le (G.cost_nonneg X Y) (G.mean_nonneg X Y) he

theorem dist_eq_zero_self (X : D) : G.dist X X = 0 := by
  apply le_antisymm _ (G.dist_nonneg X X)
  apply le_of_tendsto (G.dist_limit X X)
  filter_upwards [eventually_pos] with e he
  rw [G.cost_step_zero he (G.same he X), mul_zero]

theorem dist_symm (X Y : D) : G.dist X Y = G.dist Y X := by
  have hm : G.mean X Y = G.mean Y X := by rw [mean, mean, add_comm]
  have hk : G.cost X Y = G.cost Y X := funext (G.cost_symm X Y)
  rw [dist, dist, hm, hk]

theorem dist_triangle (X Y Z : D) :
    G.dist X Z ≤ G.dist X Y + G.dist Y Z := by
  have htt := ((G.dist_limit X Y).add (G.dist_limit Y Z)).add
    (tends_zero_right.mul_const (G.mass Y))
  rw [zero_mul, add_zero] at htt
  apply le_of_tendsto_of_tendsto (G.dist_limit X Z) htt
  filter_upwards [eventually_pos] with e he
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (G.cost_triangle he X Y Z) he.le

theorem dist_cancel (X Y Z : D) :
    G.dist (X + Z) (Y + Z) = G.dist X Y := by
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (G.dist_limit (X+Z) (Y+Z)) (G.dist_limit X Y)
    filter_upwards [eventually_pos] with e he
    exact mul_le_mul_of_nonneg_left (G.cost_cancel he X Y Z).1 he.le
  · have htt := (G.dist_limit (X+Z) (Y+Z)).add (tends_zero_right.mul_const (G.mass Z))
    rw [zero_mul, add_zero] at htt
    apply le_of_tendsto_of_tendsto (G.dist_limit X Y) htt
    filter_upwards [eventually_pos] with e he
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (G.cost_cancel he X Y Z).2 he.le

theorem dist_add (X Y U V : D) :
    G.dist (X+U) (Y+V) ≤ G.dist X Y + G.dist U V := by
  have hp := G.dist_triangle (X+U) (Y+U) (Y+V)
  rw [G.dist_cancel, add_comm Y U, add_comm Y V, G.dist_cancel] at hp
  rwa [add_comm V Y] at hp

theorem raw_le (he : 0 < e) (hs : G.step e X Y) : G.raw X Y ≤ e :=
  csInf_le (show BddBelow {a : ℝ | 0 < a ∧ G.step a X Y} from
    ⟨0, fun _ ha => ha.1.le⟩) ⟨he, hs⟩

theorem dist_le_step (he : 0 < e) (hs : G.step e X Y) :
    G.dist X Y ≤ e * G.mean X Y := by
  have hl := G.dist_le_scale he X Y
  rwa [G.cost_step_zero he hs, zero_add] at hl

theorem dist_le_mean_raw (X Y : D) :
    G.dist X Y ≤ G.mean X Y * G.raw X Y := by
  rcases (G.mean_nonneg X Y).eq_or_lt with h | h
  · obtain ⟨e, he, hs⟩ := G.step_exists X Y
    have hl := G.dist_le_step he hs
    rw [← h, zero_mul]
    simpa only [← h, mul_zero] using hl
  · rw [mul_comm, ← div_le_iff₀ h]
    apply le_csInf (show {a : ℝ | 0 < a ∧ G.step a X Y}.Nonempty from G.step_exists X Y)
    intro e he
    exact (div_le_iff₀ h).mpr (G.dist_le_step he.1 he.2)

/-- Even a comparison functional not known to satisfy the triangle inequality
is dominated if it cancels common summands and meets the one-step budget. -/
theorem dominated_by_dist (d : D → D → ℝ)
    (hc : ∀ X Y Z, d (X+Z) (Y+Z) = d X Y)
    (hb : ∀ (X Y : D) (h : ℝ), 0 < h → G.step h X Y → d X Y ≤ h * G.mean X Y)
    (X Y : D) : d X Y ≤ G.dist X Y := by
  apply le_envelope
  intro h hh
  rw [mul_comm, ← div_le_iff₀ hh, ← sub_le_iff_le_add]
  apply G.le_cost hh
  intro Z hz
  have hx := hb (X+Z) (Y+Z) h hh hz
  rw [hc, G.mean_add, mul_comm] at hx
  have hdiv := (div_le_iff₀ hh).mpr hx
  linarith only [hdiv]

theorem maximal (d : D → D → ℝ)
    (hc : ∀ X Y Z, d (X+Z) (Y+Z) = d X Y)
    (hb : ∀ X Y, d X Y ≤ G.mean X Y * G.raw X Y)
    (X Y : D) : d X Y ≤ G.dist X Y := by
  apply G.dominated_by_dist d hc _ X Y
  intro U V h hh hs
  rw [mul_comm]
  exact (hb U V).trans (mul_le_mul_of_nonneg_left (G.raw_le hh hs) (G.mean_nonneg U V))

/-- Efficient test for a lower bound. The larger endpoint mass is allowed in
the hypothesis; the excess over the average disappears at zero delay. -/
theorem additive_test (f : D →+ ℝ)
    (hbound : ∀ (U V : D) (e : ℝ), 0 < e → G.step e U V →
      f U - f V ≤ e * G.mass U)
    (X Y : D) : |f X - f Y| ≤ G.dist X Y := by
  have half : ∀ U V, f U - f V ≤ G.dist U V := by
    intro U V
    have ht := (G.dist_limit U V).add (tends_zero_right.mul_const (G.mass U))
    rw [zero_mul, add_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [eventually_pos] with h hh
    rw [← mul_add, mul_comm, ← div_le_iff₀ hh, ← sub_le_iff_le_add]
    apply G.le_cost hh
    intro W hw
    have hx := hbound _ _ _ hh hw
    rw [map_add, map_add, map_add, add_sub_add_right_eq_sub, mul_comm] at hx
    have hdiv := (div_le_iff₀ hh).mpr hx
    linarith only [hdiv]
  rw [abs_sub_le_iff]
  exact ⟨half X Y, by rw [G.dist_symm X Y]; exact half Y X⟩

/-- If the test family separates points, the limit is a metric. -/
theorem eq_of_dist_zero
    (sep : ∀ U V : D, U ≠ V → ∃ f : D →+ ℝ, f U ≠ f V ∧
      ∀ (U V : D) (e : ℝ), 0 < e → G.step e U V → f U - f V ≤ e * G.mass U)
    (zero : G.dist X Y = 0) : X = Y := by
  by_contra h
  obtain ⟨f, hne, hb⟩ := sep X Y h
  have ht := G.additive_test f hb X Y
  rw [zero] at ht
  exact hne (sub_eq_zero.mp (abs_nonpos_iff.mp ht))


/-! ## Stabilization by a growing number of repeated copies -/

/-- Reuse exactly one auxiliary object while processing n copies consecutively. -/
theorem recycle (he : 0 < e) (hz : G.step e (X+Z) (Y+Z)) {n : ℕ} (hn : 0 < n) :
    G.step (↑n * e) (n • X + Z) (n • Y + Z) := by
  induction n with
  | zero => exact False.elim ((lt_irrefl _) hn)
  | succ n ih =>
    cases n with
    | zero => simpa using hz
    | succ m =>
      let n := m+1
      have hp : 0 < n := Nat.succ_pos m
      have hp' : 0 < (n : ℝ) * e := mul_pos (Nat.cast_pos.mpr hp) he
      have a := G.direct (ih hp) (G.same hp' X)
      have b := G.direct (G.same he (n • Y)) hz
      have b' : G.step e (n • Y + Z + X) (n • Y + (Y+Z)) := by
        convert b using 1
        ac_rfl
      have c := G.compose hp' he a b'
      change G.step ((↑(n+1 : ℕ) : ℝ) * e) ((n+1) • X + Z) ((n+1) • Y + Z)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, succ_nsmul X n, succ_nsmul Y n]
      convert c using 1 <;> ac_rfl

theorem cost_recycle (he : 0 < e) (X Y : D) {n : ℕ} (hn : 0 < n) :
    G.cost (n • X) (n • Y) (↑n * e) ≤ G.cost X Y e := by
  apply G.le_cost he
  intro Z hz
  exact G.cost_le (G.recycle he hz hn)

theorem mean_nsmul (n : ℕ) (X Y : D) :
    G.mean (n • X) (n • Y) = (n : ℝ) * G.mean X Y := by
  rw [mean, mean, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem dist_nsmul_le (n : ℕ) (X Y : D) :
    G.dist (n • X) (n • Y) ≤ (n : ℝ) * G.dist X Y := by
  induction n with
  | zero => simp [G.dist_eq_zero_self]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (G.dist_add _ _ _ _).trans (add_le_add_left ih _)

theorem dist_subadditive (X Y : D) :
    Subadditive (fun n : ℕ => G.dist (n • X) (n • Y)) := by
  intro m n
  simp only [add_nsmul]
  exact G.dist_add _ _ _ _

/-- Normalized distance, still expressed in terms of pairs of objects. -/
def normalized (X Y : D) : ℝ :=
  sInf ((fun n : ℕ => G.dist (n • X) (n • Y) / (n : ℝ)) '' Ici (1 : ℕ))

/-- Per-copy auxiliary mass, multiplied by the fixed scale. -/
def budget (X Y : D) (h : ℝ) : ℝ :=
  sInf ((fun n : ℕ => h * G.cost (n • X) (n • Y) h / (n : ℝ)) '' Ici (1 : ℕ))

theorem bounded_div (X Y : D) :
    BddBelow (range fun n : ℕ => G.dist (n • X) (n • Y) / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (G.dist_nonneg _ _) (Nat.cast_nonneg _)

theorem normalized_limit (X Y : D) :
    Tendsto (fun n : ℕ => G.dist (n • X) (n • Y) / (n : ℝ)) atTop
      (𝓝 (G.normalized X Y)) := by
  have h := (G.dist_subadditive X Y).tendsto_lim (G.bounded_div X Y)
  rw [Subadditive.lim] at h
  exact h

theorem normalized_le (X Y : D) {n : ℕ} (hn : 0 < n) :
    G.normalized X Y ≤ G.dist (n • X) (n • Y) / (n : ℝ) :=
  by
    have h := (G.dist_subadditive X Y).lim_le_div (G.bounded_div X Y) hn.ne'
    rw [Subadditive.lim] at h
    exact h

theorem le_normalized {c : ℝ}
    (hc : ∀ n : ℕ, 0 < n → c ≤ G.dist (n • X) (n • Y) / (n : ℝ)) :
    c ≤ G.normalized X Y := by
  apply le_csInf (image_nonempty.mpr nonempty_Ici)
  rintro _ ⟨n,hn,rfl⟩
  exact hc n hn

theorem normalized_nonneg (X Y : D) : 0 ≤ G.normalized X Y :=
  G.le_normalized (fun _ _ => div_nonneg (G.dist_nonneg _ _) (Nat.cast_nonneg _))

theorem normalized_le_dist (X Y : D) : G.normalized X Y ≤ G.dist X Y := by
  simpa using G.normalized_le X Y (n := 1) Nat.one_pos

theorem budget_le (hh : 0 < h) (X Y : D) {n : ℕ} (hn : 0 < n) :
    G.budget X Y h ≤ h * G.cost (n • X) (n • Y) h / (n : ℝ) := by
  unfold budget
  refine csInf_le ?_ ⟨n, hn, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨j, _, rfl⟩
  exact div_nonneg (mul_nonneg hh.le (G.cost_nonneg _ _ h hh)) (Nat.cast_nonneg _)

theorem le_budget {c : ℝ}
    (hc : ∀ n : ℕ, 0 < n → c ≤ h * G.cost (n • X) (n • Y) h / (n : ℝ)) :
    c ≤ G.budget X Y h := by
  apply le_csInf (image_nonempty.mpr nonempty_Ici)
  rintro _ ⟨n,hn,rfl⟩
  exact hc n hn

theorem normalized_le_budget (hh : 0 < h) (X Y : D) :
    G.normalized X Y ≤ G.budget X Y h + h * G.mean X Y := by
  rw [← sub_le_iff_le_add]
  apply G.le_budget
  intro n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have lo := (le_div_iff₀ hn').mp (G.normalized_le X Y hn)
  have hi := G.dist_le_scale hh (n • X) (n • Y)
  rw [G.mean_nsmul] at hi
  apply (le_div_iff₀ hn').mpr
  linarith only [lo, hi]
/-- The same auxiliary object can be used repeatedly, so the budget per
copy at any positive scale never exceeds the limiting normalized cost. -/
theorem budget_le_normalized (hh : 0 < h) (X Y : D) :
    G.budget X Y h ≤ G.normalized X Y := by
  apply G.le_normalized
  intro n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlim : Tendsto (fun j : ℕ => h / (j : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat h, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    exact div_pos hh (Nat.cast_pos.mpr hj)
  apply ge_of_tendsto (((G.dist_limit (n • X) (n • Y)).comp hlim).div_const (n : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have b := G.budget_le hh X Y (Nat.mul_pos hj hn)
  have c := G.cost_recycle (div_pos hh hj') (n • X) (n • Y) hj
  rw [mul_div_cancel₀ _ hj'.ne', ← mul_smul, ← mul_smul] at c
  rw [Nat.cast_mul, ← div_div] at b
  change G.budget X Y h ≤ h / (j : ℝ) * G.cost (n • X) (n • Y) (h / (j : ℝ)) / n
  calc
    G.budget X Y h ≤ h * G.cost ((j*n) • X) ((j*n) • Y) h / j / n := b
    _ ≤ h * G.cost (n • X) (n • Y) (h / j) / j / n :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c hh.le) hj'.le) hn'.le
    _ = _ := by ring

theorem uniform_bound (hh : 0 < h) (X Y : D) :
    0 ≤ G.normalized X Y - G.budget X Y h ∧
    G.normalized X Y - G.budget X Y h ≤ h * G.mean X Y := by
  constructor
  · exact sub_nonneg.mpr (G.budget_le_normalized hh X Y)
  · linarith only [G.normalized_le_budget hh X Y]

theorem budget_limit (X Y : D) :
    Tendsto (G.budget X Y) (𝓝[>] (0 : ℝ)) (𝓝 (G.normalized X Y)) := by
  have lo := (tendsto_const_nhds (x := G.normalized X Y)).sub
    (tends_zero_right.mul_const (G.mean X Y))
  rw [zero_mul, sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_pos] with e he
    exact sub_le_iff_le_add.mpr (G.normalized_le_budget he X Y)
  · filter_upwards [eventually_pos] with e he
    exact G.budget_le_normalized he X Y


theorem normalized_triangle (X Y Z : D) :
    G.normalized X Z ≤ G.normalized X Y + G.normalized Y Z := by
  apply le_of_tendsto_of_tendsto' (G.normalized_limit X Z)
    ((G.normalized_limit X Y).add (G.normalized_limit Y Z))
  intro n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (G.dist_triangle _ _ _) (Nat.cast_nonneg n)

theorem normalized_symm (X Y : D) : G.normalized X Y = G.normalized Y X := by
  unfold normalized
  have he : (fun n : ℕ => G.dist (n • X) (n • Y) / (n : ℝ)) =
      (fun n : ℕ => G.dist (n • Y) (n • X) / (n : ℝ)) := by
    funext n
    rw [G.dist_symm]
  rw [he]

theorem normalized_cancel (X Y Z : D) :
    G.normalized (X+Z) (Y+Z) = G.normalized X Y := by
  unfold normalized
  simp only [nsmul_add, G.dist_cancel]

theorem normalized_zero_self (X : D) : G.normalized X X = 0 :=
  le_antisymm ((G.normalized_le_dist X X).trans (G.dist_eq_zero_self X).le)
    (G.normalized_nonneg X X)

theorem normalized_nsmul (n : ℕ) (X Y : D) :
    G.normalized (n • X) (n • Y) = (n : ℝ) * G.normalized X Y := by
  by_cases hp : n = 0
  · simp only [hp, zero_smul, G.normalized_zero_self, Nat.cast_zero, zero_mul]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ hn]
    apply G.le_normalized
    intro j hj
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    rw [div_le_div_iff₀ hn hj']
    have h1 := (le_div_iff₀ hj').mp (G.normalized_le (n • X) (n • Y) hj)
    have h2 := G.dist_nsmul_le n (j • X) (j • Y)
    rw [← mul_smul, ← mul_smul, Nat.mul_comm] at h2
    rw [← mul_smul, ← mul_smul] at h1
    linarith only [h1, h2]
  · apply G.le_normalized
    intro j hj
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have h1 := G.normalized_le X Y (Nat.mul_pos hj (Nat.pos_of_ne_zero hp))
    rw [Nat.cast_mul] at h1
    have h2 := (le_div_iff₀ (mul_pos hj' hn)).mp h1
    rw [← mul_smul, ← mul_smul, le_div_iff₀ hj']
    linarith only [h2]

theorem normalized_test (f : D →+ ℝ)
    (hbound : ∀ (U V : D) (e : ℝ), 0 < e → G.step e U V →
      f U - f V ≤ e * G.mass U)
    (X Y : D) : |f X - f Y| ≤ G.normalized X Y := by
  apply G.le_normalized
  intro j hj
  apply (le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr
  have ht := G.additive_test f hbound (j • X) (j • Y)
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg j), mul_comm] at ht
  exact ht

theorem eq_of_normalized_zero
    (sep : ∀ U V : D, U ≠ V → ∃ f : D →+ ℝ, f U ≠ f V ∧
      ∀ (U V : D) (e : ℝ), 0 < e → G.step e U V → f U - f V ≤ e * G.mass U)
    (zero : G.normalized X Y = 0) : X = Y := by
  by_contra h
  obtain ⟨f, hne, hb⟩ := sep X Y h
  have ht := G.normalized_test f hb X Y
  rw [zero] at ht
  exact hne (sub_eq_zero.mp (abs_nonpos_iff.mp ht))

theorem normalized_maximal (d : D → D → ℝ)
    (hc : ∀ X Y Z, d (X+Z) (Y+Z) = d X Y)
    (hb : ∀ X Y, d X Y ≤ G.mean X Y * G.raw X Y)
    (hn : ∀ n : ℕ, ∀ X Y, d (n • X) (n • Y) = (n : ℝ) * d X Y)
    (X Y : D) : d X Y ≤ G.normalized X Y := by
  apply G.le_normalized
  intro j hj
  have ht := G.maximal d hc hb (j • X) (j • Y)
  rw [hn, mul_comm] at ht
  exact (le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr ht


/-- The bound tested against each concrete auxiliary object is equivalent
to the one using the infimum, with no attainment assumption. -/
theorem le_budget_iff (hh : 0 < h) {c : ℝ} :
    c ≤ G.budget X Y h ↔
    ∀ (n : ℕ), 0 < n → ∀ U : D, G.step h (n • X + U) (n • Y + U) →
      c * n ≤ h * G.mass U := by
  constructor
  · intro hc n hn U hu
    have th := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (hc.trans (G.budget_le hh X Y hn))
    exact th.trans (mul_le_mul_of_nonneg_left (G.cost_le hu) hh.le)
  · intro hp
    apply G.le_budget
    intro n hn
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm h, ← div_le_iff₀ hh]
    apply G.le_cost hh
    intro U hu
    rw [div_le_iff₀ hh, mul_comm (G.mass U)]
    exact hp n hn U hu

section Transfer

variable {D' : Type v} [AddCommMonoid D'] (H : Geometry D') (F : D →+ D')

/-- The discrete descent hypothesis asks only for some finite multiplicity
for each given comparison, allowed to vary with all the data. -/
def Descends : Prop :=
  ∀ (h : ℝ), 0 < h → ∀ (X Y : D) (Z : D'),
    H.step h (F X + Z) (F Y + Z) →
    ∃ (j : ℕ), 0 < j ∧ ∃ U, G.step h (j • X + U) (j • Y + U) ∧
      G.mass U ≤ (j : ℝ) * H.mass Z

theorem budget_forward
    (hm : ∀ Z, H.mass (F Z) ≤ G.mass Z)
    (hf : ∀ h, 0 < h → ∀ X Y, G.step h X Y → H.step h (F X) (F Y))
    (hh : 0 < h) (X Y : D) : H.budget (F X) (F Y) h ≤ G.budget X Y h := by
  apply (G.le_budget_iff hh).mpr
  intro n hn Z hz
  have hx := hf h hh _ _ hz
  rw [map_add, map_add, map_nsmul, map_nsmul] at hx
  have hb := (H.le_budget_iff (X := F X) (Y := F Y) (h := h)
    (c := H.budget (F X) (F Y) h) hh).mp le_rfl n hn (F Z) hx
  exact hb.trans (mul_le_mul_of_nonneg_left (hm Z) hh.le)

theorem budget_pullback (hd : G.Descends H F) (hh : 0 < h) (X Y : D) :
    G.budget X Y h ≤ H.budget (F X) (F Y) h := by
  apply (H.le_budget_iff hh).mpr
  intro n hn Z hz
  rw [← map_nsmul, ← map_nsmul] at hz
  obtain ⟨j, hj, U, hu, hm⟩ := hd h hh _ _ Z hz
  rw [← mul_smul, ← mul_smul] at hu
  have hb := (G.le_budget_iff (X := X) (Y := Y) (h := h)
    (c := G.budget X Y h) hh).mp le_rfl _ (Nat.mul_pos hj hn) U hu
  have hbound := hb.trans (mul_le_mul_of_nonneg_left hm hh.le)
  rw [Nat.cast_mul] at hbound
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hj : (0 : ℝ) < j)
  linarith only [hbound]

theorem budget_invariance
    (hm : ∀ Z, H.mass (F Z) ≤ G.mass Z)
    (hf : ∀ h, 0 < h → ∀ X Y, G.step h X Y → H.step h (F X) (F Y))
    (hd : G.Descends H F) (hh : 0 < h) (X Y : D) :
    H.budget (F X) (F Y) h = G.budget X Y h :=
  le_antisymm (G.budget_forward H F hm hf hh X Y) (G.budget_pullback H F hd hh X Y)

theorem normalized_invariance
    (hm : ∀ Z, H.mass (F Z) ≤ G.mass Z)
    (hf : ∀ h, 0 < h → ∀ X Y, G.step h X Y → H.step h (F X) (F Y))
    (hd : G.Descends H F) (X Y : D) :
    H.normalized (F X) (F Y) = G.normalized X Y := by
  apply tendsto_nhds_unique (H.budget_limit (F X) (F Y))
  apply (G.budget_limit X Y).congr'
  filter_upwards [eventually_pos] with e he
  exact (G.budget_invariance H F hm hf hd he X Y).symm

end Transfer

end Geometry

/-! ## Complementary-time matrix calculation

The diagonal and off-diagonal block equalities supplied by the two return
conditions and the two naturality squares are the only hypotheses here.
-/

open Module

section Matrix
variable {k : Type u} [Field k]
variable {X Y A B C D : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]

def block (p : X →ₗ[k] A) (q : Y →ₗ[k] A) (r : X →ₗ[k] B) (s : Y →ₗ[k] B) :
    X × Y →ₗ[k] A × B := (p.coprod q).prod (r.coprod s)

theorem block_apply (p : X →ₗ[k] A) (q : Y →ₗ[k] A) (r : X →ₗ[k] B)
    (s : Y →ₗ[k] B) (z : X × Y) :
    block p q r s z = (p z.1 + q z.2, r z.1 + s z.2) := rfl

def sign (k : Type u) [Field k] (A B : Type v)
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] :
    A × B →ₗ[k] A × B :=
  (LinearMap.id : A →ₗ[k] A).prodMap (-(LinearMap.id : B →ₗ[k] B))

theorem sign_involutive (z : A × B) : sign k A B (sign k A B z) = z := by
  simp [sign]

theorem sign_rank (L : X →ₗ[k] A × B) [FiniteDimensional k X] :
    finrank k ((sign k A B).comp L).range = finrank k L.range := by
  have he : ((sign k A B).comp L).ker = L.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro h
      have hx := congrArg (sign k A B) h
      rwa [sign_involutive, map_zero] at hx
    · intro h
      rw [h, map_zero]
  have h1 := ((sign k A B).comp L).finrank_range_add_finrank_ker
  rw [he] at h1
  exact Nat.add_right_cancel (h1.trans L.finrank_range_add_finrank_ker.symm)

variable (a : X →ₗ[k] A) (b : Y →ₗ[k] A) (c : X →ₗ[k] B) (d : Y →ₗ[k] B)
  (p : A →ₗ[k] C) (q : B →ₗ[k] C) (r : A →ₗ[k] D) (s : B →ₗ[k] D)

theorem complementary_zero
    (h₁ : ∀ x, p (a x) = q (c x)) (h₂ : ∀ y, p (b y) = q (d y))
    (h₃ : ∀ x, r (a x) = s (c x)) (h₄ : ∀ y, r (b y) = s (d y)) :
    (block p q r s).comp ((sign k A B).comp (block a b c d)) = 0 := by
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · change p (a z.1 + b z.2) + q (-(c z.1 + d z.2)) = 0
    rw [map_neg, map_add, map_add, h₁, h₂, add_neg_cancel]
  · change r (a z.1 + b z.2) + s (-(c z.1 + d z.2)) = 0
    rw [map_neg, map_add, map_add, h₃, h₄, add_neg_cancel]

theorem complementary_rank [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k A] [FiniteDimensional k B]
    (h₁ : ∀ x, p (a x) = q (c x)) (h₂ : ∀ y, p (b y) = q (d y))
    (h₃ : ∀ x, r (a x) = s (c x)) (h₄ : ∀ y, r (b y) = s (d y)) :
    finrank k (block p q r s).range + finrank k (block a b c d).range ≤
        finrank k A + finrank k B := by
  have hk : ((sign k A B).comp (block a b c d)).range ≤ (block p q r s).ker :=
    LinearMap.range_le_ker_iff.mpr (complementary_zero a b c d p q r s h₁ h₂ h₃ h₄)
  have h := Submodule.finrank_mono hk
  rw [sign_rank] at h
  calc
    _ ≤ finrank k (block p q r s).range + finrank k (block p q r s).ker :=
      Nat.add_le_add_left h _
    _ = finrank k (A × B) := (block p q r s).finrank_range_add_finrank_ker
    _ = _ := Module.finrank_prod

end Matrix


/-! ## Two-layer interleavings and the paired Lebesgue mass inequality

An interleaving is encoded as a single diagram on two labelled copies of
the parameter space. An arrow to the other layer requires a delay of h.
Commutativity of triangles in this encoding includes the two return laws.
-/

open MeasureTheory

abbrev Grade (d : ℕ) := Fin d → ℝ
abbrev Node (d : ℕ) := Bool × Grade d

def reach {d : ℕ} (h : ℝ) (p q : Node d) : Prop :=
  ∀ i, p.2 i + (if p.1 = q.1 then 0 else h) ≤ q.2 i

theorem reach_refl {d : ℕ} (h : ℝ) (p : Node d) : reach h p p := by
  intro i
  simp

theorem reach_trans {d : ℕ} {h : ℝ} (hh : 0 ≤ h) {p q r : Node d}
    (a : reach h p q) (b : reach h q r) : reach h p r := by
  intro i
  specialize a i
  specialize b i
  by_cases hp : p.1 = q.1
  · rw [hp] at a ⊢
    rw [if_pos rfl, add_zero] at a
    exact (add_le_add_left a _).trans b
  · rw [if_neg hp] at a
    split_ifs at b ⊢ <;> linarith only [a, b, hh]

/-- Endpoints of a rectangle, with all four required paths. -/
structure Frame (d : ℕ) (h : ℝ) where
  i : Node d
  j : Node d
  l : Node d
  m : Node d
  il : reach h i l
  jl : reach h j l
  im' : reach h i m
  jm : reach h j m

structure Twin (d : ℕ) (k : Type u) [Field k] (h : ℝ) where
  delay : 0 ≤ h
  obj : Node d → ModuleCat.{v} k
  finite : ∀ p, FiniteDimensional k (obj p)
  arr : ∀ {p q : Node d}, reach h p q → obj p →ₗ[k] obj q
  identity : ∀ p (x : obj p), arr (reach_refl h p) x = x
  commute : ∀ {p q r : Node d} (a : reach h p q) (b : reach h q r)
    (c : reach h p r) (x : obj p), arr b (arr a x) = arr c x

namespace Twin
variable {d : ℕ} {k : Type u} [Field k] {h : ℝ} (W : Twin.{u,v} d k h)

def T (Q : Frame d h) :
    (W.obj Q.i × W.obj Q.j) →ₗ[k] (W.obj Q.l × W.obj Q.m) :=
  block (W.arr Q.il) (W.arr Q.jl) (W.arr Q.im') (W.arr Q.jm)

def rank (Q : Frame d h) : ℕ := finrank k (W.T Q).range
def dimension (p : Node d) : ℕ := finrank k (W.obj p)

theorem rectangle_rank (L R : Frame d h) (hl : L.l = R.i) (hm : L.m = R.j) :
    W.rank R + W.rank L ≤ W.dimension R.i + W.dimension R.j := by
  cases L with
  | mk i j a b ia ja ib jb =>
    cases R with
    | mk a' b' c f ac bc af bf =>
      change a = a' at hl
      change b = b' at hm
      subst a'
      subst b'
      letI := W.finite i
      letI := W.finite j
      letI := W.finite a
      letI := W.finite b
      refine complementary_rank (W.arr ia) (W.arr ja) (W.arr ib) (W.arr jb)
        (W.arr ac) (W.arr bc) (W.arr af) (W.arr bf) ?_ ?_ ?_ ?_
      · intro x
        have r := reach_trans W.delay ia ac
        exact (W.commute ia ac r x).trans (W.commute ib bc r x).symm
      · intro y
        have r := reach_trans W.delay ja ac
        exact (W.commute ja ac r y).trans (W.commute jb bc r y).symm
      · intro x
        have r := reach_trans W.delay ia af
        exact (W.commute ia af r x).trans (W.commute ib bf r x).symm
      · intro y
        have r := reach_trans W.delay ja af
        exact (W.commute ja af r y).trans (W.commute jb bf r y).symm

def diag (d : ℕ) (t : ℝ) : Grade d := fun _ => t

/-- At time t the inputs come from p−t and p−(h−t), and the
outputs are at p+t and p+(h−t) respectively. -/
def frame (p : Grade d) (t : ℝ) (ht : t ∈ Icc 0 h) : Frame d h where
  i := (false, p - diag d t)
  j := (true, p - diag d (h-t))
  l := (false, p + diag d t)
  m := (true, p + diag d (h-t))
  il := by intro i; simp [diag]; linarith only [ht.1]
  jl := by intro i; simp [diag]; linarith
  im' := by intro i; simp [diag]; linarith
  jm := by intro i; simp [diag]; linarith only [ht.2]

theorem opposite {t : ℝ} (ht : t ∈ Icc 0 h) : h-t ∈ Icc 0 h :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

/-- Rank of the actual interpolation image at a grade. -/
def r (t : ℝ) (ht : t ∈ Icc 0 h) (p : Grade d) : ℝ :=
  W.rank (frame p t ht)

def m (layer : Bool) (p : Grade d) : ℝ := W.dimension (layer,p)

theorem rank_pair_at (t : ℝ) (ht : t ∈ Icc 0 h) (p : Grade d) :
    W.r t ht p + W.r (h-t) (opposite ht) (p - diag d h) ≤
         W.m false (p - diag d t) + W.m true (p - diag d (h-t)) := by
  unfold r m
  rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
  apply W.rectangle_rank (frame (p - diag d h) (h-t) (opposite ht)) (frame p t ht)
  · apply Prod.ext
    · rfl
    funext i
    simp only [frame, diag, Pi.add_apply, Pi.sub_apply]
    ring
  · apply Prod.ext
    · rfl
    funext i
    simp only [frame, diag, Pi.add_apply, Pi.sub_apply]
    ring

/-- The paired mass bound over the whole Euclidean grade space with the
product Lebesgue measure. Integrability is required here, not a grid cutoff. -/
theorem interpolation_mass (t : ℝ) (ht : t ∈ Icc 0 h)
    (h₁ : Integrable (W.r t ht)) (h₂ : Integrable (W.r (h-t) (opposite ht)))
    (h₃ : Integrable (W.m false)) (h₄ : Integrable (W.m true)) :
    (∫ p, W.r t ht p) + (∫ p, W.r (h-t) (opposite ht) p) ≤
        (∫ p, W.m false p) + (∫ p, W.m true p) := by
  have t₂ := h₂.comp_sub_right (diag d h)
  have t₃ := h₃.comp_sub_right (diag d t)
  have t₄ := h₄.comp_sub_right (diag d (h-t))
  have z := integral_mono (h₁.add t₂) (t₃.add t₄) (W.rank_pair_at t ht)
  simp only [Pi.add_apply] at z
  rw [integral_add h₁ t₂, integral_add t₃ t₄, integral_sub_right_eq_self,
      integral_sub_right_eq_self, integral_sub_right_eq_self] at z
  exact z


/-- Simultaneous increase of all four corners of a rectangle. -/
structure Moves (Q R : Frame d h) : Prop where
  i : reach h Q.i R.i
  j : reach h Q.j R.j
  l : reach h Q.l R.l
  m : reach h Q.m R.m

variable {Q R S : Frame d h}

theorem moves_refl (Q : Frame d h) : Moves Q Q :=
  ⟨reach_refl _ _, reach_refl _ _, reach_refl _ _, reach_refl _ _⟩

theorem moves_trans (hh : 0 ≤ h) (a : Moves Q R) (b : Moves R S) : Moves Q S :=
  ⟨reach_trans hh a.i b.i, reach_trans hh a.j b.j,
   reach_trans hh a.l b.l, reach_trans hh a.m b.m⟩

/-- The actual image comparison for the interpolation when the time
increment is dominated by the spatial delay in every coordinate. -/
theorem frame_moves {p q : Grade d} {t u : ℝ} (ht : t ∈ Icc 0 h) (hu : u ∈ Icc 0 h)
    (hpq : ∀ i, p i + |u - t| ≤ q i) :
    Moves (frame p t ht) (frame q u hu) := by
  have ht' := le_abs_self (u-t)
  have hu' := neg_le_abs (u-t)
  constructor <;> intro a <;> simp only [frame, if_true, diag,
    Pi.add_apply, Pi.sub_apply, add_zero] <;> linarith only [hpq a, ht', hu']

theorem diamond {u v w z : Node d} (a : reach h u v) (b : reach h v z)
    (c : reach h u w) (f : reach h w z) (x : W.obj u) :
    W.arr b (W.arr a x) = W.arr f (W.arr c x) := by
  have r := reach_trans W.delay a b
  exact (W.commute a b r x).trans (W.commute c f r x).symm

theorem transport_range (dlt : Moves Q R) (x : W.obj Q.l × W.obj Q.m)
    (hx : x ∈ (W.T Q).range) :
    ((W.arr dlt.l).prodMap (W.arr dlt.m)) x ∈ (W.T R).range := by
  obtain ⟨⟨a,b⟩, rfl⟩ := LinearMap.mem_range.mp hx
  apply LinearMap.mem_range.mpr
  refine ⟨(W.arr dlt.i a, W.arr dlt.j b), ?_⟩
  apply Prod.ext
  · change W.arr R.il (W.arr dlt.i a) + W.arr R.jl (W.arr dlt.j b) =
      W.arr dlt.l (W.arr Q.il a + W.arr Q.jl b)
    rw [map_add, W.diamond dlt.i R.il Q.il dlt.l, W.diamond dlt.j R.jl Q.jl dlt.l]
  · change W.arr R.im' (W.arr dlt.i a) + W.arr R.jm (W.arr dlt.j b) =
      W.arr dlt.m (W.arr Q.im' a + W.arr Q.jm b)
    rw [map_add, W.diamond dlt.i R.im' Q.im' dlt.m, W.diamond dlt.j R.jm Q.jm dlt.m]

def transport (dlt : Moves Q R) : (W.T Q).range →ₗ[k] (W.T R).range :=
  ((W.arr dlt.l).prodMap (W.arr dlt.m)).restrict (W.transport_range dlt)

theorem transport_identity (x : (W.T Q).range) : W.transport (moves_refl Q) x = x := by
  apply Subtype.ext
  apply Prod.ext
  · exact W.identity _ _
  · exact W.identity _ _

theorem transport_comp (a : Moves Q R) (b : Moves R S) (c : Moves Q S)
    (x : (W.T Q).range) : W.transport b (W.transport a x) = W.transport c x := by
  apply Subtype.ext
  apply Prod.ext
  · exact W.commute a.l b.l c.l _
  · exact W.commute a.m b.m c.m _

/-- At initial time the rank image projects bijectively to the first layer.
This statement holds for any frame in which that input and output agree. -/
theorem left_bijective (hl : Q.i = Q.l) :
    Function.Bijective (fun z : (W.T Q).range => z.val.1) := by
  cases Q with
  | mk i j il m a b c f =>
    change i = il at hl
    subst il
    have graph : ∀ x : W.obj i, ∀ y : W.obj j,
        W.arr c (W.arr a x + W.arr b y) = W.arr c x + W.arr f y := by
      intro x y
      rw [map_add, W.identity i x, W.commute b c f y]
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hxy
      apply Subtype.ext
      apply Prod.ext
      · exact hxy
      · exact (graph x.1 x.2).symm.trans
          ((congrArg (W.arr c) hxy).trans (graph y.1 y.2))
    · intro x
      refine ⟨⟨_, (x,0), rfl⟩, ?_⟩
      change W.arr a x + W.arr b 0 = x
      rw [map_zero, add_zero, W.identity i x]

theorem right_bijective (hr : Q.j = Q.m) :
    Function.Bijective (fun z : (W.T Q).range => z.val.2) := by
  cases Q with
  | mk i j l jm a b c f =>
    change j = jm at hr
    subst jm
    have graph : ∀ x : W.obj i, ∀ y : W.obj j,
        W.arr b (W.arr c x + W.arr f y) = W.arr a x + W.arr b y := by
      intro x y
      rw [map_add, W.identity j y, W.commute c b a x]
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hxy
      apply Subtype.ext
      apply Prod.ext
      · exact (graph x.1 x.2).symm.trans
          ((congrArg (W.arr b) hxy).trans (graph y.1 y.2))
      · exact hxy
    · intro y
      refine ⟨⟨_, (0,y), rfl⟩, ?_⟩
      change W.arr c 0 + W.arr f y = y
      rw [map_zero, zero_add, W.identity j y]

theorem endpoint_left (p : Grade d) :
    Function.Bijective (fun z : (W.T (frame p 0 ⟨le_rfl, W.delay⟩)).range => z.val.1) := by
  apply W.left_bijective
  apply Prod.ext
  · rfl
  funext i
  simp [frame, diag]

theorem endpoint_right (p : Grade d) :
    Function.Bijective (fun z : (W.T (frame p h ⟨W.delay, le_rfl⟩)).range => z.val.2) := by
  apply W.right_bijective
  apply Prod.ext
  · rfl
  funext i
  simp [frame, diag]

end Twin


/-! ## Real-time interpolation supplies the finite subdivision hypothesis -/
theorem sample_path {D : Type u} [AddCommMonoid D] (mass : D →+ ℝ)
    (step : ℝ → D → D → Prop) {h e : ℝ} {X Y : D} (J : ℕ)
    (hh : 0 < h) (hle : h ≤ ((J : ℝ)+1)*e)
    (curve : ℝ → D) (left : curve 0 = X) (right : curve h = Y)
    (small : ∀ a b, a ∈ Icc 0 h → b ∈ Icc 0 h → a ≤ b → b-a ≤ e →
       step e (curve a) (curve b))
    (both : ∀ a, a ∈ Icc 0 h → mass (curve a) + mass (curve (h-a)) ≤ mass X + mass Y) :
    ∃ P : ℕ → D, P 0 = X ∧ P (J+1) = Y ∧
      (∀ i ≤ J, step e (P i) (P (i+1))) ∧
      (∀ i < J, mass (P (i+1)) + mass (P (J-1-i+1)) ≤ mass X + mass Y) := by
  let b : ℝ := h / ((J : ℝ)+1)
  have hj : 0 < (J : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg J) one_pos
  have hb : 0 < b := div_pos hh hj
  have heq : ((J : ℝ)+1) * b = h := mul_div_cancel₀ _ hj.ne'
  have b_le : b ≤ e := (div_le_iff₀ hj).mpr (by rwa [mul_comm])
  have good : ∀ i : ℕ, i ≤ J+1 → (i : ℝ) * b ∈ Icc 0 h := by
    intro i hi
    have hc : (i : ℝ) ≤ (J : ℝ)+1 := by simpa using (Nat.cast_le (α := ℝ)).mpr hi
    exact ⟨mul_nonneg (Nat.cast_nonneg i) hb.le,
       (mul_le_mul_of_nonneg_right hc hb.le).trans heq.le⟩
  refine ⟨fun i => curve (i * b), ?_, ?_, ?_, ?_⟩
  · simpa using left
  · simpa only [Nat.cast_add, Nat.cast_one, heq] using right
  · intro i hi
    apply small _ _ (good i (Nat.le_succ_of_le hi)) (good (i+1) (Nat.succ_le_succ hi))
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hb.le
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
      exact b_le
  · intro i hi
    have hcount : ((J-1-i+1 : ℕ) : ℝ) + ((i+1 : ℕ) : ℝ) = (J : ℝ)+1 := by
      rw [← Nat.cast_add]
      have hj' : J-1-i+1+(i+1) = J+1 := by omega
      rw [hj', Nat.cast_add, Nat.cast_one]
    have border : ((J-1-i+1 : ℕ) : ℝ) * b = h - ((i+1 : ℕ) : ℝ) * b := by
      rw [eq_sub_iff_add_eq, ← add_mul, hcount, heq]
    dsimp only
    rw [border]
    exact both _ (good (i+1) (Nat.succ_le_succ hi.le))

namespace Geometry

variable {D : Type u} [AddCommMonoid D] {G : Geometry D} {h : ℝ}

/-- At a fixed delay, E is the image erosion. The relation models
being isomorphic to a subquotient. In the abstract statement it need not
be supplied with a choice of a realizing mono or epi. -/
structure Erosion (G : Geometry D) (h : ℝ) where
  pos : 0 < h
  E : D →+ D
  below : D → D → Prop
  trans : ∀ {X Y Z}, below X Y → below Y Z → below X Z
  summand : ∀ X Z, below X (X+Z)
  addLeft : ∀ {X Y}, below X Y → ∀ Z, below (Z+X) (Z+Y)
  preserve : ∀ {X Y}, below X Y → below (E X) (E Y)
  mono : ∀ {X Y}, below X Y → G.mass X ≤ G.mass Y
  strict : ∀ {X Y}, below X Y → G.mass X = G.mass Y → X = Y
  factor : ∀ {X Y}, G.step h X Y → below (E X) Y
  next : ∀ X, G.step h X (E X)
  vanish : ∀ X, ∃ j : ℕ, (E : D → D)^[j+1] X = 0

namespace Erosion

variable (L : Erosion G h) {X Z : D}

/-- Interior sum along X, E X, E² X, ... . -/
def aux (X : D) (j : ℕ) : D := inside (fun n => (L.E : D → D)^[n] X) j

theorem aux_succ (X : D) (j : ℕ) :
    L.aux X (j+1) = L.E X + L.E (L.aux X j) := by
  unfold aux inside
  rw [Finset.sum_range_succ', map_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Function.iterate_succ_apply' (L.E : D → D) (i+1) X

theorem residual_below (hz : G.step h (X+Z) Z) (j : ℕ) :
    L.below (L.aux X j + (L.E : D → D)^[j] Z) Z := by
  have hb := L.factor hz
  rw [map_add] at hb
  induction j with
  | zero =>
    have hr := L.summand Z 0
    simpa [aux, inside] using hr
  | succ j ih =>
    rw [L.aux_succ, Function.iterate_succ_apply', add_assoc, ← map_add]
    exact L.trans (L.addLeft (L.preserve ih) _) hb

theorem aux_below (hz : G.step h (X+Z) Z) (j : ℕ) : L.below (L.aux X j) Z :=
  L.trans (L.summand _ _) (L.residual_below hz j)

theorem aux_step {j : ℕ} (hv : (L.E : D → D)^[j+1] X = 0) :
    G.step h (X + L.aux X j) (0 + L.aux X j) := by
  let P : ℕ → D := fun i => (L.E : D → D)^[i] X
  have valid : ∀ i ≤ j, G.step h (P i) (P (i+1)) := by
    intro i _
    unfold P
    rw [Function.iterate_succ_apply']
    exact L.next _
  have hs := G.telescope P j valid
  change G.step h (X + L.aux X j) ((L.E : D → D)^[j+1] X + L.aux X j) at hs
  rwa [hv] at hs

theorem cost_zero_exact {j : ℕ} (hv : (L.E : D → D)^[j+1] X = 0) :
    G.cost X 0 h = G.mass (L.aux X j) := by
  apply le_antisymm (G.cost_le (L.aux_step hv))
  apply G.le_cost L.pos
  intro W hw
  rw [zero_add] at hw
  exact L.mono (L.aux_below hw j)

theorem least_stabilizer (X : D) :
    ∃ U : D, G.step h (X+U) U ∧ G.cost X 0 h = G.mass U ∧
       ∀ V, G.step h (X+V) V → L.below U V ∧ (G.mass V = G.cost X 0 h → V = U) := by
  obtain ⟨j,hj⟩ := L.vanish X
  have hs := L.aux_step hj
  rw [zero_add] at hs
  refine ⟨L.aux X j, hs, L.cost_zero_exact hj, ?_⟩
  intro V hv
  have hp := L.aux_below hv j
  refine ⟨hp, ?_⟩
  intro m
  rw [L.cost_zero_exact hj] at m
  exact (L.strict hp m.symm).symm

theorem commute_nsmul (n i : ℕ) (X : D) :
    (L.E : D → D)^[i] (n • X) = n • (L.E : D → D)^[i] X := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ i X, ih, map_nsmul]

theorem aux_nsmul (n i : ℕ) (X : D) : L.aux (n • X) i = n • L.aux X i := by
  unfold aux inside
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact L.commute_nsmul n (j+1) X

include L in
theorem cost_zero_nsmul (X : D) (n : ℕ) :
    G.cost (n • X) 0 h = (n : ℝ) * G.cost X 0 h := by
  obtain ⟨j,hj⟩ := L.vanish X
  have hp : (L.E : D → D)^[j+1] (n • X) = 0 := by
    rw [L.commute_nsmul, hj, smul_zero]
  rw [L.cost_zero_exact hp, L.cost_zero_exact hj, L.aux_nsmul, map_nsmul, nsmul_eq_mul]

end Erosion

theorem dist_zero_nsmul (erosions : ∀ (h : ℝ), 0 < h → Erosion G h) (X : D) (n : ℕ) :
    G.dist (n • X) 0 = (n : ℝ) * G.dist X 0 := by
  apply tendsto_nhds_unique (G.dist_limit _ _)
  apply ((G.dist_limit X 0).const_mul (n : ℝ)).congr'
  filter_upwards [eventually_pos] with e he
  rw [(erosions e he).cost_zero_nsmul]
  ring

theorem normalized_zero_eq (erosions : ∀ (h : ℝ), 0 < h → Erosion G h) (X : D) :
    G.normalized X 0 = G.dist X 0 := by
  apply le_antisymm (G.normalized_le_dist X 0)
  apply G.le_normalized
  intro n hn
  rw [smul_zero, dist_zero_nsmul erosions, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

end Geometry


/-! ## Additive observations from decreasing rank profiles

The profile can already include the normalization by the generator count
and the integration over a fixed spatial box. Interval integration below
is in the remaining radius variable. No right continuity of the profile is
needed, only its integrability on bounded nonnegative intervals.
-/
namespace Geometry

variable {D : Type u} [AddCommMonoid D] {G : Geometry D}

structure RankProfile (G : Geometry D) where
  value : ℝ → D →+ ℝ
  integ : ∀ X a b, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => value t X) volume a b
  pos : ∀ X t, 0 ≤ t → 0 ≤ value t X
  control : ∀ X t, 0 ≤ t → value t X ≤ G.mass X
  shifted : ∀ X Y h, 0 < h → G.step h X Y →
    ∀ t, 0 ≤ t → value (t+h) X ≤ value t Y

namespace RankProfile

variable (P : RankProfile G) {a b : ℝ}

def observable (ha : 0 ≤ a) (hab : a ≤ b) : D →+ ℝ where
  toFun X := ∫ t in a..b, P.value t X
  map_zero' := by simp
  map_add' X Y := by
    simp only [map_add]
    exact intervalIntegral.integral_add (P.integ X a b ha hab) (P.integ Y a b ha hab)

theorem one_step (ha : 0 ≤ a) (hab : a ≤ b)
    (X Y : D) (h : ℝ) (hh : 0 < h) (hs : G.step h X Y) :
    P.observable ha hab X - P.observable ha hab Y ≤ h * G.mass X := by
  have hh₁ : a ≤ a+h := le_add_of_nonneg_right hh.le
  have hh₂ : b ≤ b+h := le_add_of_nonneg_right hh.le
  have ah : 0 ≤ a+h := ha.trans hh₁
  have ab : a+h ≤ b+h := add_le_add_left hab h
  have shift : IntervalIntegrable (fun t => P.value (t+h) X) volume a b :=
    (IntervalIntegrable.comp_add_right_iff (f := fun t => P.value t X) (c := h)).mpr
      (P.integ X _ _ ah ab)
  have ht := intervalIntegral.integral_mono_on hab shift (P.integ Y _ _ ha hab)
    (fun t hm => P.shifted X Y h hh hs t (ha.trans hm.1))
  rw [intervalIntegral.integral_comp_add_right (fun t => P.value t X) h] at ht
  have hi := intervalIntegral.integral_mono_on hh₁ (P.integ X _ _ ha hh₁)
    (intervalIntegrable_const (c := G.mass X))
    (fun t hm => P.control X t (ha.trans hm.1))
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hi
  have nn : 0 ≤ ∫ t in b..b+h, P.value t X :=
    intervalIntegral.integral_nonneg hh₂ (fun t hm => P.pos X t (ha.trans (hab.trans hm.1)))
  have hleft := intervalIntegral.integral_add_adjacent_intervals
    (P.integ X _ _ ha hab) (P.integ X _ _ (ha.trans hab) hh₂)
  have hright := intervalIntegral.integral_add_adjacent_intervals
    (P.integ X _ _ ha hh₁) (P.integ X _ _ ah ab)
  change (∫ t in a..b, P.value t X) - (∫ t in a..b, P.value t Y) ≤ _
  linarith only [ht, hi, nn, hleft, hright]

theorem dist_bound (ha : 0 ≤ a) (hab : a ≤ b) (X Y : D) :
    |P.observable ha hab X - P.observable ha hab Y| ≤ G.dist X Y :=
  G.additive_test _ (P.one_step ha hab) X Y

theorem normalized_bound (ha : 0 ≤ a) (hab : a ≤ b) (X Y : D) :
    |P.observable ha hab X - P.observable ha hab Y| ≤ G.normalized X Y :=
  G.normalized_test _ (P.one_step ha hab) X Y

/-- A strict profile gap on any positive-length interval proves
separation, even after normalization by repetitions. -/
theorem interval_gap (ha : 0 ≤ a) (hab : a < b) (X Y : D) (ε : ℝ) (he : 0 < ε)
    (gap : ∀ t ∈ Icc a b, P.value t Y + ε ≤ P.value t X) :
    0 < G.normalized X Y := by
  have hfe := (P.integ Y a b ha hab.le).add (intervalIntegrable_const (c := ε))
  have h := intervalIntegral.integral_mono_on hab.le hfe (P.integ X _ _ ha hab.le) gap
  rw [intervalIntegral.integral_add (P.integ Y _ _ ha hab.le)
    (intervalIntegrable_const (c := ε)), intervalIntegral.integral_const, smul_eq_mul] at h
  have hp := (abs_sub_le_iff.mp (P.normalized_bound ha hab.le X Y)).1
  change (∫ t in a..b, P.value t X) - (∫ t in a..b, P.value t Y) ≤ _ at hp
  have lt : 0 < (b-a)*ε := mul_pos (sub_pos.mpr hab) he
  linarith only [h, hp, lt]

end RankProfile
end Geometry


/-! ## Additive change of model and formal differences -/
namespace Geometry

variable {D : Type u} {D' : Type v} [AddCommMonoid D] [AddCommMonoid D']
  (G : Geometry D) (H : Geometry D') (F : D →+ D')

theorem cost_functor {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ U, H.mass (F U) ≤ C * G.mass U)
    (hf : ∀ h, 0 < h → ∀ X Y, G.step h X Y → H.step h (F X) (F Y))
    {e : ℝ} (he : 0 < e) (X Y : D) :
    H.cost (F X) (F Y) e ≤ C * G.cost X Y e := by
  have hl : ∀ Z, G.step e (X+Z) (Y+Z) → H.cost (F X) (F Y) e ≤ C * G.mass Z := by
    intro Z hz
    have hp := hf e he _ _ hz
    rw [map_add, map_add] at hp
    exact (H.cost_le hp).trans (hm Z)
  rcases hc.eq_or_lt with hz | hp
  · obtain ⟨Z,hw⟩ := G.stabilizer_exists he X Y
    simpa only [← hz, zero_mul] using hl Z hw
  · rw [mul_comm, ← div_le_iff₀ hp]
    apply G.le_cost he
    intro Z hw
    rw [div_le_iff₀ hp, mul_comm (G.mass Z)]
    exact hl Z hw

theorem dist_functor {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ U, H.mass (F U) ≤ C * G.mass U)
    (hf : ∀ h, 0 < h → ∀ X Y, G.step h X Y → H.step h (F X) (F Y))
    (X Y : D) :
    H.dist (F X) (F Y) ≤ C * G.dist X Y := by
  apply le_of_tendsto_of_tendsto (H.dist_limit _ _) ((G.dist_limit X Y).const_mul C)
  filter_upwards [eventually_pos] with h hh
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (G.cost_functor H F hc hm hf hh X Y) hh.le

theorem normalized_functor {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ U, H.mass (F U) ≤ C * G.mass U)
    (hf : ∀ h, 0 < h → ∀ X Y, G.step h X Y → H.step h (F X) (F Y))
    (X Y : D) :
    H.normalized (F X) (F Y) ≤ C * G.normalized X Y := by
  apply le_of_tendsto_of_tendsto' (H.normalized_limit _ _) ((G.normalized_limit X Y).const_mul C)
  intro n
  have ht := G.dist_functor H F hc hm hf (n • X) (n • Y)
  rw [map_nsmul, map_nsmul] at ht
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

/-- An equality of formal differences can include a common stabilizing
summand. No cancellation property of the underlying monoid is needed. -/
theorem normalized_congr {X Y U V Z : D} (h : X + V + Z = U + Y + Z) :
    G.normalized X Y = G.normalized U V := by
  calc
    _ = G.normalized (X+V+Z) (Y+V+Z) := by rw [G.normalized_cancel, G.normalized_cancel]
    _ = G.normalized (U+Y+Z) (V+Y+Z) := by rw [h, add_comm Y V]
    _ = _ := by rw [G.normalized_cancel, G.normalized_cancel]

theorem normalized_add (X Y U V : D) :
    G.normalized (X+U) (Y+V) ≤ G.normalized X Y + G.normalized U V := by
  have hp := G.normalized_triangle (X+U) (Y+U) (Y+V)
  rw [G.normalized_cancel, add_comm Y U, add_comm Y V, G.normalized_cancel] at hp
  rwa [add_comm V Y] at hp

theorem stabilized_raw_formula (X Y : D) :
    G.dist X Y = sInf {r : ℝ | ∃ Z, G.mean (X+Z) (Y+Z) * G.raw (X+Z) (Y+Z) = r} := by
  let S : Set ℝ := {r : ℝ | ∃ Z, G.mean (X+Z) (Y+Z) * G.raw (X+Z) (Y+Z) = r}
  have hlow : ∀ r ∈ S, G.dist X Y ≤ r := by
    rintro _ ⟨Z, rfl⟩
    rw [← G.dist_cancel X Y Z]
    exact G.dist_le_mean_raw _ _
  have hnon : S.Nonempty := ⟨_, 0, rfl⟩
  refine le_antisymm (le_csInf hnon hlow) ?_
  apply le_envelope
  intro h hh
  rw [mul_comm, ← div_le_iff₀ hh, ← sub_le_iff_le_add]
  apply G.le_cost hh
  intro Z hz
  have hp : sInf S ≤ G.mean (X+Z) (Y+Z) * G.raw (X+Z) (Y+Z) :=
    csInf_le ⟨_, hlow⟩ ⟨Z, rfl⟩
  have hl := hp.trans (mul_le_mul_of_nonneg_left (G.raw_le hh hz) (G.mean_nonneg _ _))
  rw [G.mean_add] at hl
  change sInf S / h - G.mean X Y ≤ G.mass Z
  linarith only [(div_le_iff₀ hh).mpr hl]

end Geometry

end TensorTDA.R2.Mass

#print axioms TensorTDA.R2.Mass.values_nonempty
#print axioms TensorTDA.R2.Mass.values_below
#print axioms TensorTDA.R2.Mass.envelope_nonneg
#print axioms TensorTDA.R2.Mass.envelope_le
#print axioms TensorTDA.R2.Mass.le_envelope
#print axioms TensorTDA.R2.Mass.rounded_bound
#print axioms TensorTDA.R2.Mass.tends_zero_right
#print axioms TensorTDA.R2.Mass.eventually_pos
#print axioms TensorTDA.R2.Mass.stabilization_limit
#print axioms TensorTDA.R2.Mass.Geometry.mean_nonneg
#print axioms TensorTDA.R2.Mass.Geometry.mean_add
#print axioms TensorTDA.R2.Mass.Geometry.step_exists
#print axioms TensorTDA.R2.Mass.Geometry.telescope
#print axioms TensorTDA.R2.Mass.Geometry.mass_inside
#print axioms TensorTDA.R2.Mass.Geometry.stabilizer_exists
#print axioms TensorTDA.R2.Mass.Geometry.admissible_nonempty
#print axioms TensorTDA.R2.Mass.Geometry.admissible_below
#print axioms TensorTDA.R2.Mass.Geometry.cost_nonneg
#print axioms TensorTDA.R2.Mass.Geometry.cost_le
#print axioms TensorTDA.R2.Mass.Geometry.le_cost
#print axioms TensorTDA.R2.Mass.Geometry.cost_step_zero
#print axioms TensorTDA.R2.Mass.Geometry.cost_symm
#print axioms TensorTDA.R2.Mass.Geometry.cost_triangle
#print axioms TensorTDA.R2.Mass.Geometry.cost_cancel
#print axioms TensorTDA.R2.Mass.Geometry.cost_refines
#print axioms TensorTDA.R2.Mass.Geometry.dist_limit
#print axioms TensorTDA.R2.Mass.Geometry.dist_nonneg
#print axioms TensorTDA.R2.Mass.Geometry.dist_le_scale
#print axioms TensorTDA.R2.Mass.Geometry.dist_eq_zero_self
#print axioms TensorTDA.R2.Mass.Geometry.dist_symm
#print axioms TensorTDA.R2.Mass.Geometry.dist_triangle
#print axioms TensorTDA.R2.Mass.Geometry.dist_cancel
#print axioms TensorTDA.R2.Mass.Geometry.dist_add
#print axioms TensorTDA.R2.Mass.Geometry.raw_le
#print axioms TensorTDA.R2.Mass.Geometry.dist_le_step
#print axioms TensorTDA.R2.Mass.Geometry.dist_le_mean_raw
#print axioms TensorTDA.R2.Mass.Geometry.dominated_by_dist
#print axioms TensorTDA.R2.Mass.Geometry.maximal
#print axioms TensorTDA.R2.Mass.Geometry.additive_test
#print axioms TensorTDA.R2.Mass.Geometry.eq_of_dist_zero
#print axioms TensorTDA.R2.Mass.Geometry.recycle
#print axioms TensorTDA.R2.Mass.Geometry.cost_recycle
#print axioms TensorTDA.R2.Mass.Geometry.mean_nsmul
#print axioms TensorTDA.R2.Mass.Geometry.dist_nsmul_le
#print axioms TensorTDA.R2.Mass.Geometry.dist_subadditive
#print axioms TensorTDA.R2.Mass.Geometry.bounded_div
#print axioms TensorTDA.R2.Mass.Geometry.normalized_limit
#print axioms TensorTDA.R2.Mass.Geometry.normalized_le
#print axioms TensorTDA.R2.Mass.Geometry.le_normalized
#print axioms TensorTDA.R2.Mass.Geometry.normalized_nonneg
#print axioms TensorTDA.R2.Mass.Geometry.normalized_le_dist
#print axioms TensorTDA.R2.Mass.Geometry.budget_le
#print axioms TensorTDA.R2.Mass.Geometry.le_budget
#print axioms TensorTDA.R2.Mass.Geometry.normalized_le_budget
#print axioms TensorTDA.R2.Mass.Geometry.budget_le_normalized
#print axioms TensorTDA.R2.Mass.Geometry.uniform_bound
#print axioms TensorTDA.R2.Mass.Geometry.budget_limit
#print axioms TensorTDA.R2.Mass.Geometry.normalized_triangle
#print axioms TensorTDA.R2.Mass.Geometry.normalized_symm
#print axioms TensorTDA.R2.Mass.Geometry.normalized_cancel
#print axioms TensorTDA.R2.Mass.Geometry.normalized_zero_self
#print axioms TensorTDA.R2.Mass.Geometry.normalized_nsmul
#print axioms TensorTDA.R2.Mass.Geometry.normalized_test
#print axioms TensorTDA.R2.Mass.Geometry.eq_of_normalized_zero
#print axioms TensorTDA.R2.Mass.Geometry.normalized_maximal
#print axioms TensorTDA.R2.Mass.Geometry.le_budget_iff
#print axioms TensorTDA.R2.Mass.Geometry.budget_forward
#print axioms TensorTDA.R2.Mass.Geometry.budget_pullback
#print axioms TensorTDA.R2.Mass.Geometry.budget_invariance
#print axioms TensorTDA.R2.Mass.Geometry.normalized_invariance
#print axioms TensorTDA.R2.Mass.block_apply
#print axioms TensorTDA.R2.Mass.sign_involutive
#print axioms TensorTDA.R2.Mass.sign_rank
#print axioms TensorTDA.R2.Mass.complementary_zero
#print axioms TensorTDA.R2.Mass.complementary_rank
#print axioms TensorTDA.R2.Mass.reach_refl
#print axioms TensorTDA.R2.Mass.reach_trans
#print axioms TensorTDA.R2.Mass.Twin.rectangle_rank
#print axioms TensorTDA.R2.Mass.Twin.opposite
#print axioms TensorTDA.R2.Mass.Twin.rank_pair_at
#print axioms TensorTDA.R2.Mass.Twin.interpolation_mass
#print axioms TensorTDA.R2.Mass.Twin.moves_refl
#print axioms TensorTDA.R2.Mass.Twin.moves_trans
#print axioms TensorTDA.R2.Mass.Twin.frame_moves
#print axioms TensorTDA.R2.Mass.Twin.diamond
#print axioms TensorTDA.R2.Mass.Twin.transport_range
#print axioms TensorTDA.R2.Mass.Twin.transport_identity
#print axioms TensorTDA.R2.Mass.Twin.transport_comp
#print axioms TensorTDA.R2.Mass.Twin.left_bijective
#print axioms TensorTDA.R2.Mass.Twin.right_bijective
#print axioms TensorTDA.R2.Mass.Twin.endpoint_left
#print axioms TensorTDA.R2.Mass.Twin.endpoint_right
#print axioms TensorTDA.R2.Mass.sample_path
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.aux_succ
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.residual_below
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.aux_below
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.aux_step
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.cost_zero_exact
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.least_stabilizer
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.commute_nsmul
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.aux_nsmul
#print axioms TensorTDA.R2.Mass.Geometry.Erosion.cost_zero_nsmul
#print axioms TensorTDA.R2.Mass.Geometry.dist_zero_nsmul
#print axioms TensorTDA.R2.Mass.Geometry.normalized_zero_eq
#print axioms TensorTDA.R2.Mass.Geometry.RankProfile.one_step
#print axioms TensorTDA.R2.Mass.Geometry.RankProfile.dist_bound
#print axioms TensorTDA.R2.Mass.Geometry.RankProfile.normalized_bound
#print axioms TensorTDA.R2.Mass.Geometry.RankProfile.interval_gap
#print axioms TensorTDA.R2.Mass.Geometry.cost_functor
#print axioms TensorTDA.R2.Mass.Geometry.dist_functor
#print axioms TensorTDA.R2.Mass.Geometry.normalized_functor
#print axioms TensorTDA.R2.Mass.Geometry.normalized_congr
#print axioms TensorTDA.R2.Mass.Geometry.normalized_add
#print axioms TensorTDA.R2.Mass.Geometry.stabilized_raw_formula
