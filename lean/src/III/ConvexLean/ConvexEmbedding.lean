import TDA.Persistence.Geometry
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring

/-!
# Closed convex upsets realize finite directed costs

The normal vectors are strictly positive and integral. Multiplying each defining
inequality by the common positive denominator keeps the proof polynomial.
The embedding works for asymmetric, real-valued costs, including zero off the diagonal.
-/
namespace TDA.ConvexPlanar
noncomputable section

/-- A bounded directed pseudometric. The triangle inequality is oriented. -/
structure Cost (S : Type) where
  d : S → S → ℝ
  cap : ℝ
  nonneg : ∀ v w, 0 ≤ d v w
  bounded : ∀ v w, d v w ≤ cap
  diagonal : ∀ v, d v v = 0
  triangle : ∀ u v w, d u w ≤ d u v + d v w

namespace Cost
variable {S : Type} [Fintype S] (D : Cost S)

/-- Number of vertices plus one. -/
def denom (S : Type) [Fintype S] : ℝ := (Fintype.card S : ℝ) + 1

theorem denom_pos (S : Type) [Fintype S] : 0 < denom S :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

/-- The index of each vertex in the range from one through the cardinality. -/
def label (v : S) : ℝ := Planar.index v

theorem label_pos (v : S) : 0 < label v :=
  Nat.cast_pos.mpr (Nat.succ_pos _)

theorem label_lt (v : S) : label v < denom S := by
  unfold label denom Planar.index
  exact_mod_cast Nat.succ_lt_succ (Fintype.equivFin S v).isLt

private theorem label_step {i j : S} (h : Planar.index i < Planar.index j) :
    label i + 1 ≤ label j := by
  unfold label
  exact_mod_cast h

theorem label_separated {i j : S} (h : i ≠ j) : 1 ≤ (label i - label j)^2 := by
  rcases lt_trichotomy (Planar.index i) (Planar.index j) with ha | ha | ha
  · have hp := label_step ha
    nlinarith only [hp, sq_nonneg (label i - label j + 1)]
  · exact (h ((Fintype.equivFin S).injective (Fin.ext (Nat.succ.inj ha)))).elim
  · have hp := label_step ha
    nlinarith only [hp, sq_nonneg (label i - label j - 1)]

/-- Affine functional multiplied through by the common denominator. -/
def test (j : S) (p : Plane) : ℝ :=
  label j * p.1 + (denom S - label j) * p.2 + denom S * (D.cap + 1) * label j ^ 2

/-- At this grade only the constraint in row i can be active. -/
def point (i : S) : Plane :=
  ((D.cap + 1) * (label i ^ 2 - 2 * denom S * label i), (D.cap + 1) * label i ^ 2)

theorem test_shift (j : S) (p : Plane) (t : ℝ) :
    D.test j (shift p t) = D.test j p + denom S * t := by
  unfold test shift
  ring

theorem test_point (i j : S) :
    D.test j (D.point i) = denom S * ((D.cap + 1) * (label i - label j)^2) := by
  unfold test point
  ring

theorem test_mono (j : S) : Monotone (D.test j) := by
  intro p q hpq
  unfold test
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hpq.1 (label_pos j).le)
    (mul_le_mul_of_nonneg_left hpq.2 (sub_nonneg.mpr (label_lt j).le))) le_rfl

theorem test_affine (j : S) (p q : Plane) {a b : ℝ} (hab : a + b = 1) :
    D.test j (a • p + b • q) = a * D.test j p + b * D.test j q := by
  simp only [test, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h := congrArg (fun x => x * (denom S * (D.cap + 1) * label j ^ 2)) hab
  linarith only [h]

theorem test_continuous (j : S) : Continuous (D.test j) :=
  ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).add continuous_const

/-- Simultaneous affine half-space constraints, with one row per vertex. -/
def region (v : S) : Set Plane := {p | ∀ j, denom S * D.d j v ≤ D.test j p}

/-- Every row of the cost table is read exactly along one diagonal line.
The equivalence even holds for negative translation amounts. -/
theorem probe (i v : S) (t : ℝ) : shift (D.point i) t ∈ D.region v ↔ D.d i v ≤ t := by
  constructor
  · intro h
    have hi := h i
    rw [test_shift, test_point, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, mul_zero, zero_add] at hi
    exact (mul_le_mul_iff_right₀ (denom_pos S)).mp hi
  · intro h j
    rw [test_shift, test_point, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (denom_pos S).le
    by_cases hij : i = j
    · subst j
      simpa using h
    · have ht : 0 ≤ t := (D.nonneg i v).trans h
      have hc : 0 ≤ D.cap := (D.nonneg i v).trans (D.bounded i v)
      have hm := mul_le_mul_of_nonneg_left (label_separated hij)
        (add_nonneg hc zero_le_one)
      linarith only [D.bounded j v, hm, ht]

theorem point_mem (v : S) : D.point v ∈ D.region v := by
  simpa only [shift_zero] using (D.probe v v 0).mpr (D.diagonal v).le

/-- The region is nonempty and upward closed in the product order. -/
def upset (v : S) : Upset where
  carrier := D.region v
  upper := fun _ _ hpq hp j => (hp j).trans (D.test_mono j hpq)
  nonempty := ⟨D.point v, D.point_mem v⟩

theorem convex (v : S) : Convex ℝ (D.upset v).carrier := by
  intro p hp q hq a b ha hb hab j
  rw [test_affine D j p q hab]
  calc
    denom S * D.d j v = (a + b) * (denom S * D.d j v) := by rw [hab, one_mul]
    _ = _ := add_mul _ _ _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hp j) ha)
        (mul_le_mul_of_nonneg_left (hq j) hb)

theorem closed (v : S) : IsClosed (D.upset v).carrier := by
  change IsClosed {p | ∀ j, denom S * D.d j v ≤ D.test j p}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (D.test_continuous j)

/-- Shifted inclusion has exactly the prescribed threshold for every ordered pair. -/
theorem covers (v w : S) (t : ℝ) :
    Covers (D.upset v) (D.upset w) t ↔ D.d v w ≤ t := by
  constructor
  · intro h
    exact (D.probe v w t).mp (h _ (D.point_mem v))
  · intro h p hp j
    rw [test_shift]
    have h' := (D.triangle j v w).trans (add_le_add le_rfl h)
    have hm := mul_le_mul_of_nonneg_left h' (denom_pos S).le
    rw [mul_add] at hm
    exact hm.trans (add_le_add (hp j) le_rfl)

end Cost

/-- Any finite directed pseudometric is realized by closed convex planar upsets.
The witness points recover all directed distances simultaneously. -/
theorem convex_realization {S : Type} [Fintype S] (D : Cost S) :
    ∃ (U : S → Upset) (p : S → Plane),
      (∀ i, Convex ℝ (U i).carrier ∧ IsClosed (U i).carrier) ∧
      (∀ i j t, shift (p i) t ∈ U j ↔ D.d i j ≤ t) ∧
      (∀ i j t, Covers (U i) (U j) t ↔ D.d i j ≤ t) :=
  ⟨D.upset, D.point, fun i => ⟨D.convex i, D.closed i⟩, D.probe, D.covers⟩

#print axioms convex_realization

end
end TDA.ConvexPlanar
