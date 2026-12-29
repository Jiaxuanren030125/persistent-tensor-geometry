import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Choose

/-!
# Simultaneous rank tests on tuples of finite-field conjugates

The reference rank is taken over the fraction field of the **rotated
univariate** polynomial matrix. This file allows repeated exponents,
rectangular matrices, and matrices of generic rank zero.

* `exists_orbit_bound` and `sum_orbit_defect` cover one ordered tuple.
* `sum_width_bound` counts tuples by their actual optimized widths.
* `SplitProbe` records the structural hypotheses on a block decomposition.
* `irreducible_arbitrary_lower` and `irreducible_ground_lower` treat
  finite-randomness adaptive recovery from actual block diagonal ranks.
* `RotationExample.unrotated_fails` rules out an incorrect reference rank.

The conversion of a particular persistence module to this split query
model lies outside the formalization.
-/

noncomputable section

namespace PTG.OrbitBound

open Polynomial Matrix

variable {n k q m d D : ℕ}

section Rotation

private theorem tail_lt {a t : ℕ} (ha : a < n) (ht : n - t < a) : n - 1 - a < t - 1 := by
  omega

private theorem tail_inj {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : n - 1 - a = n - 1 - b) : a = b := by
  omega

/-- One rotation places all entries in the initial closed interval
`[0, n - ⌈n/k⌉]`. Each bad rotation would be determined by a witness index
and one of the final `⌈n/k⌉ - 1` positions. -/
theorem exists_rotation (hn : 0 < n) (hk : 0 < k) (e : Fin k → Fin n) :
    ∃ r : Fin n, ∀ j, (e j + r).val ≤ n - n ⌈/⌉ k := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  by_contra! h
  choose j hj using h
  let code : Fin n → Fin k × Fin (n ⌈/⌉ k - 1) := fun r =>
    (j r, ⟨n - 1 - (e (j r) + r).val, tail_lt (e (j r) + r).isLt (hj r)⟩)
  have hinj : Function.Injective code := by
    intro r s hrs
    have hj' : j r = j s := congrArg Prod.fst hrs
    have ht : n - 1 - (e (j r) + r).val = n - 1 - (e (j s) + s).val :=
      congrArg (fun a => a.2.val) hrs
    rw [hj'] at ht
    apply add_left_cancel (a := e (j s))
    exact Fin.ext (tail_inj (e (j s) + r).isLt (e (j s) + s).isLt ht)
  have hsize : n ≤ k * (n ⌈/⌉ k - 1) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective code hinj
  have hpos : 0 < n ⌈/⌉ k := by
    by_contra! hzero
    have hbad := (ceilDiv_le_iff_le_mul hk).mp hzero
    simp [hn.ne'] at hbad
  have := (ceilDiv_le_iff_le_mul hk).mpr hsize
  omega

/-- The same bound stated with natural-number remainders. -/
theorem exists_rotation_mod (hn : 0 < n) (hk : 0 < k) (e : Fin k → Fin n) :
    ∃ r < n, ∀ j, ((e j).val + r) % n ≤ n - n ⌈/⌉ k := by
  obtain ⟨r, hr⟩ := exists_rotation hn hk e
  exact ⟨r.val, r.isLt, by simpa only [Fin.val_add] using hr⟩

end Rotation

section Degrees

variable {K σ I J : Type*} [Field K]

/-- A multi-affine rank test in `k` variables has total degree at most `k`. -/
theorem totalDegree_le_of_multiaffine (p : MvPolynomial (Fin k) K)
    (h : ∀ j, p.degreeOf j ≤ 1) : p.totalDegree ≤ k := by
  refine p.totalDegree_le_degrees_card.trans ?_
  have hsum : ∑ j : Fin k, p.degrees.count j = p.degrees.card :=
    Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _
  rw [← hsum]
  calc
    _ ≤ ∑ _ : Fin k, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← MvPolynomial.degreeOf_def]
      exact h j
    _ = k := by simp

/-- Substitution into a multivariate polynomial of bounded total degree. -/
theorem natDegree_substitute (p : MvPolynomial σ K) (g : σ → K[X])
    (hg : ∀ i, (g i).natDegree ≤ D) :
    (MvPolynomial.eval₂Hom C g p).natDegree ≤ p.totalDegree * D := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree hs))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i))

/-- The degree of a determinant is bounded by the sum of the column bounds. -/
theorem natDegree_det_columns [Fintype I] [DecidableEq I]
    (A : Matrix I I K[X]) (b : I → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ b j) :
    A.det.natDegree ≤ ∑ j, b j := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro s _
  refine (natDegree_smul_le _ _).trans ?_
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => h (s j) j)

/-- Uniform degree bound for any square submatrix, including the empty one. -/
theorem natDegree_minor (A : Matrix I J K[X]) (h : ∀ i j, (A i j).natDegree ≤ D)
    (u : Fin m → I) (v : Fin m → J) :
    (A.submatrix u v).det.natDegree ≤ m * D := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    natDegree_det_columns (A.submatrix u v) (fun _ => D) (fun i j => h (u i) (v j))

end Degrees

section Minors

variable {K L R I J : Type*} [Field K] [Field L] [CommRing R]

private theorem independent_subfamily {V : Type*} [AddCommGroup V] [Module K V] [Fintype I]
    (v : I → V) (hm : Module.finrank K (Submodule.span K (Set.range v)) = m) :
    ∃ a : Fin m → I, Function.Injective a ∧ LinearIndependent K (v ∘ a) := by
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' K v
  letI : Fintype κ := Fintype.ofInjective a ha
  have hκ : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hlin, hspan, hm]
  let s := (Fintype.equivFinOfCardEq hκ).symm
  exact ⟨a ∘ s, ha.comp s.injective, hlin.comp s s.injective⟩

variable [Fintype J]

/-- A nonvanishing minor witnesses a lower bound on field rank. -/
theorem le_rank_of_minor (A : Matrix I J K) (u : Fin m → I) (v : Fin m → J)
    (h : (A.submatrix u v).det ≠ 0) : m ≤ A.rank := by
  have hu : IsUnit (A.submatrix u v) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hr := A.rank_submatrix_le u v
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hr

variable [Fintype I]

/-- A matrix over a field has a nonvanishing minor of order its rank.
First select independent columns, then independent rows. -/
theorem exists_rank_minor (A : Matrix I J K) (hm : A.rank = m) :
    ∃ (u : Fin m → I) (v : Fin m → J),
      Function.Injective u ∧ Function.Injective v ∧ (A.submatrix u v).det ≠ 0 := by
  obtain ⟨v, hv, hcol⟩ := independent_subfamily A.col
    (A.rank_eq_finrank_span_cols.symm.trans hm)
  let B := A.submatrix id v
  have hb : B.rank = m := by
    have hc : LinearIndependent K B.col := hcol
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hc, Fintype.card_fin]
  obtain ⟨u, hu, hrow⟩ := independent_subfamily B.row
    (B.rank_eq_finrank_span_row.symm.trans hb)
  refine ⟨u, v, hu, hv, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  exact hrow

/-- Comparison between arbitrary field specialization and an embedding of
the coefficient ring into a field. -/
theorem rank_map_le_of_injective (A : Matrix I J R) (f : R →+* K) (g : R →+* L)
    (hg : Function.Injective g) : (A.map f).rank ≤ (A.map g).rank := by
  obtain ⟨u, v, _, _, h⟩ := exists_rank_minor (A.map f) rfl
  apply le_rank_of_minor _ u v
  rw [Matrix.submatrix_map] at h ⊢
  change (f.mapMatrix _).det ≠ 0 at h
  change (g.mapMatrix _).det ≠ 0
  rw [← RingHom.map_det] at h ⊢
  intro hz
  have hzero := hg (hz.trans (map_zero g).symm)
  exact h (by rw [hzero, map_zero])

end Minors

section Width

/-- Largest exponent after a specified rotation. -/
def peak (e : Fin k → Fin n) (r : Fin n) : ℕ := Finset.univ.sup fun j => (e j + r).val

theorem le_peak (e : Fin k → Fin n) (r : Fin n) (j : Fin k) :
    (e j + r).val ≤ peak e r :=
  Finset.le_sup (s := Finset.univ) (f := fun l => (e l + r).val) (Finset.mem_univ j)

private theorem exists_optimal (hn : 0 < n) (e : Fin k → Fin n) :
    ∃ r : Fin n, ∀ s, peak e r ≤ peak e s := by
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ (peak e)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨r, fun s => hr s (Finset.mem_univ s)⟩

/-- A minimizing rotation, with no special tie-breaking rule. -/
def optimal (hn : 0 < n) (e : Fin k → Fin n) : Fin n := (exists_optimal hn e).choose

/-- Length of the shortest closed cyclic interval containing the tuple. -/
def width (hn : 0 < n) (e : Fin k → Fin n) : ℕ := peak e (optimal hn e)

theorem width_le (hn : 0 < n) (hk : 0 < k) (e : Fin k → Fin n) :
    width hn e ≤ n - n ⌈/⌉ k := by
  obtain ⟨s, hs⟩ := exists_rotation hn hk e
  exact ((exists_optimal hn e).choose_spec s).trans (Finset.sup_le fun j _ => hs j)


variable {L : ℕ}

/-- If every rotation reaches at least `n - L`, every interval of length
`L` ending before the cut has a tuple entry. -/
private theorem interval_hit (e : Fin k → Fin n) (i : Fin k)
    (hl : ∀ r, n - L ≤ peak e r) {u : ℕ} (hu : u ≤ n) (hlu : L < u) :
    ∃ j, (e j).val < u ∧ u ≤ (e j).val + L := by
  let r : Fin n := ⟨n - u, by omega⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨i, Finset.mem_univ _⟩ (fun l => (e l + r).val)
  have hh := (hl r).trans_eq hj
  rw [Fin.val_add_eq_ite, show r.val = n - u from rfl] at hh
  refine ⟨j, ?_⟩
  have := (e j).isLt
  split at hh <;> omega

private def arc (e : Fin k → Fin n) (i : Fin k) (u : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => (e i).val ≤ (e j).val ∧ (e j).val < u

/-- Bound the length from an occupied starting point to `u` by the number
of entries in that half-open interval times the largest allowed gap. -/
private theorem arc_length (e : Fin k → Fin n) (i : Fin k)
    (hl : ∀ r, n - L ≤ peak e r) (u : ℕ) (hu : u ≤ n) :
    u - (e i).val ≤ (arc e i u).card * L := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h0 : u ≤ (e i).val
    · rw [Nat.sub_eq_zero_of_le h0]
      exact Nat.zero_le _
    by_cases hs : u ≤ (e i).val + L
    · have hpos : 0 < (arc e i u).card := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, lt_of_not_ge h0⟩⟩
      exact (show u - (e i).val ≤ L by omega).trans (Nat.le_mul_of_pos_left L hpos)
    obtain ⟨j, hju, huj⟩ := interval_hit e i hl hu (by omega : L < u)
    have hij : (e i).val ≤ (e j).val := by omega
    have hsub : arc e i (e j).val ⊆ arc e i u := by
      intro l h
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1, h2, h3.trans hju⟩
    have hlt : (arc e i (e j).val).card < (arc e i u).card := by
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset hsub).mpr
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hju⟩,
        fun h => (lt_irrefl _) (Finset.mem_filter.mp h).2.2⟩
    have hprev := ih (e j).val hju (e j).isLt.le
    have hmul := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hmul
    omega

/-- After anchoring one coordinate at zero, every coordinate lies within
`k*L - n` of a multiple of `L`. Ties among coordinates are allowed. -/
private theorem coordinate_code (e : Fin k → Fin n) (i j : Fin k)
    (hi : (e i).val = 0) (hl : ∀ r, n - L ≤ peak e r) {s : ℕ} (hs : k * L < n + s) :
    ∃ c : Fin k × Fin s, c.1.val * L - c.2.val = (e j).val := by
  let b := (arc e i (e j).val).card
  let d := (arc e j n).card
  have hsum : b + d = k := by
    have ht := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun l => (e l).val < (e j).val)
    simpa [b, d, arc, hi, not_lt] using ht
  have hd : 0 < d := Finset.card_pos.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, (e j).isLt⟩⟩
  have hb : (e j).val ≤ b * L := by
    simpa only [hi, Nat.sub_zero] using arc_length e i hl (e j).val (e j).isLt.le
  have hu : n - (e j).val ≤ d * L := arc_length e j hl n le_rfl
  have hbound : b * L + d * L < n + s := by rw [← Nat.add_mul, hsum]; exact hs
  exact ⟨(⟨b, by omega⟩, ⟨b * L - (e j).val, by omega⟩), Nat.sub_sub_self hb⟩

/-- Count tuples with all circular gaps bounded by `L`. Encode the first
coordinate and a pair of bounded integers for each remaining coordinate. -/
theorem card_width_ge (hn : 0 < n) (hk : 0 < k) {s : ℕ} (hs : k * L < n + s) :
    (Finset.univ.filter fun e : Fin k → Fin n => n - L ≤ width hn e).card ≤
      n * (k * s) ^ (k - 1) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let S := Finset.univ.filter fun e : Fin k → Fin n => n - L ≤ width hn e
  let i : Fin k := ⟨0, hk⟩
  let tail (l : Fin (k - 1)) : Fin k := ⟨l.val + 1, by omega⟩
  have hcode (e : S) (l : Fin (k - 1)) : ∃ c : Fin k × Fin s,
      c.1.val * L - c.2.val = (e.val (tail l) - e.val i).val := by
    let f (j : Fin k) := e.val j - e.val i
    have hlow : n - L ≤ width hn e.val := (Finset.mem_filter.mp e.property).2
    have hpeak (r : Fin n) : n - L ≤ peak f r := by
      have hb := hlow.trans ((exists_optimal hn e.val).choose_spec (-e.val i + r))
      simpa only [peak, f, sub_eq_add_neg, add_assoc] using hb
    exact coordinate_code f i (tail l) (by simp [f]) hpeak hs
  choose code hcorrect using hcode
  let enc : S → Fin n × (Fin (k - 1) → Fin k × Fin s) := fun e => (e.val i, code e)
  have hinj : Function.Injective enc := by
    intro e f h
    have hi : e.val i = f.val i := congrArg Prod.fst h
    have hc : code e = code f := congrArg Prod.snd h
    apply Subtype.ext
    funext j
    by_cases hj : j.val = 0
    · rwa [show j = i from Fin.ext hj]
    let l : Fin (k - 1) := ⟨j.val - 1, by omega⟩
    have hl : tail l = j := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj))
    have hval := hcorrect e l
    rw [hc, hcorrect f l, hl, hi] at hval
    exact sub_left_inj.mp (Fin.ext hval.symm)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective enc hinj

/-- Number of tuples whose optimized width is `t` below its worst case. -/
theorem width_layer_card (hn : 0 < n) (hk : 0 < k) (t : ℕ) :
    (Finset.univ.filter fun e : Fin k → Fin n =>
      (n - n ⌈/⌉ k) - width hn e = t).card ≤ n * (k * k) ^ (k - 1) * (t + 1) ^ (k - 1) := by
  have hc : k * (n ⌈/⌉ k) ≤ n + k - 1 := Nat.mul_div_le _ _
  have hs : k * (n ⌈/⌉ k + t) < n + k * (t + 1) := by
    rw [Nat.mul_add, Nat.mul_succ]
    omega
  refine le_trans (Finset.card_le_card ?_) ((card_width_ge hn hk hs).trans_eq ?_)
  · intro e he
    obtain ⟨he', ht⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he', by omega⟩
  · rw [← Nat.mul_assoc k, mul_pow, Nat.mul_assoc n]

private def binSum (q d m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (m + 1), (t + d).choose d * q ^ (m - t)

private theorem binSum_zero (q m : ℕ) :
    binSum q 0 (m + 1) = binSum q 0 m + q ^ (m + 1) := by
  unfold binSum
  rw [Finset.sum_range_succ']
  simp

private theorem binSum_step (q d m : ℕ) :
    binSum q (d + 1) (m + 1) = binSum q d (m + 1) + binSum q (d + 1) m := by
  have hpascal (t : ℕ) : ((t + 1) + (d + 1)).choose (d + 1) =
      ((t + 1) + d).choose d + (t + (d + 1)).choose (d + 1) := by
    rw [show t + 1 + (d + 1) = (t + (d + 1)) + 1 by omega, Nat.choose_succ_succ,
      show t + 1 + d = t + (d + 1) by omega]
  unfold binSum
  rw [Finset.sum_range_succ' _ (m + 1),
    Finset.sum_range_succ' (fun t => (t + d).choose d * q ^ (m + 1 - t)) (m + 1)]
  simp only [hpascal, Nat.succ_sub_succ_eq_sub, Nat.add_mul, Finset.sum_add_distrib,
    Nat.zero_add, Nat.choose_self, Nat.one_mul]
  ac_rfl

/-- Finite negative-binomial sum, proved from Pascal's identity. -/
private theorem binSum_le (hq : 2 ≤ q) (m d : ℕ) : binSum q d m ≤ 2 ^ (d + 1) * q ^ m := by
  have hshift (b t : ℕ) : 2 ^ (b + 1) * q ^ t ≤ 2 ^ b * q ^ (t + 1) := by
    rw [pow_succ, Nat.mul_assoc, pow_succ' q]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
  induction m generalizing d with
  | zero =>
    simp only [binSum, Finset.sum_range_one, Nat.zero_add, Nat.choose_self,
      Nat.sub_zero, pow_zero, Nat.mul_one]
    exact Nat.one_le_pow _ _ (by decide)
  | succ m ih =>
    induction d with
    | zero =>
      rw [binSum_zero]
      have h := (ih 0).trans (hshift 0 m)
      simp only [pow_zero, Nat.one_mul] at h
      rw [pow_one, two_mul]
      exact Nat.add_le_add_right h _
    | succ d hd =>
      rw [binSum_step, pow_succ 2 (d + 1), Nat.mul_comm (2 ^ (d + 1)) 2,
        Nat.mul_assoc, two_mul]
      exact Nat.add_le_add hd ((ih _).trans (hshift _ _))

private theorem weighted_power_le (hq : 2 ≤ q) (m d : ℕ) :
    ∑ t ∈ Finset.range (m + 1), (t + 1) ^ d * q ^ (m - t) ≤
      d.factorial * (2 ^ (d + 1) * q ^ m) := by
  refine le_trans ?_ (Nat.mul_le_mul_left d.factorial (binSum_le hq m d))
  unfold binSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← Nat.mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_right _ (by simpa only [show t + d + 1 - d = t + 1 by omega]
    using Nat.pow_sub_le_descFactorial (t + d) d)

/-- Coefficient for the sum of optimized degrees at arity `k`. -/
def widthConstant (k : ℕ) : ℕ := (k * k) ^ (k - 1) * (k - 1).factorial * 2 ^ k

/-- Only a number linear in `n` of worst-case degree bounds is needed
for the sum over all `n^k` ordered tuples, at each fixed arity. -/
theorem sum_width_bound (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q) :
    ∑ e : Fin k → Fin n, q ^ width hn e ≤
      n * widthConstant k * q ^ (n - n ⌈/⌉ k) := by
  let M := n - n ⌈/⌉ k
  let layer (e : Fin k → Fin n) := M - width hn e
  have hmap : ∀ e ∈ Finset.univ, layer e ∈ Finset.range (M + 1) :=
    fun e _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ t ∈ Finset.range (M + 1), (n * (k * k) ^ (k - 1)) *
        ((t + 1) ^ (k - 1) * q ^ (M - t)) := by
      apply Finset.sum_le_sum
      intro t _
      calc
        _ = ∑ _ ∈ Finset.univ.filter (fun e => layer e = t), q ^ (M - t) := by
          apply Finset.sum_congr rfl
          intro e he
          have ht : M - width hn e = t := (Finset.mem_filter.mp he).2
          rw [← ht, Nat.sub_sub_self (show width hn e ≤ M from width_le hn hk e)]
        _ ≤ _ := by
          rw [Finset.sum_const, smul_eq_mul, ← Nat.mul_assoc (n * _)]
          exact Nat.mul_le_mul_right _ (width_layer_card hn hk t)
    _ ≤ (n * (k * k) ^ (k - 1)) *
        ((k - 1).factorial * (2 ^ (k - 1 + 1) * q ^ M)) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (weighted_power_le hq M (k - 1))
    _ = _ := by
      rw [Nat.sub_add_cancel hk]
      unfold widthConstant M
      ac_rfl

end Width

section Generic

variable {K I J α : Type*} [Field K]

/-- Root count after an injective change of parameter. -/
theorem card_le_natDegree_of_pullback (T : Finset α) (f : α → K)
    (hf : Function.Injective f) (p : K[X]) (hp : p ≠ 0)
    (h : ∀ x ∈ T, p.eval (f x) = 0) : T.card ≤ p.natDegree := by
  classical
  rw [← Finset.card_image_of_injective T hf]
  apply Polynomial.card_le_degree_of_subset_roots
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact (Polynomial.mem_roots hp).mpr (h x hx)

variable [Fintype J]

/-- Rank over the rational function field in one variable. -/
def genericRank (A : Matrix I J K[X]) : ℕ :=
  (A.map (algebraMap K[X] (FractionRing K[X]))).rank

/-- Rank after specialization at a field element. -/
def valueRank (A : Matrix I J K[X]) (x : K) : ℕ :=
  (A.map (evalRingHom x)).rank

/-- If a minor does not vanish, the specialization has at least its order as rank. -/
theorem le_valueRank_of_minor (A : Matrix I J K[X]) (x : K)
    (u : Fin m → I) (v : Fin m → J) (h : (A.submatrix u v).det.eval x ≠ 0) :
    m ≤ valueRank A x := by
  apply le_rank_of_minor _ u v
  rw [Matrix.submatrix_map]
  exact ((evalRingHom x).map_det (A.submatrix u v)) ▸ h

/-- A specified nonzero minor suffices to control failure of a rank threshold. -/
theorem card_le_of_minor (A : Matrix I J K[X]) (hA : ∀ i j, (A i j).natDegree ≤ D)
    (u : Fin m → I) (v : Fin m → J) (h : (A.submatrix u v).det ≠ 0)
    (T : Finset α) (f : α → K) (hf : Function.Injective f)
    (hT : ∀ x ∈ T, valueRank A (f x) < m) : T.card ≤ m * D := by
  refine (card_le_natDegree_of_pullback T f hf _ h ?_).trans (natDegree_minor A hA u v)
  intro x hx
  by_contra hp
  exact (hT x hx).not_ge (le_valueRank_of_minor A (f x) u v hp)

variable [Fintype I]

/-- The specialized rank never exceeds the generic rank. -/
theorem valueRank_le_genericRank (A : Matrix I J K[X]) (x : K) :
    valueRank A x ≤ genericRank A :=
  rank_map_le_of_injective A (evalRingHom x) _ (IsFractionRing.injective _ _)

/-- The generic rank has a witness in the polynomial ring itself. -/
theorem exists_generic_minor (A : Matrix I J K[X]) :
    ∃ (u : Fin (genericRank A) → I) (v : Fin (genericRank A) → J),
      Function.Injective u ∧ Function.Injective v ∧ (A.submatrix u v).det ≠ 0 := by
  let f := algebraMap K[X] (FractionRing K[X])
  obtain ⟨u, v, hu, hv, h⟩ := exists_rank_minor (A.map f) rfl
  refine ⟨u, v, hu, hv, ?_⟩
  rw [Matrix.submatrix_map] at h
  change (f.mapMatrix _).det ≠ 0 at h
  rw [← RingHom.map_det] at h
  intro hz
  exact h ((congrArg f hz).trans (map_zero f))

/-- A single polynomial controls all rank exceptions for a rectangular matrix. -/
theorem exists_certificate (A : Matrix I J K[X]) (hA : ∀ i j, (A i j).natDegree ≤ D) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ genericRank A * D ∧
      ∀ x : K, valueRank A x ≠ genericRank A → p.eval x = 0 := by
  obtain ⟨u, v, _, _, h⟩ := exists_generic_minor A
  refine ⟨_, h, natDegree_minor A hA u v, ?_⟩
  intro x hx
  by_contra hp
  exact hx ((valueRank_le_genericRank A x).antisymm (le_valueRank_of_minor A x u v hp))

end Generic

section Orbit

variable {K I J : Type*} [Field K]

/-- Pullback of one polynomial along a rotated tuple of monomials. -/
def orbitPolynomial (q : ℕ) (e : Fin k → Fin n) (r : Fin n) :
    MvPolynomial (Fin k) K →+* K[X] :=
  MvPolynomial.eval₂Hom C fun j => X ^ (q ^ (e j + r).val)

/-- Entrywise specialization at the original conjugate tuple. -/
def orbitMatrix (q : ℕ) (e : Fin k → Fin n) (A : Matrix I J (MvPolynomial (Fin k) K))
    (x : K) : Matrix I J K :=
  A.map (MvPolynomial.eval fun j => x ^ (q ^ (e j).val))

/-- The polynomial matrix depends on the choice of rotation. -/
def rotatedMatrix (q : ℕ) (e : Fin k → Fin n) (r : Fin n)
    (A : Matrix I J (MvPolynomial (Fin k) K)) : Matrix I J K[X] :=
  A.map (orbitPolynomial q e r)

/-- Degree bound for any rotation with peak at most `D`. -/
theorem natDegree_rotatedMatrix_le (hq : 0 < q) {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ D) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (i : I) (j : J) :
    (rotatedMatrix q e r A i j).natDegree ≤ d * q ^ D := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (hA i j))
  apply natDegree_substitute
  intro l
  rw [natDegree_X_pow]
  exact Nat.pow_le_pow_right hq (hr l)

/-- Only a total-degree assumption on the original entries is needed. -/
theorem natDegree_rotatedMatrix (hq : 0 < q) {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ n - n ⌈/⌉ k) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (i : I) (j : J) :
    (rotatedMatrix q e r A i j).natDegree ≤ d * q ^ (n - n ⌈/⌉ k) :=
  natDegree_rotatedMatrix_le hq hr A hA i j

/-- Degree estimate directly on a specified minor. -/
theorem natDegree_rotated_minor (hq : 0 < q) {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ n - n ⌈/⌉ k) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (u : Fin m → I) (v : Fin m → J) :
    ((rotatedMatrix q e r A).submatrix u v).det.natDegree ≤
      m * d * q ^ (n - n ⌈/⌉ k) := by
  rw [Nat.mul_assoc]
  exact natDegree_minor _ (natDegree_rotatedMatrix hq hr A hA) u v

/-- The power identity used to undo the rotation also works in an ambient field. -/
theorem undo_rotation_of_fixed {x : K} (hx : x ^ (q ^ n) = x) (e r : Fin n) :
    (x ^ (q ^ (n - r.val))) ^ (q ^ (e + r).val) = x ^ (q ^ e.val) := by
  rw [← pow_mul, ← pow_add, Fin.val_add_eq_ite]
  split
  · rw [show n - r.val + (e.val + r.val - n) = e.val by omega]
  · rw [show n - r.val + (e.val + r.val) = n + e.val by omega,
      pow_add, pow_mul, hx]

/-- Evaluating a rotated polynomial recovers the intended conjugate tuple. -/
theorem eval_orbitPolynomial_of_fixed (e : Fin k → Fin n)
    (r : Fin n) (p : MvPolynomial (Fin k) K) {x : K} (hx : x ^ (q ^ n) = x) :
    evalRingHom (x ^ (q ^ (n - r.val))) (orbitPolynomial q e r p) =
      MvPolynomial.eval (fun j => x ^ (q ^ (e j).val)) p := by
  let y := x ^ (q ^ (n - r.val))
  have hc : (evalRingHom y).comp C = RingHom.id K := by
    ext a
    exact Polynomial.eval_C
  change evalRingHom y (MvPolynomial.eval₂Hom _ _ p) = _
  rw [MvPolynomial.map_eval₂Hom, hc]
  simp only [coe_evalRingHom, eval_pow, eval_X, y, undo_rotation_of_fixed hx]
  rfl

/-- The same change of parameter works simultaneously in every entry. -/
theorem eval_rotatedMatrix_of_fixed (e : Fin k → Fin n)
    (r : Fin n) (A : Matrix I J (MvPolynomial (Fin k) K)) {x : K} (hx : x ^ (q ^ n) = x) :
    (rotatedMatrix q e r A).map (evalRingHom (x ^ (q ^ (n - r.val)))) =
      orbitMatrix q e A x := by
  ext i j
  exact eval_orbitPolynomial_of_fixed e r (A i j) hx

variable [Fintype K]

/-- Over a field of cardinality `q^n`, the exponent `q^(n-r)` undoes
the rotation, including the case `r = 0`. -/
theorem undo_rotation (hK : Fintype.card K = q ^ n) (x : K) (e r : Fin n) :
    (x ^ (q ^ (n - r.val))) ^ (q ^ (e + r).val) = x ^ (q ^ e.val) :=
  undo_rotation_of_fixed (by rw [← hK, FiniteField.pow_card]) e r

/-- The reverse power is injective even at zero. -/
theorem reversePower_injective (hK : Fintype.card K = q ^ n) (r : Fin n) :
    Function.Injective (fun x : K => x ^ (q ^ (n - r.val))) := by
  suffices Function.LeftInverse (fun y : K => y ^ (q ^ r.val))
      (fun x : K => x ^ (q ^ (n - r.val))) from this.injective
  intro x
  change (x ^ (q ^ (n - r.val))) ^ (q ^ r.val) = x
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel r.isLt.le, ← hK, FiniteField.pow_card]

/-- Evaluating a rotated polynomial recovers the intended conjugate tuple. -/
theorem eval_orbitPolynomial (hK : Fintype.card K = q ^ n) (e : Fin k → Fin n)
    (r : Fin n) (p : MvPolynomial (Fin k) K) (x : K) :
    evalRingHom (x ^ (q ^ (n - r.val))) (orbitPolynomial q e r p) =
      MvPolynomial.eval (fun j => x ^ (q ^ (e j).val)) p :=
  eval_orbitPolynomial_of_fixed e r p (by rw [← hK, FiniteField.pow_card])

/-- The same change of parameter works simultaneously in every entry. -/
theorem eval_rotatedMatrix (hK : Fintype.card K = q ^ n) (e : Fin k → Fin n)
    (r : Fin n) (A : Matrix I J (MvPolynomial (Fin k) K)) (x : K) :
    (rotatedMatrix q e r A).map (evalRingHom (x ^ (q ^ (n - r.val)))) =
      orbitMatrix q e A x :=
  eval_rotatedMatrix_of_fixed e r A (by rw [← hK, FiniteField.pow_card])

variable [Fintype J]

/-- The bound for a threshold witnessed by any polynomial minor. -/
theorem orbit_minor_bound (hK : Fintype.card K = q ^ n) (hq : 0 < q)
    {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ n - n ⌈/⌉ k) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (u : Fin m → I) (v : Fin m → J)
    (h : ((rotatedMatrix q e r A).submatrix u v).det ≠ 0) :
    (Finset.univ.filter fun x : K => (orbitMatrix q e A x).rank < m).card ≤
      m * d * q ^ (n - n ⌈/⌉ k) := by
  rw [Nat.mul_assoc]
  apply card_le_of_minor _ (natDegree_rotatedMatrix hq hr A hA) u v h _
    _ (reversePower_injective hK r)
  intro x hx
  rw [valueRank, eval_rotatedMatrix hK]
  exact (Finset.mem_filter.mp hx).2

variable [Fintype I]

/-- Specialization has rank at most the generic rank of the rotated matrix. -/
theorem orbit_rank_le (hK : Fintype.card K = q ^ n) (e : Fin k → Fin n) (r : Fin n)
    (A : Matrix I J (MvPolynomial (Fin k) K)) (x : K) :
    (orbitMatrix q e A x).rank ≤ genericRank (rotatedMatrix q e r A) := by
  rw [← eval_rotatedMatrix hK e r A x]
  exact valueRank_le_genericRank _ _

/-- The exceptional set counts points where rank differs from the reference rank. -/
def exceptions (q : ℕ) (e : Fin k → Fin n) (r : Fin n)
    (A : Matrix I J (MvPolynomial (Fin k) K)) : Finset K :=
  Finset.univ.filter fun x => (orbitMatrix q e A x).rank ≠ genericRank (rotatedMatrix q e r A)

/-- Rank drops at no more than `rank * d * q^(n - ⌈n/k⌉)` points. -/
theorem orbit_exception_bound (hK : Fintype.card K = q ^ n) (hq : 0 < q)
    {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ n - n ⌈/⌉ k) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    (exceptions q e r A).card ≤ genericRank (rotatedMatrix q e r A) * d * q ^ (n - n ⌈/⌉ k) := by
  obtain ⟨u, v, _, _, h⟩ := exists_generic_minor (rotatedMatrix q e r A)
  refine le_trans (Finset.card_le_card ?_) (orbit_minor_bound hK hq hr A hA u v h)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    lt_of_le_of_ne (orbit_rank_le hK e r A x) (Finset.mem_filter.mp hx).2⟩

/-- One choice of rotation works for every polynomial matrix on this tuple. -/
theorem exists_orbit_bound (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q)
    (hn : 0 < n) (hk : 0 < k) (e : Fin k → Fin n) :
    ∃ r : Fin n, (∀ j, (e j + r).val ≤ n - n ⌈/⌉ k) ∧
      ∀ A : Matrix I J (MvPolynomial (Fin k) K), (∀ i j, (A i j).totalDegree ≤ k) →
        (exceptions q e r A).card ≤
          genericRank (rotatedMatrix q e r A) * k * q ^ (n - n ⌈/⌉ k) := by
  obtain ⟨r, hr⟩ := exists_rotation hn hk e
  exact ⟨r, hr, fun A hA => orbit_exception_bound hK (by omega) hr A hA⟩

end Orbit

section Multiplicities

variable {K I J : Type*} [Field K]

/-- A zero column at the parameter contributes one factor to every product
in the determinant formula. Distinct columns contribute separately. -/
private theorem pow_dvd_det_of_columns [Fintype I] [DecidableEq I]
    (A : Matrix I I K[X]) (x : K) (u : Fin m → I) (hu : Function.Injective u)
    (h : ∀ i j, (A i (u j)).eval x = 0) :
    (X - C x) ^ m ∣ A.det := by
  let S := Finset.univ.image u
  have hc : S.card = m := by
    rw [show S = Finset.univ.image u from rfl, Finset.card_image_of_injective _ hu,
      Finset.card_univ, Fintype.card_fin]
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  have hp : (X - C x) ^ m ∣ ∏ i, A (σ i) i := by
    calc
      _ = ∏ _ ∈ S, (X - C x) := by rw [Finset.prod_const, hc]
      _ ∣ ∏ i ∈ S, A (σ i) i := by
        apply Finset.prod_dvd_prod_of_dvd
        intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact Polynomial.dvd_iff_isRoot.mpr (h _ j)
      _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rwa [hσ, one_smul]
  · rwa [hσ, Units.neg_smul, one_smul, dvd_neg]

/-- A pointwise loss of `t` ranks forces a zero of order at least `t`.
Change bases by *constant* matrices over the field to expose zero columns. -/
theorem pow_rankDefect_dvd_det [Fintype I] [DecidableEq I]
    (A : Matrix I I K[X]) (x : K) :
    (X - C x) ^ (Fintype.card I - valueRank A x) ∣ A.det := by
  let M := A.map (evalRingHom x)
  obtain ⟨V, U, e, hV, hU, hnormal⟩ := M.exists_rank_normal_form
  let B := C.mapMatrix V * A * C.mapMatrix U
  let u : Fin (Fintype.card I - M.rank) → I := fun j => e.symm (Sum.inr j)
  have hu : Function.Injective u := e.symm.injective.comp Sum.inr_injective
  have hc (T : Matrix I I K) : (C.mapMatrix T).map (evalRingHom x) = T := by
    ext i j
    exact eval_C
  have hb : B.map (evalRingHom x) = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    rw [← hnormal]
    dsimp only [B, M]
    rw [Matrix.map_mul, Matrix.map_mul, hc, hc]
  have hcol : ∀ i j, (B i (u j)).eval x = 0 := by
    intro i j
    change (B.map (evalRingHom x)) i (u j) = 0
    rw [hb, Matrix.submatrix_apply, show e (u j) = Sum.inr j from e.apply_symm_apply _]
    cases e i <;> rfl
  have hpow := pow_dvd_det_of_columns B x u hu hcol
  have huV := (Matrix.isUnit_iff_isUnit_det _).mp (hV.map C.mapMatrix)
  have huU := (Matrix.isUnit_iff_isUnit_det _).mp (hU.map C.mapMatrix)
  dsimp only [B] at hpow
  rw [Matrix.det_mul, Matrix.det_mul, huU.dvd_mul_right, huV.dvd_mul_left] at hpow
  exact hpow

/-- A single generic minor bounds all rank losses with their multiplicities. -/
theorem defect_le_rootMultiplicity [Fintype J]
    (A : Matrix I J K[X]) (u : Fin m → I) (v : Fin m → J)
    (h : (A.submatrix u v).det ≠ 0) (x : K) :
    m - valueRank A x ≤ rootMultiplicity x (A.submatrix u v).det := by
  have hs : valueRank (A.submatrix u v) x ≤ valueRank A x := by
    unfold valueRank
    rw [← Matrix.submatrix_map]
    exact Matrix.rank_submatrix_le _ u v
  refine (Nat.sub_le_sub_left hs _).trans ?_
  rw [Polynomial.le_rootMultiplicity_iff h]
  simpa only [Fintype.card_fin] using pow_rankDefect_dvd_det (A.submatrix u v) x

variable {α : Type*} [Fintype α]

/-- Counting roots on any finite set of distinct points of an ambient field. -/
theorem sum_rootMultiplicity_le_natDegree (p : K[X]) (f : α → K)
    (hf : Function.Injective f) :
    ∑ x, rootMultiplicity (f x) p ≤ p.natDegree := by
  classical
  let U := Finset.univ.image f ∪ p.roots.toFinset
  have heq : ∑ y ∈ U, rootMultiplicity y p = p.roots.card := by
    simp only [← Polynomial.count_roots]
    exact Multiset.sum_count_eq_card fun _ hy =>
      Finset.mem_union.mpr (.inr (Multiset.mem_toFinset.mpr hy))
  calc
    _ = ∑ y ∈ Finset.univ.image f, rootMultiplicity y p :=
      (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ y ∈ U, rootMultiplicity y p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = p.roots.card := heq
    _ ≤ _ := Polynomial.card_roots' p

variable [Fintype J]

/-- A rank threshold can fail repeatedly at one point. The total number of
missing dimensions, summed over any distinct parameters, satisfies the same bound. -/
theorem sum_defect_le_of_minor (A : Matrix I J K[X]) (hA : ∀ i j, (A i j).natDegree ≤ D)
    (u : Fin m → I) (v : Fin m → J) (h : (A.submatrix u v).det ≠ 0)
    (f : α → K) (hf : Function.Injective f) :
    ∑ x, (m - valueRank A (f x)) ≤ m * D := by
  exact (Finset.sum_le_sum (fun x _ => defect_le_rootMultiplicity A u v h (f x))).trans
    ((sum_rootMultiplicity_le_natDegree _ f hf).trans (natDegree_minor A hA u v))

variable [Fintype I]

/-- The coefficient field may be an arbitrary overfield. Only the selected
parameters must be distinct and fixed by the power `q^n`. -/
theorem sum_orbit_defect_over (hq : 0 < q)
    {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ D) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d)
    (z : α → K) (hz : Function.Injective z) (hfix : ∀ a, z a ^ (q ^ n) = z a) :
    ∑ a, (genericRank (rotatedMatrix q e r A) - (orbitMatrix q e A (z a)).rank) ≤
      genericRank (rotatedMatrix q e r A) * d * q ^ D := by
  let f (a : α) := z a ^ (q ^ (n - r.val))
  have hinv (a : α) : f a ^ (q ^ r.val) = z a := by
    unfold f
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel r.isLt.le, hfix]
  have hf : Function.Injective f := by
    intro a b h
    apply hz
    rw [← hinv a, ← hinv b, h]
  obtain ⟨u, v, _, _, h⟩ := exists_generic_minor (rotatedMatrix q e r A)
  rw [Nat.mul_assoc]
  refine le_trans ?_ (sum_defect_le_of_minor _ (natDegree_rotatedMatrix_le hq hr A hA)
    u v h f hf)
  apply Finset.sum_le_sum
  intro a _
  dsimp only [valueRank, f]
  rw [eval_rotatedMatrix_of_fixed e r A (hfix a)]

variable [Fintype K]

/-- Multiplicity-strengthened bound using the maximum rotated exponent. -/
theorem sum_orbit_defect_le (hK : Fintype.card K = q ^ n) (hq : 0 < q)
    {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ D) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    ∑ x : K, (genericRank (rotatedMatrix q e r A) - (orbitMatrix q e A x).rank) ≤
      genericRank (rotatedMatrix q e r A) * d * q ^ D := by
  obtain ⟨u, v, _, _, h⟩ := exists_generic_minor (rotatedMatrix q e r A)
  have hsum := sum_defect_le_of_minor _ (natDegree_rotatedMatrix_le hq hr A hA)
    u v h _ (reversePower_injective hK r)
  simpa only [valueRank, eval_rotatedMatrix hK, Nat.mul_assoc] using hsum

/-- Multiplicity-strengthened bound on the orbit. -/
theorem sum_orbit_defect (hK : Fintype.card K = q ^ n) (hq : 0 < q)
    {e : Fin k → Fin n} {r : Fin n}
    (hr : ∀ j, (e j + r).val ≤ n - n ⌈/⌉ k) (A : Matrix I J (MvPolynomial (Fin k) K))
    (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    ∑ x : K, (genericRank (rotatedMatrix q e r A) - (orbitMatrix q e A x).rank) ≤
      genericRank (rotatedMatrix q e r A) * d * q ^ (n - n ⌈/⌉ k) :=
  sum_orbit_defect_le hK hq hr A hA

end Multiplicities

section Families

variable {K ι : Type*} [Field K]

/-- A finite matrix-valued polynomial test. Each test may have its own
numbers of variables, rows, columns and its own degree bound. -/
structure RankTest (K : Type*) [Field K] where
  arity : ℕ
  pos : 0 < arity
  rows : ℕ
  cols : ℕ
  degree : ℕ
  matrix : Matrix (Fin rows) (Fin cols) (MvPolynomial (Fin arity) K)
  bounded : ∀ i j, (matrix i j).totalDegree ≤ degree

namespace RankTest

variable (T : RankTest K)

/-- Number of dimensions that can possibly be detected. -/
def capacity : ℕ := min T.rows T.cols

/-- An explicit bound for all ordered exponent tuples of this test. -/
def cost (q n : ℕ) : ℕ :=
  n ^ T.arity * (T.capacity * T.degree * q ^ (n - n ⌈/⌉ T.arity))

/-- Choose an optimal rotation independently of the field element. -/
def rotation (hn : 0 < n) (e : Fin T.arity → Fin n) : Fin n :=
  optimal hn e

theorem rotation_spec (hn : 0 < n) (e : Fin T.arity → Fin n) :
    ∀ j, (e j + T.rotation hn e).val ≤ n - n ⌈/⌉ T.arity :=
  fun j => (le_peak e (optimal hn e) j).trans (width_le hn T.pos e)

/-- Generic rank after the selected rotation. -/
def reference (q : ℕ) (hn : 0 < n) (e : Fin T.arity → Fin n) : ℕ :=
  genericRank (rotatedMatrix q e (T.rotation hn e) T.matrix)

/-- Actual test output at a field element. -/
def output (q : ℕ) (e : Fin T.arity → Fin n) (x : K) : ℕ :=
  (orbitMatrix q e T.matrix x).rank

/-- Missing rank across all ordered exponent tuples. -/
def defect (q : ℕ) (hn : 0 < n) (x : K) : ℕ :=
  ∑ e : Fin T.arity → Fin n, (T.reference q hn e - T.output q e x)

theorem reference_le (q : ℕ) (hn : 0 < n) (e : Fin T.arity → Fin n) :
    T.reference q hn e ≤ T.capacity := by
  unfold reference genericRank capacity
  exact le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)

/-- A common upper bound when test arities, matrix sizes and degrees are bounded. -/
theorem cost_le (hn : 0 < n) (hq : 0 < q) {a b c : ℕ} (ha : T.arity ≤ a)
    (hb : T.capacity ≤ b) (hc : T.degree ≤ c) :
    T.cost q n ≤ n ^ a * (b * c * q ^ (n - n ⌈/⌉ a)) := by
  have hceil : n ⌈/⌉ a ≤ n ⌈/⌉ T.arity := by
    apply (ceilDiv_le_iff_le_mul (T.pos.trans_le ha)).mpr
    exact ((ceilDiv_le_iff_le_mul T.pos).mp le_rfl).trans (Nat.mul_le_mul_right _ ha)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hn ha)
    (Nat.mul_le_mul (Nat.mul_le_mul hb hc) (Nat.pow_le_pow_right hq (Nat.sub_le_sub_left hceil _)))

variable [Fintype K]

theorem output_le_reference (hK : Fintype.card K = q ^ n) (hn : 0 < n)
    (e : Fin T.arity → Fin n) (x : K) :
    T.output q e x ≤ T.reference q hn e :=
  orbit_rank_le hK e _ T.matrix x

theorem defect_eq_zero_iff (hK : Fintype.card K = q ^ n) (hn : 0 < n) (x : K) :
    T.defect q hn x = 0 ↔ ∀ e, T.output q e x = T.reference q hn e := by
  simp only [defect, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    Nat.sub_eq_zero_iff_le]
  exact forall_congr' fun e => ⟨fun h => (T.output_le_reference hK hn e x).antisymm h,
    fun h => h.ge⟩

/-- Summing over all `n^arity` ordered tuples, including repetitions. -/
theorem sum_defect_le (hK : Fintype.card K = q ^ n) (hq : 0 < q) (hn : 0 < n) :
    ∑ x : K, T.defect q hn x ≤ T.cost q n := by
  unfold defect cost
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin T.arity → Fin n, (T.capacity * T.degree * q ^ (n - n ⌈/⌉ T.arity)) := by
      apply Finset.sum_le_sum
      intro e _
      refine (sum_orbit_defect hK hq (T.rotation_spec hn e) T.matrix T.bounded).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (T.reference_le q hn e))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]

end RankTest

variable [Fintype ι] (T : ι → RankTest K)

/-- Total rank loss across every test and every ordered tuple. -/
def totalDefect (q : ℕ) (hn : 0 < n) (x : K) : ℕ := ∑ i, (T i).defect q hn x

/-- Sum of the explicit costs of a finite family of tests. -/
def familyCost (q n : ℕ) : ℕ := ∑ i, (T i).cost q n

theorem familyCost_le (hn : 0 < n) (hq : 0 < q) {a b c : ℕ} (ha : ∀ i, (T i).arity ≤ a)
    (hb : ∀ i, (T i).capacity ≤ b) (hc : ∀ i, (T i).degree ≤ c) :
    familyCost T q n ≤ Fintype.card ι * (n ^ a * (b * c * q ^ (n - n ⌈/⌉ a))) := by
  unfold familyCost
  simpa only [Finset.card_univ, smul_eq_mul] using
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ =>
      (T i).cost_le hn hq (ha i) (hb i) (hc i))

variable [Fintype K]

/-- The vanishing condition is simultaneous over all tests and tuples. -/
theorem totalDefect_eq_zero_iff (hK : Fintype.card K = q ^ n) (hn : 0 < n) (x : K) :
    totalDefect T q hn x = 0 ↔ ∀ i e, (T i).output q e x = (T i).reference q hn e := by
  simp only [totalDefect, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    RankTest.defect_eq_zero_iff _ hK]

/-- Aggregate bound with multiplicities. -/
theorem sum_totalDefect_le (hK : Fintype.card K = q ^ n) (hq : 0 < q) (hn : 0 < n) :
    ∑ x : K, totalDefect T q hn x ≤ familyCost T q n := by
  unfold totalDefect familyCost
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => (T i).sum_defect_le hK hq hn

/-- At a specified threshold, count the parameters with at least this much rank loss. -/
theorem defect_tail_bound (hK : Fintype.card K = q ^ n) (hq : 0 < q) (hn : 0 < n)
    (t : ℕ) :
    (Finset.univ.filter fun x : K => t ≤ totalDefect T q hn x).card * t ≤ familyCost T q n := by
  let S := Finset.univ.filter fun x : K => t ≤ totalDefect T q hn x
  calc
    _ = ∑ _ ∈ S, t := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, totalDefect T q hn x :=
      Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, totalDefect T q hn x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ _ := sum_totalDefect_le T hK hq hn

/-- One exceptional set for the entire family. -/
def familyExceptions (q : ℕ) (hn : 0 < n) : Finset K :=
  Finset.univ.filter fun x : K => 1 ≤ totalDefect T q hn x

theorem family_exception_bound (hK : Fintype.card K = q ^ n) (hq : 0 < q) (hn : 0 < n) :
    (familyExceptions T q hn).card ≤ familyCost T q n := by
  simpa only [familyExceptions, Nat.mul_one] using defect_tail_bound T hK hq hn 1

/-- A common reference rank for every point off the exceptional set. -/
theorem outside_familyExceptions (hK : Fintype.card K = q ^ n) (hn : 0 < n) {x : K}
    (hx : x ∉ familyExceptions T q hn) :
    ∀ i e, (T i).output q e x = (T i).reference q hn e := by
  apply (totalDefect_eq_zero_iff T hK hn x).mp
  by_contra h
  exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Nat.pos_of_ne_zero h⟩)

end Families

section FullPeriods

variable {K ι : Type*} [Field K] [Fintype K]

/-- Cost of excluding points of period smaller than `n`. -/
def shortCost (q n : ℕ) : ℕ := ∑ a ∈ Finset.Icc 1 (n / 2), q ^ a

theorem shortCost_le (hq : 0 < q) (n : ℕ) : shortCost q n ≤ n / 2 * q ^ (n / 2) := by
  have h := Finset.sum_le_card_nsmul (Finset.Icc 1 (n / 2)) (fun a => q ^ a) (q ^ (n / 2))
    (fun _ ha => Nat.pow_le_pow_right hq (Finset.mem_Icc.mp ha).2)
  simpa only [shortCost, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] using h

/-- A finite superset of all points of short period. -/
def shortPoints (K : Type*) [Field K] [Fintype K] (q n : ℕ) : Finset K := by
  classical
  exact (Finset.Icc 1 (n / 2)).biUnion fun a =>
    Finset.univ.filter fun x : K => x ^ (q ^ a) = x

theorem card_shortPoints_le (K : Type*) [Field K] [Fintype K] (hq : 2 ≤ q) (n : ℕ) :
    (shortPoints K q n).card ≤ shortCost q n := by
  classical
  unfold shortPoints shortCost
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro a ha
  have hpos : a ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ha).1
  refine le_trans ?_ (FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hpos hq).le
  apply card_le_natDegree_of_pullback _ id Function.injective_id _
    (FiniteField.X_pow_card_pow_sub_X_ne_zero K hpos hq)
  intro x hx
  simp only [id_eq, eval_sub, eval_pow, eval_X, sub_eq_zero]
  exact (Finset.mem_filter.mp hx).2

/-- If a proper power fixes `x`, either it or its complementary power
has exponent index at most `n/2`. -/
theorem mem_shortPoints_of_fixed (hK : Fintype.card K = q ^ n) {x : K}
    {a : ℕ} (ha : 0 < a) (han : a < n) (h : x ^ (q ^ a) = x) :
    x ∈ shortPoints K q n := by
  classical
  unfold shortPoints
  apply Finset.mem_biUnion.mpr
  by_cases hsmall : a ≤ n / 2
  · exact ⟨a, Finset.mem_Icc.mpr ⟨ha, hsmall⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩
  have hfix : x ^ (q ^ (n - a)) = x := by
    calc
      _ = (x ^ (q ^ a)) ^ (q ^ (n - a)) := by rw [h]
      _ = x := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le han.le, ← hK, FiniteField.pow_card]
  exact ⟨n - a, Finset.mem_Icc.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfix⟩⟩

/-- Equality between two conjugates reduces to a single shift. -/
theorem conjugate_difference (hK : Fintype.card K = q ^ n) {x y : K} (i j : Fin n)
    (h : x ^ (q ^ i.val) = y ^ (q ^ j.val)) : x ^ (q ^ (i - j).val) = y := by
  letI : NeZero n := ⟨(Nat.zero_le _ |>.trans_lt i.isLt).ne'⟩
  rw [← undo_rotation hK x (i - j) j, sub_add_cancel, ← pow_mul, Nat.mul_comm, pow_mul, h,
    ← pow_mul, ← pow_add, Nat.add_sub_of_le j.isLt.le, ← hK, FiniteField.pow_card]

/-- Full orbit of length `n`, expressed without any choice of a base field. -/
def FullOrbit (q n : ℕ) (x : K) : Prop :=
  Function.Injective fun i : Fin n => x ^ (q ^ i.val)

/-- Every pair of conjugates, one from each orbit, is distinct. -/
def Separate (q n : ℕ) (x y : K) : Prop :=
  ∀ i j : Fin n, x ^ (q ^ i.val) ≠ y ^ (q ^ j.val)

theorem fullOrbit_of_notMem (hK : Fintype.card K = q ^ n) (hn : 0 < n) {x : K}
    (hx : x ∉ shortPoints K q n) : FullOrbit q n x := by
  letI : NeZero n := ⟨hn.ne'⟩
  intro i j hij
  by_contra hne
  have hpos : 0 < (i - j).val := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hne (sub_eq_zero.mp (Fin.ext hz))
  exact hx (mem_shortPoints_of_fixed hK hpos (i - j).isLt (conjugate_difference hK i j hij))

/-- Two full, disjoint orbits with representatives avoiding any given set
of parameters of sufficiently small cardinality. -/
theorem exists_two_outside (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 0 < n)
    (E : Finset K) (hbudget : E.card + shortCost q n + n < q ^ n) :
    ∃ x y : K, x ≠ y ∧ FullOrbit q n x ∧ FullOrbit q n y ∧ Separate q n x y ∧
      x ∉ E ∧ y ∉ E := by
  classical
  let S := E ∪ shortPoints K q n
  have hS : S.card ≤ E.card + shortCost q n :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_shortPoints_le K hq n) _)
  have hroom : S.card + n < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hK]
    exact lt_of_le_of_lt (Nat.add_le_add_right hS _) hbudget
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (Nat.le_add_right _ _) hroom)
  let O := Finset.univ.image fun i : Fin n => x ^ (q ^ i.val)
  have hO : O.card ≤ n :=
    Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin _))
  have hSO : (S ∪ O).card < (Finset.univ : Finset K).card :=
    lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hO _)) hroom
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hSO
  have hyS : y ∉ S := fun h => hy (Finset.mem_union.mpr (.inl h))
  have hsep : Separate q n x y := by
    intro i j hij
    exact hy (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨i - j, Finset.mem_univ _, conjugate_difference hK i j hij⟩)))
  have hxy : x ≠ y := by
    simpa using hsep ⟨0, hn⟩ ⟨0, hn⟩
  refine ⟨x, y, hxy, fullOrbit_of_notMem hK hn (fun h => hx (Finset.mem_union.mpr (.inr h))),
    fullOrbit_of_notMem hK hn (fun h => hyS (Finset.mem_union.mpr (.inr h))), hsep, ?_⟩
  exact ⟨fun h => hx (Finset.mem_union.mpr (.inl h)),
    fun h => hyS (Finset.mem_union.mpr (.inl h))⟩

variable [Fintype ι] (T : ι → RankTest K)

/-- If the budget leaves more than one orbit, two full, disjoint orbits
have identical outputs for every test and every ordered exponent tuple.
The two parameters simultaneously realize the generic reference ranks. -/
theorem exists_two_full_orbits (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 0 < n)
    (hbudget : familyCost T q n + shortCost q n + n < q ^ n) :
    ∃ x y : K, x ≠ y ∧ FullOrbit q n x ∧ FullOrbit q n y ∧ Separate q n x y ∧
      ∀ i e, (T i).output q e x = (T i).output q e y ∧
        (T i).output q e x = (T i).reference q hn e := by
  have hb := family_exception_bound T hK (by omega) hn
  obtain ⟨x, y, hne, hfx, hfy, hsep, hx, hy⟩ :=
    exists_two_outside hK hq hn (familyExceptions T q hn) (by omega)
  refine ⟨x, y, hne, hfx, hfy, hsep, ?_⟩
  intro i e
  have hx' := outside_familyExceptions T hK hn hx i e
  have hy' := outside_familyExceptions T hK hn hy i e
  exact ⟨hx'.trans hy'.symm, hx'⟩

end FullPeriods

section Growth

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Total matrix capacity weighted by the entry degree. -/
def familyWeight (T : ι → RankTest K) : ℕ :=
  ∑ i, (T i).capacity * (T i).degree

/-- The bound uses the sum of the individual capacities times degrees. -/
theorem familyCost_le_weight (T : ι → RankTest K) (hn : 0 < n) (hq : 0 < q)
    {a : ℕ} (ha : ∀ i, (T i).arity ≤ a) :
    familyCost T q n ≤ familyWeight T * n ^ a * q ^ (n - n ⌈/⌉ a) := by
  unfold familyCost familyWeight
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  refine ((T i).cost_le hn hq (ha i) le_rfl le_rfl).trans_eq ?_
  ac_rfl

private theorem linear_le_half_pow (hn : 10 ≤ n) : 3 * n ≤ 2 ^ (n - n / 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 12
    · have hs : n = 10 ∨ n = 11 := by omega
      rcases hs with rfl | rfl <;> decide
    · have hprev := ih (n - 2) (by omega) (by omega)
      rw [show n - n / 2 = (n - 2 - (n - 2) / 2) + 1 by omega, pow_succ]
      omega

/-- Excluding all short periods and one additional orbit consumes at most
half the field for every `n ≥ 10`. -/
theorem shortCost_add_length_le_half (hq : 2 ≤ q) (hn : 10 ≤ n) :
    2 * (shortCost q n + n) ≤ q ^ n := by
  have hp : 0 < q := by omega
  have hle : n / 2 ≤ n := by omega
  calc
    _ ≤ 2 * (n / 2 * q ^ (n / 2) + n * q ^ (n / 2)) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add (shortCost_le hp n)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)))
    _ = (2 * (n / 2 + n)) * q ^ (n / 2) := by rw [← Nat.add_mul, Nat.mul_assoc]
    _ ≤ q ^ (n - n / 2) * q ^ (n / 2) := Nat.mul_le_mul_right _
      ((show 2 * (n / 2 + n) ≤ 3 * n by omega).trans
        ((linear_le_half_pow hn).trans (Nat.pow_le_pow_left hq _)))
    _ = _ := Nat.pow_sub_mul_pow q hle

private theorem budget_of_bound (hq : 2 ≤ q) (hn : 10 ≤ n)
    {a W L : ℕ} (ha : 0 < a) (hL : L ≤ W * q ^ (n - n ⌈/⌉ a))
    (hsmall : 2 * W < q ^ (n ⌈/⌉ a)) :
    L + shortCost q n + n < q ^ n := by
  have hp : 0 < q := by omega
  have hc : n ⌈/⌉ a ≤ n := (ceilDiv_le_iff_le_mul ha).mpr (Nat.le_mul_of_pos_left n ha)
  have hmain : 2 * L < q ^ n := by
    calc
      _ ≤ 2 * (W * q ^ (n - n ⌈/⌉ a)) := Nat.mul_le_mul_left _ hL
      _ = 2 * W * q ^ (n - n ⌈/⌉ a) := by rw [Nat.mul_assoc]
      _ < q ^ (n ⌈/⌉ a) * q ^ (n - n ⌈/⌉ a) :=
        Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos hp)
      _ = _ := by rw [Nat.mul_comm, Nat.pow_sub_mul_pow q hc]
  have := shortCost_add_length_le_half hq hn
  omega

/-- Explicit sufficient inequality in terms of arity and total weight. -/
theorem budget_of_low_weight (T : ι → RankTest K) (hq : 2 ≤ q) (hn : 10 ≤ n)
    {a : ℕ} (ha : 0 < a) (harity : ∀ i, (T i).arity ≤ a)
    (hsmall : 2 * familyWeight T * n ^ a < q ^ (n ⌈/⌉ a)) :
    familyCost T q n + shortCost q n + n < q ^ n := by
  exact budget_of_bound hq hn ha (familyCost_le_weight T (by omega) (by omega) harity)
    (by rw [← Nat.mul_assoc]; exact hsmall)

/-- A test family separates every pair of full, disjoint orbits if the
outputs differ on at least one ordered tuple for each such pair. -/
def Separates (T : ι → RankTest K) (q n : ℕ) : Prop :=
  ∀ x y : K, FullOrbit q n x → FullOrbit q n y → Separate q n x y →
    ∃ (i : ι) (e : Fin (T i).arity → Fin n), (T i).output q e x ≠ (T i).output q e y

theorem separating_weight_lower_bound [Fintype K] (T : ι → RankTest K)
    (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 10 ≤ n)
    {a : ℕ} (ha : 0 < a) (harity : ∀ i, (T i).arity ≤ a) (hsep : Separates T q n) :
    q ^ (n ⌈/⌉ a) ≤ 2 * familyWeight T * n ^ a := by
  by_contra! h
  obtain ⟨x, y, _, hx, hy, hxy, heq⟩ := exists_two_full_orbits T hK hq (by omega)
    (budget_of_low_weight T hq hn ha harity h)
  obtain ⟨i, e, hne⟩ := hsep x y hx hy hxy
  exact hne (heq i e).1

/-- An elementary exponential-versus-polynomial comparison with an explicit
cutoff. It follows from the single binomial coefficient `choose t (d+1)`. -/
private theorem polynomial_lt_two_pow {t c : ℕ}
    (ht : 2 * d + c * (2 ^ (d + 1) * (d + 1).factorial) < t) :
    c * t ^ d < 2 ^ t := by
  let B := 2 ^ (d + 1) * (d + 1).factorial
  have hbound : t ^ (d + 1) ≤ B * 2 ^ t := by
    calc
      _ ≤ (2 * (t + 1 - (d + 1))) ^ (d + 1) :=
        Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (d + 1) * (t + 1 - (d + 1)) ^ (d + 1) := by rw [mul_pow]
      _ ≤ 2 ^ (d + 1) * t.descFactorial (d + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ = B * t.choose (d + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  have hct : c * B < t := lt_of_le_of_lt (Nat.le_add_left _ _) ht
  have hpos : 0 < t := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := B)
  calc
    _ = c * B * t ^ d := by ac_rfl
    _ < t * t ^ d := Nat.mul_lt_mul_of_pos_right hct (Nat.pow_pos hpos)
    _ = t ^ (d + 1) := by rw [pow_succ']
    _ ≤ _ := hbound

/-- An explicit sufficient extension degree, intentionally coarse. -/
def cutoff (a b c : ℕ) : ℕ :=
  let d := a + b
  a * (2 * d + (2 * c * a ^ d) * (2 ^ (d + 1) * (d + 1).factorial))

/-- The bound is uniform even if the tests and the coefficient field
vary with the extension degree, provided weight grows polynomially. -/
theorem polynomial_weight_budget (T : ι → RankTest K) (hq : 2 ≤ q) (hn : 10 ≤ n)
    {a b c : ℕ} (ha : 0 < a) (harity : ∀ i, (T i).arity ≤ a)
    (hw : familyWeight T ≤ c * n ^ b) (hlarge : cutoff a b c < n) :
    familyCost T q n + shortCost q n + n < q ^ n := by
  apply budget_of_low_weight T hq hn ha harity
  have hc : n ≤ a * (n ⌈/⌉ a) := (ceilDiv_le_iff_le_mul ha).mp le_rfl
  have hh := Nat.lt_of_mul_lt_mul_left (hlarge.trans_le hc)
  calc
    _ ≤ 2 * (c * n ^ b) * n ^ a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
    _ = 2 * c * n ^ (a + b) := by
      rw [pow_add]
      ac_rfl
    _ ≤ 2 * c * (a * (n ⌈/⌉ a)) ^ (a + b) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ = 2 * c * a ^ (a + b) * (n ⌈/⌉ a) ^ (a + b) := by
      rw [mul_pow]
      ac_rfl
    _ < 2 ^ (n ⌈/⌉ a) := polynomial_lt_two_pow hh
    _ ≤ _ := Nat.pow_le_pow_left hq _

theorem polynomial_weight_collision [Fintype K] (T : ι → RankTest K)
    (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 10 ≤ n)
    {a b c : ℕ} (ha : 0 < a) (harity : ∀ i, (T i).arity ≤ a)
    (hw : familyWeight T ≤ c * n ^ b) (hlarge : cutoff a b c < n) :
    ∃ x y : K, x ≠ y ∧ FullOrbit q n x ∧ FullOrbit q n y ∧ Separate q n x y ∧
      ∀ i (e : Fin (T i).arity → Fin n), (T i).output q e x = (T i).output q e y := by
  obtain ⟨x, y, hne, hx, hy, hxy, heq⟩ := exists_two_full_orbits T hK hq (by omega)
    (polynomial_weight_budget T hq hn ha harity hw hlarge)
  exact ⟨x, y, hne, hx, hy, hxy, fun i e => (heq i e).1⟩

end Growth

section Invariant

variable {K ι : Type*} [Field K]

/-- Simultaneously adding the same exponent preserves the field rank. -/
def ShiftInvariant (T : RankTest K) (q n : ℕ) : Prop :=
  ∀ (e : Fin T.arity → Fin n) (r : Fin n) (x : K),
    T.output q (fun j => e j + r) x = T.output q e x

private theorem output_endomorphism (T : RankTest K) (σ : K →+* K)
    (hT : ∀ i j, MvPolynomial.map σ (T.matrix i j) = T.matrix i j)
    (q : ℕ) (e : Fin T.arity → Fin n) (x : K) :
    T.output q e (σ x) = T.output q e x := by
  let A := orbitMatrix q e T.matrix x
  have hcomm : A.map σ = orbitMatrix q e T.matrix (σ x) := by
    ext i j
    change σ (MvPolynomial.eval (fun l => x ^ (q ^ (e l).val)) (T.matrix i j)) =
      MvPolynomial.eval (fun l => (σ x) ^ (q ^ (e l).val)) (T.matrix i j)
    rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, hT]
    simp only [Function.comp_def, map_pow]
  unfold RankTest.output
  rw [← hcomm]
  exact (rank_map_le_of_injective A σ (RingHom.id K) Function.injective_id).antisymm
    (rank_map_le_of_injective A (RingHom.id K) σ σ.injective)

variable [Fintype K]

/-- Invariance holds when raising to the `q`-th power is an endomorphism
fixing the entry coefficients. -/
theorem shiftInvariant_of_fixed (hK : Fintype.card K = q ^ n) (T : RankTest K)
    (σ : K →+* K) (hσ : ∀ x, σ x = x ^ q)
    (hT : ∀ i j, MvPolynomial.map σ (T.matrix i j) = T.matrix i j) :
    ShiftInvariant T q n := by
  intro e r x
  have hpow (t : ℕ) : T.output q e (x ^ (q ^ t)) = T.output q e x := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_mul, ← hσ, output_endomorphism T σ hT q e, ih]
  have htuple : (fun j => x ^ (q ^ (e j + r).val)) =
      (fun j => (x ^ (q ^ r.val)) ^ (q ^ (e j).val)) := by
    funext j
    rw [← undo_rotation hK (x ^ (q ^ r.val)) (e j) r, ← pow_mul x, ← pow_add,
      Nat.add_sub_of_le r.isLt.le, ← hK, FiniteField.pow_card]
  change (T.matrix.map (MvPolynomial.eval (fun j => x ^ (q ^ (e j + r).val)))).rank = _
  rw [htuple]
  exact hpow r.val

/-- In particular this applies to arbitrary polynomial entries over the base field. -/
theorem shiftInvariant_of_base (F : Type*) [Field F] [Fintype F] [Algebra F K]
    (hK : Fintype.card K = Fintype.card F ^ n) (T : RankTest K)
    (hT : ∀ i j, ∃ p : MvPolynomial (Fin T.arity) F,
      MvPolynomial.map (algebraMap F K) p = T.matrix i j) :
    ShiftInvariant T (Fintype.card F) n := by
  let σ := FiniteField.frobeniusAlgHom F K
  apply shiftInvariant_of_fixed hK T σ.toRingHom (fun _ => rfl)
  intro i j
  obtain ⟨p, hp⟩ := hT i j
  have hc : σ.toRingHom.comp (algebraMap F K) = algebraMap F K := by
    ext a
    exact σ.commutes a
  rw [← hp, MvPolynomial.map_map, hc]

/-- A strict rank loss from a finite-field value occurs in at least `n`
ordered tuples. The generic ranks need not agree between rotations. -/
theorem length_le_defect_of_lt (hK : Fintype.card K = q ^ n) (hn : 0 < n)
    (T : RankTest K) (hinv : ShiftInvariant T q n) {x y : K}
    {e : Fin T.arity → Fin n} (hlt : T.output q e x < T.output q e y) :
    n ≤ T.defect q hn x := by
  letI : NeZero n := ⟨hn.ne'⟩
  let shift (r : Fin n) (j : Fin T.arity) := e j + r
  have hinj : Function.Injective shift := by
    intro r s hrs
    exact add_left_cancel (a := e ⟨0, T.pos⟩) (congrFun hrs ⟨0, T.pos⟩)
  let loss := fun f : Fin T.arity → Fin n => T.reference q hn f - T.output q f x
  have hpos (r : Fin n) : 1 ≤ loss (shift r) := by
    have h1 : T.output q (shift r) x < T.output q (shift r) y := by
      dsimp only [shift]
      rw [hinv, hinv]
      exact hlt
    have h2 := T.output_le_reference hK hn (shift r) y
    unfold loss
    omega
  calc
    _ = ∑ _ : Fin n, (1 : ℕ) := by simp
    _ ≤ ∑ r : Fin n, loss (shift r) := Finset.sum_le_sum fun r _ => hpos r
    _ = ∑ f ∈ Finset.univ.image shift, loss f := (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ f, loss f := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

variable [Fintype ι] (T : ι → RankTest K)

/-- Below the `n` threshold all tests simultaneously attain their largest
rank among field-valued arguments. -/
theorem maximal_of_totalDefect_lt (hK : Fintype.card K = q ^ n) (hn : 0 < n)
    (hinv : ∀ i, ShiftInvariant (T i) q n) {x : K} (hx : totalDefect T q hn x < n)
    (y : K) (i : ι) (e : Fin (T i).arity → Fin n) :
    (T i).output q e y ≤ (T i).output q e x := by
  by_contra! hlt
  have h := length_le_defect_of_lt hK hn (T i) (hinv i) hlt
  have hs : (T i).defect q hn x ≤ totalDefect T q hn x :=
    Finset.single_le_sum (f := fun l => (T l).defect q hn x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hx.not_ge (h.trans hs)

/-- For shift-invariant tests the aggregate exceptional cost is divided by
`n`. This conclusion concerns equality of the actual finite-field outputs. -/
theorem invariant_collision (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 0 < n)
    (hinv : ∀ i, ShiftInvariant (T i) q n)
    (hbudget : familyCost T q n / n + shortCost q n + n < q ^ n) :
    ∃ x y : K, x ≠ y ∧ FullOrbit q n x ∧ FullOrbit q n y ∧ Separate q n x y ∧
      ∀ i (e : Fin (T i).arity → Fin n), (T i).output q e x = (T i).output q e y := by
  let E := Finset.univ.filter fun x : K => n ≤ totalDefect T q hn x
  have hc : E.card ≤ familyCost T q n / n :=
    (Nat.le_div_iff_mul_le hn).mpr (defect_tail_bound T hK (by omega) hn n)
  obtain ⟨x, y, hne, hfx, hfy, hsep, hx, hy⟩ :=
    exists_two_outside hK hq hn E (by omega)
  have hgood {z : K} (hz : z ∉ E) : totalDefect T q hn z < n :=
    lt_of_not_ge fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
  refine ⟨x, y, hne, hfx, hfy, hsep, ?_⟩
  intro i e
  exact (maximal_of_totalDefect_lt T hK hn hinv (hgood hy) x i e).antisymm
    (maximal_of_totalDefect_lt T hK hn hinv (hgood hx) y i e)

/-- With shift invariance, the arity loss improves from `n^a` to `n^(a-1)`. -/
theorem invariant_weight_lower_bound (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 10 ≤ n)
    {a : ℕ} (ha : 0 < a) (harity : ∀ i, (T i).arity ≤ a)
    (hinv : ∀ i, ShiftInvariant (T i) q n) (hsep : Separates T q n) :
    q ^ (n ⌈/⌉ a) ≤ 2 * familyWeight T * n ^ (a - 1) := by
  have hn' : 0 < n := by omega
  have hp : 0 < q := by omega
  have hcost : familyCost T q n / n ≤ familyWeight T * n ^ (a - 1) * q ^ (n - n ⌈/⌉ a) := by
    apply Nat.le_of_mul_le_mul_right _ hn'
    refine (Nat.div_mul_le_self _ _).trans ?_
    refine (familyCost_le_weight T hn' hp harity).trans_eq ?_
    have he : n ^ a = n ^ (a - 1) * n := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [he]
    ac_rfl
  by_contra! hsmall
  rw [Nat.mul_assoc] at hsmall
  obtain ⟨x, y, _, hx, hy, hxy, heq⟩ :=
    invariant_collision T hK hq hn' hinv (budget_of_bound hq hn ha hcost hsmall)
  obtain ⟨i, e, hne⟩ := hsep x y hx hy hxy
  exact hne (heq i e)

/-- An unconditional specialization of the shift-invariant lower bound for
polynomial matrices obtained by extending coefficients from a finite base field. -/
theorem base_field_weight_lower_bound (F : Type*) [Field F] [Fintype F] [Algebra F K]
    (hK : Fintype.card K = Fintype.card F ^ n) (hn : 10 ≤ n)
    {a : ℕ} (ha : 0 < a) (harity : ∀ i, (T i).arity ≤ a)
    (hbase : ∀ i j l, ∃ p : MvPolynomial (Fin (T i).arity) F,
      MvPolynomial.map (algebraMap F K) p = (T i).matrix j l)
    (hsep : Separates T (Fintype.card F) n) :
    Fintype.card F ^ (n ⌈/⌉ a) ≤ 2 * familyWeight T * n ^ (a - 1) :=
  invariant_weight_lower_bound T hK Fintype.one_lt_card hn ha harity
    (fun i => shiftInvariant_of_base F hK (T i) (hbase i)) hsep

end Invariant

section Refined

variable {K ι : Type*} [Field K]

/-- Monotonicity for positive arities. -/
theorem widthConstant_mono {a : ℕ} (hk : 0 < k) (hka : k ≤ a) :
    widthConstant k ≤ widthConstant a := by
  have hpred := Nat.sub_le_sub_right hka 1
  have hpow : (k * k) ^ (k - 1) ≤ (a * a) ^ (a - 1) :=
    (Nat.pow_le_pow_right (Nat.mul_pos hk hk) hpred).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul hka hka) _)
  exact Nat.mul_le_mul (Nat.mul_le_mul hpow (Nat.factorial_le hpred))
    (Nat.pow_le_pow_right (by decide) hka)

variable [Fintype ι] (T : ι → RankTest K)

/-- Sum of capacity times degree, with the counting coefficient of each arity. -/
def widthWeight : ℕ :=
  ∑ i, (T i).capacity * (T i).degree * widthConstant (T i).arity

theorem widthWeight_le {a : ℕ} (harity : ∀ i, (T i).arity ≤ a) :
    widthWeight T ≤ familyWeight T * widthConstant a := by
  unfold familyWeight widthWeight
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (widthConstant_mono (T i).pos (harity i))

variable [Fintype K]

/-- Use the individual optimized degrees instead of charging each tuple the
largest possible degree. -/
theorem RankTest.sum_defect_le_width (A : RankTest K) (hK : Fintype.card K = q ^ n)
    (hq : 2 ≤ q) (hn : 0 < n) :
    ∑ x : K, A.defect q hn x ≤ A.capacity * A.degree *
      (n * widthConstant A.arity * q ^ (n - n ⌈/⌉ A.arity)) := by
  unfold RankTest.defect
  rw [Finset.sum_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (sum_width_bound hn A.pos hq))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hr : ∀ j, (e j + A.rotation hn e).val ≤ width hn e := le_peak e (optimal hn e)
  refine (sum_orbit_defect_le hK (by omega) hr A.matrix A.bounded).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (A.reference_le q hn e))

/-- Aggregate bound with only a single factor `n` outside the exponential
for any fixed arity ceiling. -/
theorem sum_totalDefect_le_width (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 0 < n)
    {a : ℕ} (harity : ∀ i, (T i).arity ≤ a) :
    ∑ x : K, totalDefect T q hn x ≤ widthWeight T * n * q ^ (n - n ⌈/⌉ a) := by
  unfold totalDefect widthWeight
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hceil : n ⌈/⌉ a ≤ n ⌈/⌉ (T i).arity := by
    apply (ceilDiv_le_iff_le_mul ((T i).pos.trans_le (harity i))).mpr
    exact ((ceilDiv_le_iff_le_mul (T i).pos).mp le_rfl).trans (Nat.mul_le_mul_right _ (harity i))
  refine ((T i).sum_defect_le_width hK hq hn).trans ?_
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm _ n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hceil _))

theorem width_tail_bound (hK : Fintype.card K = q ^ n) (hq : 2 ≤ q) (hn : 0 < n)
    {a : ℕ} (harity : ∀ i, (T i).arity ≤ a) (s : ℕ) :
    (Finset.univ.filter fun x : K => s ≤ totalDefect T q hn x).card * s ≤
      widthWeight T * n * q ^ (n - n ⌈/⌉ a) := by
  let E := Finset.univ.filter fun x : K => s ≤ totalDefect T q hn x
  calc
    _ = ∑ _ ∈ E, s := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ E, totalDefect T q hn x :=
      Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, totalDefect T q hn x := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ _ := sum_totalDefect_le_width T hK hq hn harity

omit [Fintype ι] in
private theorem lower_bound_of_avoidance (hK : Fintype.card K = q ^ n)
    (hq : 2 ≤ q) (hn : 10 ≤ n) {a W : ℕ} (ha : 0 < a) (hsep : Separates T q n)
    (E : Finset K) (hc : E.card ≤ W * q ^ (n - n ⌈/⌉ a))
    (hmax : ∀ x ∉ E, ∀ y i (e : Fin (T i).arity → Fin n),
      (T i).output q e y ≤ (T i).output q e x) :
    q ^ (n ⌈/⌉ a) ≤ 2 * W := by
  by_contra! h
  obtain ⟨x, y, _, hx, hy, hxy, hxe, hye⟩ :=
    exists_two_outside hK hq (by omega) E (budget_of_bound hq hn ha hc h)
  obtain ⟨i, e, hne⟩ := hsep x y hx hy hxy
  exact hne ((hmax y hye x i e).antisymm (hmax x hxe y i e))

/-- With arbitrary extension-field coefficients the residual loss is one
factor of the orbit length. -/
theorem width_weight_lower_bound (hK : Fintype.card K = q ^ n)
    (hq : 2 ≤ q) (hn : 10 ≤ n) {a : ℕ} (ha : 0 < a)
    (harity : ∀ i, (T i).arity ≤ a) (hsep : Separates T q n) :
    q ^ (n ⌈/⌉ a) ≤ 2 * (widthWeight T * n) := by
  have hn' : 0 < n := by omega
  have hc := width_tail_bound T hK hq hn' harity 1
  rw [Nat.mul_one] at hc
  apply lower_bound_of_avoidance T hK hq hn ha hsep (familyExceptions T q hn') hc
  intro x hx y i e
  rw [outside_familyExceptions T hK hn' hx i e]
  exact (T i).output_le_reference hK hn' e y

/-- For shift-invariant tests the loss from the number of ordered tuples
disappears at every fixed arity. -/
theorem invariant_width_weight_lower_bound (hK : Fintype.card K = q ^ n)
    (hq : 2 ≤ q) (hn : 10 ≤ n) {a : ℕ} (ha : 0 < a)
    (harity : ∀ i, (T i).arity ≤ a) (hinv : ∀ i, ShiftInvariant (T i) q n)
    (hsep : Separates T q n) :
    q ^ (n ⌈/⌉ a) ≤ 2 * widthWeight T := by
  have hn' : 0 < n := by omega
  let E := Finset.univ.filter fun x : K => n ≤ totalDefect T q hn' x
  have hc : E.card ≤ widthWeight T * q ^ (n - n ⌈/⌉ a) := by
    apply Nat.le_of_mul_le_mul_right _ hn'
    rw [Nat.mul_right_comm (widthWeight T)]
    exact width_tail_bound T hK hq hn' harity n
  apply lower_bound_of_avoidance T hK hq hn ha hsep E hc
  intro x hx
  exact maximal_of_totalDefect_lt T hK hn' hinv
    (lt_of_not_ge fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))

/-- Fixed-arity lower bound over the base field with no power of `n`
in the prefactor. The arity coefficient is explicit. -/
theorem base_field_exponential_bound (F : Type*) [Field F] [Fintype F] [Algebra F K]
    (hK : Fintype.card K = Fintype.card F ^ n) (hn : 10 ≤ n)
    {a : ℕ} (ha : 0 < a) (harity : ∀ i, (T i).arity ≤ a)
    (hbase : ∀ i j l, ∃ p : MvPolynomial (Fin (T i).arity) F,
      MvPolynomial.map (algebraMap F K) p = (T i).matrix j l)
    (hsep : Separates T (Fintype.card F) n) :
    Fintype.card F ^ (n ⌈/⌉ a) ≤ 2 * (familyWeight T * widthConstant a) := by
  exact (invariant_width_weight_lower_bound T hK Fintype.one_lt_card hn ha harity
    (fun i => shiftInvariant_of_base F hK (T i) (hbase i)) hsep).trans
    (Nat.mul_le_mul_left _ (widthWeight_le T harity))

end Refined

section Split

variable {K α : Type*} [Field K]

/-- Use the smaller of the trivial count and the uniform width bound. -/
def widthFactor (n k : ℕ) : ℕ := min (n ^ (k - 1)) (widthConstant k)

theorem sum_width_min (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q) :
    ∑ e : Fin k → Fin n, q ^ width hn e ≤
      n * widthFactor n k * q ^ (n - n ⌈/⌉ k) := by
  unfold widthFactor
  cases min_choice (n ^ (k - 1)) (widthConstant k) with
  | inr h => rw [h]; exact sum_width_bound hn hk hq
  | inl h =>
    rw [h, ← pow_succ' n, Nat.sub_add_cancel hk]
    have hb := Finset.sum_le_card_nsmul Finset.univ (fun e : Fin k → Fin n => q ^ width hn e)
      (q ^ (n - n ⌈/⌉ k)) (fun e _ => Nat.pow_le_pow_right (by omega) (width_le hn hk e))
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] using hb

/-- Representatives of disjoint full orbits in an arbitrary ambient field.
This does not presuppose a choice of irreducible polynomials. -/
structure OrbitInputs (K α : Type*) [Field K] (q n : ℕ) where
  rep : α → K
  fixed : ∀ a, rep a ^ (q ^ n) = rep a
  disjoint : Function.Injective fun z : α × Fin n => rep z.1 ^ (q ^ z.2.val)

/-- A block decomposition of a rank query. Each ordered tuple is assigned
a block. A block uses one tuple up to permutation. Its matrix size is charged
in proportion to the number of tuples assigned to it. These are explicit
interface hypotheses for the passage from a tensor query. -/
structure SplitProbe (K : Type*) [Field K] (n k : ℕ) where
  blocks : ℕ
  rows : Fin blocks → ℕ
  cols : Fin blocks → ℕ
  A : ∀ i, Matrix (Fin (rows i)) (Fin (cols i)) (MvPolynomial (Fin k) K)
  bounded : ∀ i l j, (A i l j).totalDegree ≤ k
  exps : Fin blocks → Fin k → Fin n
  owner : (Fin k → Fin n) → Fin blocks
  own : ∀ i, owner (exps i) = i
  perm : ∀ e, ∃ σ : Equiv.Perm (Fin k), exps (owner e) = e ∘ σ
  stable : ∀ e (r : Fin n), owner (fun j => exps (owner e) j + r) = owner (fun j => e j + r)
  cost : ℕ
  budget : ∀ i, (rows i + cols i) * n ^ k ≤
    cost * (Finset.univ.filter fun e => owner e = i).card

namespace SplitProbe

variable (P : SplitProbe K n k)

def rankAt (q : ℕ) (i : Fin P.blocks) (x : K) : ℕ :=
  (orbitMatrix q (P.exps i) (P.A i) x).rank

def refRank (q : ℕ) (hn : 0 < n) (i : Fin P.blocks) : ℕ :=
  genericRank (rotatedMatrix q (P.exps i) (optimal hn (P.exps i)) (P.A i))

/-- One integer answer, the sum of the specialized block ranks. -/
def answer (q : ℕ) (x : K) : ℕ := ∑ i, P.rankAt q i x

/-- The reference answer is allowed to be unattained. -/
def baseline (q : ℕ) (hn : 0 < n) : ℕ := ∑ i, P.refRank q hn i

def loss (q : ℕ) (hn : 0 < n) (x : K) : ℕ :=
  ∑ i, (P.refRank q hn i - P.rankAt q i x)

theorem rankAt_le (hn : 0 < n) (i : Fin P.blocks) {x : K} (hx : x ^ (q ^ n) = x) :
    P.rankAt q i x ≤ P.refRank q hn i := by
  unfold rankAt refRank
  rw [← eval_rotatedMatrix_of_fixed (P.exps i) (optimal hn (P.exps i)) (P.A i) hx]
  exact valueRank_le_genericRank _ _

theorem answer_add_loss (hn : 0 < n) {x : K} (hx : x ^ (q ^ n) = x) :
    P.answer q x + P.loss q hn x = P.baseline q hn := by
  unfold answer loss baseline
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (P.rankAt_le hn i hx)

private theorem width_owner (hn : 0 < n) (e : Fin k → Fin n) :
    width hn (P.exps (P.owner e)) ≤ width hn e := by
  obtain ⟨σ, hσ⟩ := P.perm e
  refine ((exists_optimal hn _).choose_spec (optimal hn e)).trans ?_
  rw [hσ]
  exact Finset.sup_le fun j _ => le_peak e (optimal hn e) (σ j)

private theorem charge (q : ℕ) (hn : 0 < n) (i : Fin P.blocks) :
    2 * n ^ k * P.refRank q hn i ≤
      P.cost * (Finset.univ.filter fun e => P.owner e = i).card := by
  have hrow : P.refRank q hn i ≤ P.rows i := Matrix.rank_le_height _
  have hcol : P.refRank q hn i ≤ P.cols i := Matrix.rank_le_width _
  refine le_trans ?_ (P.budget i)
  rw [Nat.mul_right_comm 2]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem sum_charge (hn : 0 < n) (hq : 0 < q) :
    ∑ i, 2 * n ^ k * (P.refRank q hn i * k * q ^ width hn (P.exps i)) ≤
      P.cost * k * ∑ e : Fin k → Fin n, q ^ width hn e := by
  have ht : ∀ e ∈ (Finset.univ : Finset (Fin k → Fin n)), P.owner e ∈ Finset.univ :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to ht, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let S := Finset.univ.filter fun e => P.owner e = i
  calc
    _ = (2 * n ^ k * P.refRank q hn i) * k * q ^ width hn (P.exps i) := by ac_rfl
    _ ≤ (P.cost * S.card) * k * q ^ width hn (P.exps i) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (P.charge q hn i))
    _ = P.cost * k * ∑ _ ∈ S, q ^ width hn (P.exps i) := by
      rw [Finset.sum_const, smul_eq_mul]
      ac_rfl
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro e he
      have hi : P.owner e = i := (Finset.mem_filter.mp he).2
      rw [← hi]
      exact Nat.pow_le_pow_right hq (P.width_owner hn e)

/-- Total loss of a decomposed query at distinct fixed points. This bound
is valid even when the coefficient field is infinite. -/
theorem total_loss_le [Fintype α] (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q)
    (z : α → K) (hz : Function.Injective z) (hfix : ∀ a, z a ^ (q ^ n) = z a) :
    2 * n ^ k * ∑ a, P.loss q hn (z a) ≤
      P.cost * k * (n * widthFactor n k * q ^ (n - n ⌈/⌉ k)) := by
  have hp : 0 < q := by omega
  refine le_trans ?_ (Nat.mul_le_mul_left _ (sum_width_min hn hk hq))
  refine le_trans ?_ (P.sum_charge hn hp)
  unfold loss
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  exact sum_orbit_defect_over hp (le_peak (P.exps i) (optimal hn (P.exps i)))
    (P.A i) (P.bounded i) z hz hfix

/-- Translation on the block labels. -/
def shift (r : Fin n) (i : Fin P.blocks) : Fin P.blocks :=
  P.owner fun j => P.exps i j + r

theorem shift_add [NeZero n] (r s : Fin n) (i : Fin P.blocks) :
    P.shift s (P.shift r i) = P.shift (r + s) i := by
  unfold shift
  rw [P.stable]
  simp only [add_assoc]

def shiftPerm [NeZero n] (r : Fin n) : Equiv.Perm (Fin P.blocks) where
  toFun := P.shift r
  invFun := P.shift (-r)
  left_inv := by
    intro i
    rw [P.shift_add, add_neg_cancel]
    simp [shift, P.own]
  right_inv := by
    intro i
    rw [P.shift_add, neg_add_cancel]
    simp [shift, P.own]

/-- Required rank compatibility for translating a block. A simultaneous
permutation of its row and column coordinates is harmless. -/
def Covariant (q : ℕ) : Prop :=
  ∀ i r (x : K), x ^ (q ^ n) = x →
    P.rankAt q (P.shift r i) x = P.rankAt q i (x ^ (q ^ r.val))

theorem answer_fixed (hn : 0 < n) (hP : P.Covariant q)
    {x : K} (hx : x ^ (q ^ n) = x) (r : Fin n) :
    P.answer q (x ^ (q ^ r.val)) = P.answer q x := by
  letI : NeZero n := ⟨hn.ne'⟩
  calc
    _ = ∑ i, P.rankAt q (P.shiftPerm r i) x :=
      Finset.sum_congr rfl fun i _ => (hP i r x hx).symm
    _ = _ := Equiv.sum_comp (P.shiftPerm r) (fun i => P.rankAt q i x)


theorem loss_fixed (hn : 0 < n) (hP : P.Covariant q)
    {x : K} (hx : x ^ (q ^ n) = x) (r : Fin n) :
    P.loss q hn (x ^ (q ^ r.val)) = P.loss q hn x := by
  have hx' : (x ^ (q ^ r.val)) ^ (q ^ n) = x ^ (q ^ r.val) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx]
  have h1 := P.answer_add_loss hn hx'
  rw [P.answer_fixed hn hP hx r] at h1
  exact Nat.add_left_cancel (h1.trans (P.answer_add_loss hn hx).symm)

variable [Fintype α] (I : OrbitInputs K α q n)

/-- Sum the losses over a system of disjoint full-orbit representatives.
The two sides have been cross-multiplied so that no rounding enters. -/
theorem sum_loss_reps (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q) (hP : P.Covariant q) :
    2 * n ^ k * q ^ (n ⌈/⌉ k) * ∑ a, P.loss q hn (I.rep a) ≤
      P.cost * (k * widthFactor n k * q ^ n) := by
  let z (s : α × Fin n) := I.rep s.1 ^ (q ^ s.2.val)
  have hz : ∀ s, z s ^ (q ^ n) = z s := by
    intro s
    unfold z
    rw [← pow_mul, Nat.mul_comm, pow_mul, I.fixed]
  have hsum : ∑ s, P.loss q hn (z s) = n * ∑ a, P.loss q hn (I.rep a) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ _ : Fin n, P.loss q hn (I.rep a) :=
        Finset.sum_congr rfl fun r _ => P.loss_fixed hn hP (I.fixed a) r
      _ = _ := by simp
  have hmain := P.total_loss_le hn hk hq z I.disjoint hz
  rw [hsum] at hmain
  have hc : n ⌈/⌉ k ≤ n := (ceilDiv_le_iff_le_mul hk).mpr (Nat.le_mul_of_pos_left n hk)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = (2 * n ^ k * (n * ∑ a, P.loss q hn (I.rep a))) * q ^ (n ⌈/⌉ k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hmain
    _ = _ := by
      have he : q ^ n = q ^ (n - n ⌈/⌉ k) * q ^ (n ⌈/⌉ k) :=
        (Nat.pow_sub_mul_pow q hc).symm
      conv_rhs => rw [he]
      ac_rfl

/-- A finite-field block rank from which every translated block has the
same output. This holds for matrices over the finite base field. -/
def FixedRanks (q : ℕ) : Prop :=
  ∀ i (r : Fin n) (x : K), P.rankAt q i (x ^ (q ^ r.val)) = P.rankAt q i x

private def asTest (hk : 0 < k) (i : Fin P.blocks) : RankTest K where
  arity := k
  pos := hk
  rows := P.rows i
  cols := P.cols i
  degree := k
  matrix := P.A i
  bounded := P.bounded i

theorem fixedRanks_of_base (F : Type*) [Field F] [Fintype F] [Algebra F K]
    (hk : 0 < k) (hbase : ∀ i j l, ∃ p : MvPolynomial (Fin k) F,
      MvPolynomial.map (algebraMap F K) p = P.A i j l) : P.FixedRanks (Fintype.card F) := by
  intro i r x
  let σ := FiniteField.frobeniusAlgHom F K
  let T := P.asTest hk i
  have hT : ∀ j l, MvPolynomial.map σ.toRingHom (T.matrix j l) = T.matrix j l := by
    intro j l
    obtain ⟨p, hp⟩ := hbase i j l
    have hc : σ.toRingHom.comp (algebraMap F K) = algebraMap F K := by
      ext a
      exact σ.commutes a
    change MvPolynomial.map σ.toRingHom (P.A i j l) = P.A i j l
    rw [← hp, MvPolynomial.map_map, hc]
  have h (b : ℕ) : P.rankAt (Fintype.card F) i (x ^ (Fintype.card F ^ b)) =
      P.rankAt (Fintype.card F) i x := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, pow_mul]
      exact (output_endomorphism T σ.toRingHom hT (Fintype.card F) (P.exps i)
        (x ^ (Fintype.card F ^ b))).trans ih
  exact h r.val

/-- A block can be hit by at most `k` shifts of a given block. Record where
the first exponent is sent inside the target block. -/
private theorem count_shifts (hk : 0 < k) (i : Fin P.blocks)
    (D : Finset (Fin P.blocks)) (hD : ∀ r, P.shift r i ∈ D) : n ≤ k * D.card := by
  let j0 : Fin k := ⟨0, hk⟩
  have hpos (r : Fin n) : ∃ j, P.exps (P.shift r i) j = P.exps i j0 + r := by
    obtain ⟨σ, hσ⟩ := P.perm (fun j => P.exps i j + r)
    refine ⟨σ.symm j0, ?_⟩
    rw [shift, hσ, Function.comp_apply, Equiv.apply_symm_apply]
  choose j hj using hpos
  let enc (r : Fin n) : Fin k × D := (j r, ⟨P.shift r i, hD r⟩)
  have hinj : Function.Injective enc := by
    intro r s hs
    have h1 : j r = j s := congrArg Prod.fst hs
    have h2 : P.shift r i = P.shift s i := congrArg (fun u => u.2.val) hs
    apply add_left_cancel (a := P.exps i j0)
    rw [← hj, ← hj, h1, h2]
  simpa only [Fintype.card_fin, Fintype.card_coe, Fintype.card_prod] using
    Fintype.card_le_of_injective enc hinj

/-- This uses a strictly better *realized* answer. The reference polynomial
ranks of translated blocks need not be equal. -/
theorem loss_of_better_answer (hn : 0 < n) (hk : 0 < k) (hP : P.Covariant q)
    (hF : P.FixedRanks q) {x y : K} (hx : x ^ (q ^ n) = x) (hy : y ^ (q ^ n) = y)
    (hlt : P.answer q x < P.answer q y) : n ≤ k * P.loss q hn x := by
  have hex : ∃ i, P.rankAt q i x < P.rankAt q i y := by
    by_contra! h
    exact hlt.not_ge (Finset.sum_le_sum fun i _ => h i)
  obtain ⟨i, hi⟩ := hex
  let d (j : Fin P.blocks) := P.refRank q hn j - P.rankAt q j x
  let D := Finset.univ.filter fun j => 1 ≤ d j
  have hD (r : Fin n) : P.shift r i ∈ D := by
    have hr : P.rankAt q (P.shift r i) x < P.rankAt q (P.shift r i) y := by
      rw [hP i r x hx, hP i r y hy, hF, hF]
      exact hi
    have hle := P.rankAt_le hn (P.shift r i) hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold d; omega⟩
  have hcount : D.card ≤ P.loss q hn x := by
    calc
      _ = ∑ _ ∈ D, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ D, d j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j, d j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact (P.count_shifts hk i D hD).trans (Nat.mul_le_mul_left k hcount)

/-- The maximum realized answer over the representative system. -/
def best : ℕ := Finset.univ.sup fun a => P.answer q (I.rep a)

theorem rank_bad_mass (hn : 0 < n) (hk : 0 < k) (hP : P.Covariant q) (hF : P.FixedRanks q) :
    n * (Finset.univ.filter fun a => P.answer q (I.rep a) ≠ P.best I).card ≤
      k * ∑ a, P.loss q hn (I.rep a) := by
  let E := Finset.univ.filter fun a => P.answer q (I.rep a) ≠ P.best I
  have hbad (a : α) (ha : a ∈ E) : n ≤ k * P.loss q hn (I.rep a) := by
    have hb := (Finset.mem_filter.mp ha).2
    obtain ⟨b, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨a, Finset.mem_univ _⟩
      (fun j => P.answer q (I.rep j))
    have hle : P.answer q (I.rep a) ≤ P.best I :=
      Finset.le_sup (f := fun j => P.answer q (I.rep j)) (Finset.mem_univ a)
    have hbest : P.best I = P.answer q (I.rep b) := he
    apply P.loss_of_better_answer hn hk hP hF (I.fixed a) (I.fixed b)
    exact (lt_of_le_of_ne hle hb).trans_eq hbest
  calc
    _ = ∑ _ ∈ E, n := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ a ∈ E, k * P.loss q hn (I.rep a) := Finset.sum_le_sum hbad
    _ ≤ ∑ a, k * P.loss q hn (I.rep a) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Arbitrary coefficients in the ambient field. The exceptional count is
over the representatives, with repeated grade dimensions included in cost. -/
theorem exception_arbitrary (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q) (hP : P.Covariant q) :
    2 * n ^ k * q ^ (n ⌈/⌉ k) *
      (Finset.univ.filter fun a => P.answer q (I.rep a) ≠ P.baseline q hn).card ≤
      P.cost * (k * widthFactor n k * q ^ n) := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (P.sum_loss_reps I hn hk hq hP)
  let E := Finset.univ.filter fun a => P.answer q (I.rep a) ≠ P.baseline q hn
  calc
    _ = ∑ _ ∈ E, (1 : ℕ) := by simp [E]
    _ ≤ ∑ a ∈ E, P.loss q hn (I.rep a) := by
      apply Finset.sum_le_sum
      intro a ha
      have hne := (Finset.mem_filter.mp ha).2
      have := P.answer_add_loss hn (I.fixed a)
      omega
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Ground coefficients. The comparison value is a realized maximum.
The extra factor `k` accounts for possible block stabilizers. -/
theorem exception_ground (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q)
    (hP : P.Covariant q) (hF : P.FixedRanks q) :
    2 * n ^ k * q ^ (n ⌈/⌉ k) * n *
      (Finset.univ.filter fun a => P.answer q (I.rep a) ≠ P.best I).card ≤
      P.cost * (k * (k * widthFactor n k * q ^ n)) := by
  rw [Nat.mul_assoc (2 * n ^ k * q ^ (n ⌈/⌉ k))]
  refine le_trans (Nat.mul_le_mul_left _ (P.rank_bad_mass I hn hk hP hF)) ?_
  rw [Nat.mul_left_comm (2 * n ^ k * q ^ (n ⌈/⌉ k)) k, Nat.mul_left_comm P.cost k]
  exact Nat.mul_le_mul_left _ (P.sum_loss_reps I hn hk hq hP)

end SplitProbe

end Split

section Representatives

variable {K : Type*} [Field K] [Fintype K]

/-- Construct a finite system of full orbit representatives. This also
gives a cardinality estimate without using irreducible counting formulas. -/
theorem exists_orbit_inputs (hK : Fintype.card K = q ^ n) (hn : 0 < n) (hq : 2 ≤ q) :
    ∃ N : ℕ, Nonempty (OrbitInputs K (Fin N) q n) ∧ q ^ n ≤ N * n + shortCost q n := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let U := (shortPoints K q n)ᶜ
  let orb (x : K) := Finset.univ.image fun i : Fin n => x ^ (q ^ i.val)
  let S := U.image orb
  have hequal (x : K) (r : Fin n) : orb x = orb (x ^ (q ^ r.val)) := by
    have hshift (j : Fin n) : (x ^ (q ^ r.val)) ^ (q ^ j.val) = x ^ (q ^ (j + r).val) := by
      rw [← undo_rotation hK (x ^ (q ^ r.val)) j r, ← pow_mul x, ← pow_add,
        Nat.add_sub_of_le r.isLt.le, ← hK, FiniteField.pow_card]
    ext y
    constructor
    · intro hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨j - r, Finset.mem_univ _, by rw [hshift, sub_add_cancel]⟩
    · intro hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨j + r, Finset.mem_univ _, (hshift j).symm⟩
  let v := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hchoose (i : Fin S.card) : ∃ x ∈ U, orb x = (v i).val := Finset.mem_image.mp (v i).property
  choose rep hrep horb using hchoose
  have hdis : Function.Injective fun p : Fin S.card × Fin n => rep p.1 ^ (q ^ p.2.val) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hij
    have he : rep a ^ (q ^ (i - j).val) = rep b := conjugate_difference hK i j hij
    have hs : orb (rep a) = orb (rep b) := by
      rw [hequal (rep a) (i - j), he]
    have hab : a = b := v.injective (Subtype.ext ((horb a).symm.trans (hs.trans (horb b))))
    subst b
    have hi : i = j := fullOrbit_of_notMem hK hn (Finset.mem_compl.mp (hrep a)) hij
    exact Prod.ext rfl hi
  refine ⟨S.card, ⟨⟨rep, fun a => by rw [← hK, FiniteField.pow_card], hdis⟩⟩, ?_⟩
  have hU : U ⊆ S.biUnion id := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨orb x, Finset.mem_image_of_mem orb hx, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, by simp⟩
  have hc : U.card ≤ S.card * n := by
    refine ((Finset.card_le_card hU).trans Finset.card_biUnion_le).trans ?_
    rw [show S.card * n = ∑ _ ∈ S, n by simp]
    apply Finset.sum_le_sum
    intro s hs
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin _))
  have hc' : U.card = q ^ n - (shortPoints K q n).card := by
    rw [← hK]
    exact Finset.card_compl _
  have hshort := card_shortPoints_le K hq n
  omega

end Representatives

section BlockDiagonal

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {R Cc : ι → Type*} [∀ i, Fintype (Cc i)]

private theorem block_mulVec (A : ∀ i, Matrix (R i) (Cc i) K)
    (x : (Σ i, Cc i) → K) (i : ι) (l : R i) :
    (Matrix.blockDiagonal' A).mulVecLin x ⟨i, l⟩ =
      (A i).mulVecLin (fun j => x ⟨i, j⟩) l := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hj
    exact Finset.sum_eq_zero fun u _ => by
      rw [Matrix.blockDiagonal'_apply_ne A l u hj.symm, zero_mul]
  · simp

/-- The rank of a genuine dependent block diagonal matrix is the sum
of its ranks. The constituent rectangular sizes may all differ. -/
theorem rank_blockDiagonal (A : ∀ i, Matrix (R i) (Cc i) K) :
    (Matrix.blockDiagonal' A).rank = ∑ i, (A i).rank := by
  let B := Matrix.blockDiagonal' A
  let E : (LinearMap.range B.mulVecLin) ≃ₗ[K] ∀ i, LinearMap.range (A i).mulVecLin :=
    { toFun := fun y i => ⟨fun l => y.val ⟨i, l⟩, by
        obtain ⟨x, hx⟩ := y.property
        rw [← hx]
        exact ⟨fun j => x ⟨i, j⟩, funext fun l => (block_mulVec A x i l).symm⟩⟩
      invFun := fun g => ⟨fun p => (g p.1).val p.2, by
        choose x hx using fun i => (g i).property
        refine ⟨fun p => x p.1 p.2, ?_⟩
        funext p
        obtain ⟨i, l⟩ := p
        exact (block_mulVec A _ i l).trans (congrFun (hx i) l)⟩
      left_inv := by intro y; rfl
      right_inv := by intro g; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  exact E.finrank_eq.trans (Module.finrank_pi_fintype K)

end BlockDiagonal

section Plain

variable {K : Type*} [Field K]

/-- Concrete aggregate rank for every split probe. -/
theorem SplitProbe.block_rank (P : SplitProbe K n k) (q : ℕ) (x : K) :
    (Matrix.blockDiagonal' fun i => orbitMatrix q (P.exps i) (P.A i) x).rank =
      P.answer q x :=
  rank_blockDiagonal _

/-- The plain case has one block per ordered tuple. Neither an arbitrary
coefficient field nor repeated tuple coordinates cause any extra assumptions. -/
def RankTest.plain (T : RankTest K) (n : ℕ) (hd : T.degree ≤ T.arity) : SplitProbe K n T.arity where
  blocks := Fintype.card (Fin T.arity → Fin n)
  rows _ := T.rows
  cols _ := T.cols
  A _ := T.matrix
  bounded _ i j := (T.bounded i j).trans hd
  exps := (Fintype.equivFin _).symm
  owner := Fintype.equivFin _
  own := Equiv.apply_symm_apply _
  perm e := ⟨Equiv.refl _, Equiv.symm_apply_apply _ e⟩
  stable e r := by simp
  cost := (T.rows + T.cols) * n ^ T.arity
  budget i := by
    apply Nat.le_mul_of_pos_right
    exact Finset.card_pos.mpr ⟨(Fintype.equivFin _).symm i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Equiv.apply_symm_apply _ i⟩⟩

/-- Explicit covariance in the plain case. -/
theorem RankTest.plain_covariant (T : RankTest K) (n q : ℕ) (hd : T.degree ≤ T.arity) :
    (T.plain n hd).Covariant q := by
  intro i r x hx
  let e := (T.plain n hd).exps i
  have he : (T.plain n hd).exps ((T.plain n hd).shift r i) = fun j => e j + r :=
    Equiv.symm_apply_apply _ _
  have hs : (fun j => x ^ (q ^ (e j + r).val)) =
      (fun j => (x ^ (q ^ r.val)) ^ (q ^ (e j).val)) := by
    funext j
    have hy : (x ^ (q ^ r.val)) ^ (q ^ n) = x ^ (q ^ r.val) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hx]
    rw [← undo_rotation_of_fixed hy (e j) r, ← pow_mul x, ← pow_add,
      Nat.add_sub_of_le r.isLt.le, hx]
  unfold SplitProbe.rankAt
  rw [he]
  unfold orbitMatrix
  rw [hs]
  rfl

theorem RankTest.plain_answer (T : RankTest K) (n q : ℕ) (hd : T.degree ≤ T.arity) (x : K) :
    (T.plain n hd).answer q x = ∑ e : Fin T.arity → Fin n, T.output q e x :=
  Equiv.sum_comp (Fintype.equivFin _).symm (fun e => T.output q e x)

end Plain

section Adaptive

variable {K α Ω : Type*} [Field K] [Fintype α] {H D : ℕ}

/-- A query with a certified bound on the number of exceptional answers.
`H` and `D` are common nonnegative integer scaling factors. -/
structure Query (α : Type*) [Fintype α] (H D : ℕ) where
  price : ℕ
  response : α → ℕ
  reference : ℕ
  bound : H * (Finset.univ.filter fun a => response a ≠ reference).card ≤ price * D

/-- Change to a weaker common bound, for example to mix different orders. -/
def Query.weaken (Q : Query α H D) {H' D' : ℕ} (hH : 0 < H) (h : H' * D ≤ H * D') :
    Query α H' D' where
  price := Q.price
  response := Q.response
  reference := Q.reference
  bound := by
    apply Nat.le_of_mul_le_mul_left _ hH
    rw [Nat.mul_left_comm H H']
    refine (Nat.mul_le_mul_left H' Q.bound).trans ?_
    rw [Nat.mul_left_comm H' Q.price, Nat.mul_left_comm H Q.price]
    exact Nat.mul_le_mul_left _ h

/-- Convert the polynomial matrix estimate into a query certificate
with arbitrary coefficients. -/
def SplitProbe.asQuery (P : SplitProbe K n k) (I : OrbitInputs K α q n)
    (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q) (hP : P.Covariant q) :
    Query α (2 * n ^ k * q ^ (n ⌈/⌉ k)) (k * widthFactor n k * q ^ n) where
  price := P.cost
  response a := P.answer q (I.rep a)
  reference := P.baseline q hn
  bound := P.exception_arbitrary I hn hk hq hP

/-- A stronger certificate when the block ranks respect Frobenius. -/
def SplitProbe.asGroundQuery (P : SplitProbe K n k) (I : OrbitInputs K α q n)
    (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q) (hP : P.Covariant q) (hF : P.FixedRanks q) :
    Query α (2 * n ^ k * q ^ (n ⌈/⌉ k) * n) (k * (k * widthFactor n k * q ^ n)) where
  price := P.cost
  response a := P.answer q (I.rep a)
  reference := P.best I
  bound := P.exception_ground I hn hk hq hP hF

/-- A well-founded adaptive decision tree. A query returns one integer. -/
inductive Strategy (α : Type*) [Fintype α] (H D : ℕ) where
  | guess (a : α)
  | ask (probe : Query α H D) (next : ℕ → Strategy α H D)

namespace Strategy

def prediction : Strategy α H D → α → α
  | .guess b, _ => b
  | .ask Q next, a => (next (Q.response a)).prediction a

def paid : Strategy α H D → α → ℕ
  | .guess _, _ => 0
  | .ask Q next, a => Q.price + (next (Q.response a)).paid a

variable [DecidableEq α]

def correct (A : Strategy α H D) (S : Finset α) : Finset α :=
  S.filter fun a => A.prediction a = a

/-- The cost bound is required only on actual inputs in `S`. The induction
therefore remains valid even when a reference history is unrealizable. -/
theorem success_bound (A : Strategy α H D) (S : Finset α) (B : ℕ)
    (hcost : ∀ a ∈ S, A.paid a ≤ B) :
    H * (A.correct S).card ≤ H + B * D := by
  induction A generalizing S B with
  | guess b =>
    have hs : (guess b : Strategy α H D).correct S ⊆ {b} := by
      intro a ha
      have he : b = a := (Finset.mem_filter.mp ha).2
      exact Finset.mem_singleton.mpr he.symm
    have hcard := Finset.card_le_card hs
    rw [Finset.card_singleton] at hcard
    exact (Nat.mul_le_mul_left H hcard).trans (by rw [Nat.mul_one]; omega)
  | ask Q next ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := hs
      have hB : Q.price ≤ B := (Nat.le_add_right _ _).trans (hcost a ha)
      let R := S.filter fun a => Q.response a = Q.reference
      let E := Finset.univ.filter fun a => Q.response a ≠ Q.reference
      have hr : ∀ b ∈ R, (next Q.reference).paid b ≤ B - Q.price := by
        intro b hb
        obtain ⟨hbS, hresp⟩ := Finset.mem_filter.mp hb
        have h := hcost b hbS
        rw [paid, hresp] at h
        omega
      have hsub : (ask Q next).correct S ⊆ E ∪ (next Q.reference).correct R := by
        intro b hb
        obtain ⟨hbS, hpred⟩ := Finset.mem_filter.mp hb
        apply Finset.mem_union.mpr
        by_cases he : Q.response b = Q.reference
        · rw [prediction, he] at hpred
          exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbS, he⟩, hpred⟩)
        · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ b, he⟩)
      calc
        _ ≤ H * (E.card + ((next Q.reference).correct R).card) :=
          Nat.mul_le_mul_left H ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        _ ≤ Q.price * D + (H + (B - Q.price) * D) := by
          rw [Nat.mul_add]
          exact Nat.add_le_add Q.bound (ih Q.reference R (B - Q.price) hr)
        _ = _ := by rw [Nat.add_left_comm, ← Nat.add_mul, Nat.add_sub_of_le hB]
    · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [h, correct]

/-- The hard-budget bound after finite randomization. -/
theorem randomized_bound [Fintype Ω] [Nonempty Ω] (A : Ω → Strategy α H D)
    (B u v : ℕ) (hcost : ∀ ω a, (A ω).paid a ≤ B)
    (hp : ∀ a : α, u * Fintype.card Ω ≤
      v * (Finset.univ.filter fun ω => (A ω).prediction a = a).card) :
    H * (Fintype.card α * u) ≤ v * (H + B * D) := by
  have hsum : (∑ a : α, (Finset.univ.filter fun ω => (A ω).prediction a = a).card) =
      ∑ ω, ((A ω).correct Finset.univ).card := by
    simp only [correct, Finset.card_filter]
    rw [Finset.sum_comm]
  have hl : Fintype.card α * (u * Fintype.card Ω) ≤
      v * ∑ ω, ((A ω).correct Finset.univ).card := by
    rw [← hsum, Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun a _ => hp a)
  have hr : H * ∑ ω, ((A ω).correct Finset.univ).card ≤ Fintype.card Ω * (H + B * D) := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun ω _ =>
        (A ω).success_bound Finset.univ B (fun a _ => hcost ω a))
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Ω))
  calc
    _ = H * (Fintype.card α * (u * Fintype.card Ω)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left H hl
    _ = v * (H * ∑ ω, ((A ω).correct Finset.univ).card) := by ac_rfl
    _ ≤ v * (Fintype.card Ω * (H + B * D)) := Nat.mul_le_mul_left _ hr
    _ = _ := by ac_rfl

end Strategy

end Adaptive

section Mixed

variable {K α Ω : Type*} [Field K] {j : ℕ}

/-- A simple sufficient threshold for comparing every order up to `k`. -/
def orderCutoff (k : ℕ) : ℕ := (k * k) * (2 + 16 * (k * k))

/-- For fixed maximum order, all lower orders have at least the same
product `n^order * q^ceil(n/order)` once the extension is large enough. -/
theorem order_comparison (hq : 2 ≤ q) (hj : 0 < j) (hjk : j ≤ k)
    (hlarge : orderCutoff k < n) :
    n ^ k * q ^ (n ⌈/⌉ k) ≤ n ^ j * q ^ (n ⌈/⌉ j) := by
  have hk : 0 < k := hj.trans_le hjk
  let m := n ⌈/⌉ (k * k)
  have hm : n ≤ k * k * m := (ceilDiv_le_iff_le_mul (Nat.mul_pos hk hk)).mp le_rfl
  have hl : 2 + 16 * (k * k) < m := Nat.lt_of_mul_lt_mul_left (hlarge.trans_le hm)
  have hpoly : (2 * (k * k)) * m ^ 1 < 2 ^ m := by
    apply polynomial_lt_two_pow
    change 2 + 2 * (k * k) * 8 < m
    omega
  have hsmall : n ≤ q ^ (m - 1) := by
    have h : 2 * n ≤ 2 ^ m := by
      rw [pow_one, Nat.mul_assoc] at hpoly
      exact (Nat.mul_le_mul_left 2 hm).trans hpoly.le
    have he : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [he] at h
    exact (Nat.le_of_mul_le_mul_left h (by decide)).trans (Nat.pow_le_pow_left hq _)
  have hstep (i : ℕ) (hi : 0 < i) (hik : i + 1 ≤ k) :
      n ^ (i + 1) * q ^ (n ⌈/⌉ (i + 1)) ≤ n ^ i * q ^ (n ⌈/⌉ i) := by
    let a := n ⌈/⌉ i
    let b := n ⌈/⌉ (i + 1)
    have ha : n ≤ i * a := (ceilDiv_le_iff_le_mul hi).mp le_rfl
    have hb : (i + 1) * (b - 1) ≤ n := by
      by_cases hb0 : b = 0
      · simp [hb0]
      by_contra! h
      have hbad : b ≤ b - 1 := (ceilDiv_le_iff_le_mul (Nat.succ_pos i)).mpr h.le
      omega
    have h1 : i * n + n ≤ i * (i + 1) * a := by
      rw [← Nat.succ_mul, Nat.mul_comm i (i + 1), Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ha
    have h2 : i * (i + 1) * (b - 1) ≤ i * n := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hb
    have h3 : n ≤ i * (i + 1) * (a - (b - 1)) := by
      rw [Nat.mul_sub]
      omega
    have h4 : m ≤ a - (b - 1) := by
      apply (ceilDiv_le_iff_le_mul (Nat.mul_pos hk hk)).mpr
      exact h3.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hik))
    have h5 : m - 1 + b ≤ a := by omega
    rw [pow_succ n, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ hsmall).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) h5
  have chain (i : ℕ) (hji : j ≤ i) (hik : i ≤ k) :
      n ^ i * q ^ (n ⌈/⌉ i) ≤ n ^ j * q ^ (n ⌈/⌉ j) := by
    induction hji with
    | refl => exact le_rfl
    | @step i hi ih => exact (hstep i (hj.trans_le hi) hik).trans (ih (by omega))
  exact chain k hjk le_rfl

/-- There are at least three disjoint full orbits and they contain at
least half the field in total for `n ≥ 10`. -/
theorem many_orbit_inputs [Fintype K] (hK : Fintype.card K = q ^ n) (hn : 10 ≤ n)
    (hq : 2 ≤ q) :
    ∃ N : ℕ, Nonempty (OrbitInputs K (Fin N) q n) ∧ 3 ≤ N ∧ q ^ n ≤ 2 * N * n := by
  obtain ⟨N, hN, hb⟩ := exists_orbit_inputs hK (by omega) hq
  have hh := shortCost_add_length_le_half hq hn
  have hs : q ^ n ≤ 2 * N * n := by rw [Nat.mul_assoc]; omega
  have hlin : 2 * (3 * n) ≤ q ^ n := by
    calc
      _ ≤ 2 * 2 ^ (n - n / 2) := Nat.mul_le_mul_left _ (linear_le_half_pow hn)
      _ = 2 ^ (n - n / 2 + 1) := (pow_succ' _ _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left hq _
  have hnum : 3 * n ≤ N * n := by
    rw [Nat.mul_assoc] at hs
    omega
  exact ⟨N, hN, Nat.le_of_mul_le_mul_right hnum (by omega), hs⟩

variable [Fintype α]

/-- Weaken both scaling factors independently. -/
def Query.relax {H D H' D' : ℕ} (Q : Query α H D) (hh : H' ≤ H) (hd : D ≤ D') :
    Query α H' D' where
  price := Q.price
  response := Q.response
  reference := Q.reference
  bound := (Nat.mul_le_mul_right _ hh).trans (Q.bound.trans (Nat.mul_le_mul_left _ hd))

/-- Conversion from any admissible order to common scaling factors. -/
def SplitProbe.mixedQuery (P : SplitProbe K n j) (I : OrbitInputs K α q n)
    (hn : 0 < n) (hj : 0 < j) (hq : 2 ≤ q) (hP : P.Covariant q)
    (hjk : j ≤ k) (hlarge : orderCutoff k < n) :
    Query α (2 * (n ^ k * q ^ (n ⌈/⌉ k))) (k * widthConstant k * q ^ n) := by
  refine (P.asQuery I hn hj hq hP).relax ?_ ?_
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (order_comparison hq hj hjk hlarge)
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hjk
      ((min_le_right _ _).trans (widthConstant_mono hj hjk)))

def SplitProbe.mixedGroundQuery (P : SplitProbe K n j) (I : OrbitInputs K α q n)
    (hn : 0 < n) (hj : 0 < j) (hq : 2 ≤ q) (hP : P.Covariant q) (hF : P.FixedRanks q)
    (hjk : j ≤ k) (hlarge : orderCutoff k < n) :
    Query α (2 * (n ^ k * q ^ (n ⌈/⌉ k) * n)) (k * k * widthConstant k * q ^ n) := by
  refine (P.asGroundQuery I hn hj hq hP hF).relax ?_ ?_
  · rw [Nat.mul_assoc 2 (n ^ j), Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n (order_comparison hq hj hjk hlarge))
  · rw [← Nat.mul_assoc j, ← Nat.mul_assoc j]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hjk hjk)
      ((min_le_right _ _).trans (widthConstant_mono hj hjk)))

variable [DecidableEq α] [Fintype Ω] [Nonempty Ω]

private theorem recovery_bound {R F : ℕ} (hq : 0 < q)
    (hsize : 3 ≤ Fintype.card α) (hcover : q ^ n ≤ 2 * Fintype.card α * n)
    (A : Ω → Strategy α (2 * R) (F * q ^ n)) (B : ℕ)
    (hcost : ∀ ω a, (A ω).paid a ≤ B)
    (hp : ∀ a : α, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω => (A ω).prediction a = a).card) :
    R ≤ 3 * B * F * n := by
  have hs := Strategy.randomized_bound A B 2 3 hcost hp
  rw [← Nat.mul_assoc (2 * R), Nat.mul_comm _ 2] at hs
  have hnum : 3 * (2 * R) ≤ 2 * R * Fintype.card α := by
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ hsize
  have hm : 2 * R * Fintype.card α ≤ 3 * (B * (F * q ^ n)) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hq (n := n))
  calc
    _ ≤ _ := Nat.mul_le_mul_left R hcover
    _ = (2 * R * Fintype.card α) * n := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right n hm
    _ = _ := by ac_rfl

/-- Adaptive finite-randomness lower bound for common certificates
admitting all the mixed-order queries above. -/
theorem mixed_arbitrary_lower (hn : 0 < n) (hk : 0 < k) (hq : 0 < q)
    (hsize : 3 ≤ Fintype.card α) (hcover : q ^ n ≤ 2 * Fintype.card α * n)
    (A : Ω → Strategy α (2 * (n ^ k * q ^ (n ⌈/⌉ k))) (k * widthConstant k * q ^ n))
    (B : ℕ) (hcost : ∀ ω a, (A ω).paid a ≤ B)
    (hp : ∀ a : α, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω => (A ω).prediction a = a).card) :
    n ^ (k - 1) * q ^ (n ⌈/⌉ k) ≤ 3 * B * (k * widthConstant k) := by
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_right_comm, ← pow_succ, Nat.sub_add_cancel hk]
  exact recovery_bound hq hsize hcover A B hcost hp

/-- Ground-coefficient counterpart with the full factor `n^k`. -/
theorem mixed_ground_lower (hn : 0 < n) (hq : 0 < q)
    (hsize : 3 ≤ Fintype.card α) (hcover : q ^ n ≤ 2 * Fintype.card α * n)
    (A : Ω → Strategy α (2 * (n ^ k * q ^ (n ⌈/⌉ k) * n))
      (k * k * widthConstant k * q ^ n))
    (B : ℕ) (hcost : ∀ ω a, (A ω).paid a ≤ B)
    (hp : ∀ a : α, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω => (A ω).prediction a = a).card) :
    n ^ k * q ^ (n ⌈/⌉ k) ≤ 3 * B * (k * k * widthConstant k) :=
  Nat.le_of_mul_le_mul_right (recovery_bound hq hsize hcover A B hcost hp) hn

end Mixed

section MatrixStrategies

variable {K α Ω : Type*} [Field K] {H D : ℕ}

/-- The observation is the rank of a single matrix over the coefficient field. -/
def SplitProbe.measured (P : SplitProbe K n k) (q : ℕ) (x : K) : ℕ :=
  (Matrix.blockDiagonal' fun i => orbitMatrix q (P.exps i) (P.A i) x).rank

/-- Coefficient restriction for the base-field model. -/
def OverBase (F K : Type*) [Field F] [Field K] [Algebra F K] (n j : ℕ)
    (P : SplitProbe K n j) : Prop :=
  ∀ i l b, ∃ p : MvPolynomial (Fin j) F, MvPolynomial.map (algebraMap F K) p = P.A i l b

/-- Decision trees in the matrix model. A node contains the matrices and
the structural hypotheses on their indexing, with no exceptional-set or
success bound assumed. -/
inductive RankTree (K α : Type*) [Field K] (n q k : ℕ)
    (allowed : ∀ j, SplitProbe K n j → Prop) where
  | guess (b : α)
  | ask (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) (P : SplitProbe K n j) (hcov : P.Covariant q)
      (hadm : allowed j P) (next : ℕ → RankTree K α n q k allowed)

namespace RankTree

variable {allowed : ∀ j, SplitProbe K n j → Prop}

/-- Plain tests carry the required shift compatibility automatically. -/
def plainAsk (T : RankTest K) (hd : T.degree ≤ T.arity) (hk : T.arity ≤ k)
    (hadm : allowed T.arity (T.plain n hd)) (next : ℕ → RankTree K α n q k allowed) :
    RankTree K α n q k allowed :=
  .ask T.arity T.pos hk _ (T.plain_covariant n q hd) hadm next

def predict : RankTree K α n q k allowed → K → α
  | .guess b, _ => b
  | .ask _ _ _ P _ _ next, x => (next (P.measured q x)).predict x

def cost : RankTree K α n q k allowed → K → ℕ
  | .guess _, _ => 0
  | .ask _ _ _ P _ _ next, x => P.cost + (next (P.measured q x)).cost x

variable [Fintype α] (I : OrbitInputs K α q n)

private theorem simulate (A : RankTree K α n q k allowed)
    (hqy : ∀ j, 0 < j → j ≤ k → ∀ P : SplitProbe K n j, P.Covariant q → allowed j P →
      ∃ Q : Query α H D, Q.price = P.cost ∧ ∀ a, Q.response a = P.measured q (I.rep a)) :
    ∃ S : Strategy α H D, ∀ a, S.prediction a = A.predict (I.rep a) ∧ S.paid a = A.cost (I.rep a) := by
  induction A with
  | guess b => exact ⟨.guess b, fun a => ⟨rfl, rfl⟩⟩
  | ask j hj hjk P hcov hadm next ih =>
    obtain ⟨Q, hprice, hresp⟩ := hqy j hj hjk P hcov hadm
    choose S hS using ih
    refine ⟨.ask Q S, fun a => ?_⟩
    rw [Strategy.prediction, Strategy.paid, predict, cost, hresp, hprice]
    exact ⟨(hS _ a).1, congrArg (P.cost + ·) (hS _ a).2⟩

variable [DecidableEq α] [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
private theorem simulate_family (A : Ω → RankTree K α n q k allowed)
    (hqy : ∀ j, 0 < j → j ≤ k → ∀ P : SplitProbe K n j, P.Covariant q → allowed j P →
      ∃ Q : Query α H D, Q.price = P.cost ∧ ∀ a, Q.response a = P.measured q (I.rep a))
    (B : ℕ) (hcost : ∀ ω a, (A ω).cost (I.rep a) ≤ B)
    (hp : ∀ a : α, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω => (A ω).predict (I.rep a) = a).card) :
    ∃ S : Ω → Strategy α H D, (∀ ω a, (S ω).paid a ≤ B) ∧
      ∀ a : α, 2 * Fintype.card Ω ≤
        3 * (Finset.univ.filter fun ω => (S ω).prediction a = a).card := by
  choose S he using fun ω => simulate I (A ω) hqy
  refine ⟨S, fun ω a => (he ω a).2.trans_le (hcost ω a), ?_⟩
  intro a
  have hpr (ω : Ω) := (he ω a).1
  simpa only [hpr] using hp a

/-- Finite-randomness, hard-budget lower bound for the actual matrix
observations with arbitrary coefficients and all orders up to `k`. -/
theorem arbitrary_lower (hn : 0 < n) (hk : 0 < k) (hq : 2 ≤ q)
    (hlarge : orderCutoff k < n) (hsize : 3 ≤ Fintype.card α)
    (hcover : q ^ n ≤ 2 * Fintype.card α * n)
    (A : Ω → RankTree K α n q k (fun _ _ => True))
    (B : ℕ) (hcost : ∀ ω a, (A ω).cost (I.rep a) ≤ B)
    (hp : ∀ a : α, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω => (A ω).predict (I.rep a) = a).card) :
    n ^ (k - 1) * q ^ (n ⌈/⌉ k) ≤ 3 * B * (k * widthConstant k) := by
  obtain ⟨S, hc, hs⟩ := simulate_family I A
    (H := 2 * (n ^ k * q ^ (n ⌈/⌉ k))) (D := k * widthConstant k * q ^ n)
    (fun _ hj hjk P hcov _ =>
      ⟨P.mixedQuery I hn hj hq hcov hjk hlarge, rfl, fun a => (P.block_rank q (I.rep a)).symm⟩)
    B hcost hp
  exact mixed_arbitrary_lower hn hk (by omega) hsize hcover S B hc hs

/-- Ground-field lower bound without any rank exception hypothesis in
the strategy interface. The same proof permits an infinite ambient field. -/
theorem ground_lower (F : Type*) [Field F] [Fintype F] [Algebra F K]
    (I : OrbitInputs K α (Fintype.card F) n) (hn : 0 < n)
    (hlarge : orderCutoff k < n) (hsize : 3 ≤ Fintype.card α)
    (hcover : Fintype.card F ^ n ≤ 2 * Fintype.card α * n)
    (A : Ω → RankTree K α n (Fintype.card F) k (OverBase F K n))
    (B : ℕ) (hcost : ∀ ω a, (A ω).cost (I.rep a) ≤ B)
    (hp : ∀ a : α, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω => (A ω).predict (I.rep a) = a).card) :
    n ^ k * Fintype.card F ^ (n ⌈/⌉ k) ≤ 3 * B * (k * k * widthConstant k) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨S, hc, hs⟩ := simulate_family I A
    (H := 2 * (n ^ k * Fintype.card F ^ (n ⌈/⌉ k) * n))
    (D := k * k * widthConstant k * Fintype.card F ^ n)
    (fun _ hj hjk P hcov hadm =>
      ⟨P.mixedGroundQuery I hn hj hq hcov (P.fixedRanks_of_base F hj hadm) hjk hlarge,
        rfl, fun a => (P.block_rank _ (I.rep a)).symm⟩)
    B hcost hp
  exact mixed_ground_lower hn (by omega) hsize hcover S B hc hs

end RankTree

end MatrixStrategies

section Irreducibles

/-- The promise consists of all monic irreducible polynomials of the stated degree. -/
abbrev Irreducibles (F : Type*) [Field F] (n : ℕ) :=
  {p : F[X] // p.Monic ∧ Irreducible p ∧ p.natDegree = n}

variable {K α : Type*} [Field K] (F : Type*) [Field F] [Fintype F] [Algebra F K]

theorem minpoly_qpow (x : K) (t : ℕ) :
    minpoly F (x ^ (Fintype.card F ^ t)) = minpoly F x := by
  let σ := FiniteField.frobeniusAlgHom F K ^ t
  have h := minpoly.algHom_eq σ σ.injective x
  simpa only [σ, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h

variable [Fintype K]

private theorem extension_degree (hK : Fintype.card K = Fintype.card F ^ n) :
    Module.finrank F K = n :=
  Nat.pow_right_injective Fintype.one_lt_card (Module.card_eq_pow_finrank.symm.trans hK)

/-- Adjoin a root and embed the degree-`n` extension into `K`. Distinct powers
of its Frobenius are distinct already on the generating root. -/
theorem root_of_irreducible (hK : Fintype.card K = Fintype.card F ^ n)
    (f : Irreducibles F n) :
    ∃ x : K, minpoly F x = f.val ∧ FullOrbit (Fintype.card F) n x := by
  letI : Fact (Irreducible f.val) := ⟨f.property.2.1⟩
  letI : Module.Finite F (AdjoinRoot f.val) := f.property.1.finite_adjoinRoot
  letI : Finite (AdjoinRoot f.val) := Module.finite_of_finite F
  have hd : Module.finrank F (AdjoinRoot f.val) = n := by
    rw [(AdjoinRoot.powerBasis f.property.1.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, f.property.2.2]
  obtain ⟨φ⟩ : Nonempty (AdjoinRoot f.val →ₐ[F] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [hd, extension_degree F hK])
  let x := AdjoinRoot.root f.val
  refine ⟨φ x, ?_, ?_⟩
  · rw [minpoly.algHom_eq φ φ.injective, AdjoinRoot.minpoly_root f.property.1.ne_zero,
      f.property.1.leadingCoeff, inv_one, map_one, mul_one]
  intro i j hij
  let v : Fin n → Fin (Module.finrank F (AdjoinRoot f.val)) :=
    fun s => ⟨s.val, hd.symm ▸ s.isLt⟩
  have hroot : x ^ (Fintype.card F ^ i.val) = x ^ (Fintype.card F ^ j.val) := by
    apply φ.injective
    rw [map_pow, map_pow]
    exact hij
  have he : v i = v j := by
    apply (FiniteField.bijective_frobeniusAlgHom_pow F (AdjoinRoot f.val)).injective
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
    exact hroot
  have hv := congrArg Fin.val he
  exact Fin.ext hv

/-- Every full orbit has a degree-`n` label. Its conjugates account for
the complete root multiset, with no multiplicities left over. -/
theorem full_orbit_label [DecidableEq K]
    (hK : Fintype.card K = Fintype.card F ^ n) (x : K)
    (hx : FullOrbit (Fintype.card F) n x) :
    (minpoly F x).Monic ∧ Irreducible (minpoly F x) ∧ (minpoly F x).natDegree = n ∧
      ((minpoly F x).map (algebraMap F K)).roots =
        (Finset.univ.image fun i : Fin n => x ^ (Fintype.card F ^ i.val)).val := by
  have hint := IsIntegral.of_finite F x
  let p := (minpoly F x).map (algebraMap F K)
  let f (i : Fin n) := x ^ (Fintype.card F ^ i.val)
  let S := Finset.univ.image f
  have hz : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap F K).injective).mpr (minpoly.ne_zero hint)
  have heval (i : Fin n) : p.eval (f i) = 0 := by
    unfold p f
    rw [Polynomial.eval_map_algebraMap, ← minpoly_qpow F x i.val]
    exact minpoly.aeval F _
  have hc : S.card = n := by
    rw [show S = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hx,
      Finset.card_univ, Fintype.card_fin]
  have hle : p.natDegree ≤ n := by
    rw [show p = (minpoly F x).map (algebraMap F K) from rfl, Polynomial.natDegree_map,
      ← extension_degree F hK]
    exact minpoly.natDegree_le x
  have hge : n ≤ p.natDegree := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      card_le_natDegree_of_pullback Finset.univ f hx p hz (fun i _ => heval i)
  refine ⟨minpoly.monic hint, minpoly.irreducible hint,
    (Polynomial.natDegree_map (p := minpoly F x) (algebraMap F K)).symm.trans (hle.antisymm hge),
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_ (hle.trans_eq hc.symm) hz⟩
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact heval i

theorem labels_injective (hK : Fintype.card K = Fintype.card F ^ n) (hn : 0 < n)
    (I : OrbitInputs K α (Fintype.card F) n) :
    Function.Injective (fun a => minpoly F (I.rep a)) := by
  classical
  intro a b h
  have hfull : FullOrbit (Fintype.card F) n (I.rep a) := by
    intro i j hij
    exact congrArg Prod.snd (I.disjoint (a₁ := (a, i)) (a₂ := (a, j)) hij)
  have hroots := (full_orbit_label F hK (I.rep a) hfull).2.2.2
  have hmem : I.rep b ∈ ((minpoly F (I.rep a)).map (algebraMap F K)).roots := by
    rw [show minpoly F (I.rep a) = minpoly F (I.rep b) from h]
    have hz := (Polynomial.map_ne_zero_iff (algebraMap F K).injective).mpr
      (minpoly.ne_zero (IsIntegral.of_finite F (I.rep b)))
    rw [Polynomial.mem_roots hz, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F _
  rw [hroots, Finset.mem_val] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  have hpair : (a, i) = (b, (⟨0, hn⟩ : Fin n)) := by
    apply I.disjoint
    simpa only [pow_zero, pow_one] using hi
  exact congrArg Prod.fst hpair

/-- A system of representatives indexed by **all** monic irreducibles of
degree `n`, with an explicit prescription for their labels. -/
theorem irreducible_orbit_inputs (hK : Fintype.card K = Fintype.card F ^ n) :
    ∃ I : OrbitInputs K (Irreducibles F n) (Fintype.card F) n,
      ∀ f, minpoly F (I.rep f) = f.val := by
  choose rep hlabel hfull using root_of_irreducible F hK
  have hd : Function.Injective fun z : Irreducibles F n × Fin n =>
      rep z.1 ^ (Fintype.card F ^ z.2.val) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    have ha : a = b := by
      apply Subtype.ext
      rw [← hlabel a, ← hlabel b, ← minpoly_qpow F (rep a) i.val,
        ← minpoly_qpow F (rep b) j.val]
      exact congrArg (minpoly F) h
    subst b
    exact Prod.ext rfl (hfull a h)
  exact ⟨⟨rep, fun a => by rw [← hK, FiniteField.pow_card], hd⟩, hlabel⟩

/-- Sufficiently many irreducibles for the hard-budget lower bounds. -/
theorem irreducible_count (hK : Fintype.card K = Fintype.card F ^ n) (hn : 10 ≤ n) :
    3 ≤ Nat.card (Irreducibles F n) ∧
      Fintype.card F ^ n ≤ 2 * Nat.card (Irreducibles F n) * n := by
  obtain ⟨I, hlabel⟩ := irreducible_orbit_inputs F hK
  have hinj : Function.Injective I.rep := by
    intro a b h
    exact Subtype.ext ((hlabel a).symm.trans ((congrArg (minpoly F) h).trans (hlabel b)))
  letI : Fintype (Irreducibles F n) := Fintype.ofInjective I.rep hinj
  obtain ⟨N, ⟨J⟩, hN, hcov⟩ := many_orbit_inputs hK hn Fintype.one_lt_card
  let f : Fin N → Irreducibles F n := fun a => ⟨minpoly F (J.rep a), by
    classical
    have hfull : FullOrbit (Fintype.card F) n (J.rep a) := by
      intro i j hij
      have hp : (a, i) = (a, j) := J.disjoint hij
      exact congrArg Prod.snd hp
    obtain ⟨hm, hi, hd, _⟩ := full_orbit_label F hK (J.rep a) hfull
    exact ⟨hm, hi, hd⟩⟩
  have hf : Function.Injective f := by
    intro a b he
    exact labels_injective F hK (by omega) J (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  rw [Nat.card_eq_fintype_card]
  exact ⟨hN.trans hcard, hcov.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard))⟩

end Irreducibles

section LabelledTrees

open scoped Classical

variable {K L α Ω : Type*} [Field K] [Field L]

/-- Embed a complete representative system into an arbitrary coefficient field. -/
def OrbitInputs.map (I : OrbitInputs K α q n) (φ : K →+* L) : OrbitInputs L α q n where
  rep a := φ (I.rep a)
  fixed a := by rw [← map_pow, I.fixed]
  disjoint := by
    intro a b hab
    apply I.disjoint
    apply φ.injective
    rw [map_pow, map_pow]
    exact hab

variable (F : Type*) [Field F] [Fintype F] [Fintype K] [Algebra F K] [Algebra F L]
  (hK : Fintype.card K = Fintype.card F ^ n) (φ : K →ₐ[F] L)

/-- One fixed representative for every irreducible, in the chosen ambient field. -/
def rootsFor (hK : Fintype.card K = Fintype.card F ^ n) (φ : K →ₐ[F] L) :
    OrbitInputs L (Irreducibles F n) (Fintype.card F) n :=
  (irreducible_orbit_inputs F hK).choose.map φ.toRingHom

theorem rootsFor_label (f : Irreducibles F n) : minpoly F ((rootsFor F hK φ).rep f) = f.val := by
  change minpoly F (φ ((irreducible_orbit_inputs F hK).choose.rep f)) = _
  rw [minpoly.algHom_eq φ φ.injective]
  exact (irreducible_orbit_inputs F hK).choose_spec f

private theorem finite_labels (hK : Fintype.card K = Fintype.card F ^ n) :
    Finite (Irreducibles F n) := by
  obtain ⟨I, hI⟩ := irreducible_orbit_inputs F hK
  apply Finite.of_injective I.rep
  intro a b h
  exact Subtype.ext ((hI a).symm.trans ((congrArg (minpoly F) h).trans (hI b)))

variable [Fintype Ω] [Nonempty Ω]

/-- End-to-end lower bound for recovering the irreducible label with
finite random coins and arbitrary ambient coefficients in the split model. -/
theorem irreducible_arbitrary_lower (hn : 10 ≤ n) (hk : 0 < k) (hlarge : orderCutoff k < n)
    (A : Ω → RankTree L (Irreducibles F n) n (Fintype.card F) k (fun _ _ => True))
    (B : ℕ) (hcost : ∀ ω f, (A ω).cost ((rootsFor F hK φ).rep f) ≤ B)
    (hp : ∀ f : Irreducibles F n, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω =>
        (A ω).predict ((rootsFor F hK φ).rep f) = f).card) :
    n ^ (k - 1) * Fintype.card F ^ (n ⌈/⌉ k) ≤ 3 * B * (k * widthConstant k) := by
  classical
  letI := finite_labels F hK
  letI : Fintype (Irreducibles F n) := Fintype.ofFinite _
  have hc := irreducible_count F hK hn
  rw [Nat.card_eq_fintype_card] at hc
  exact RankTree.arbitrary_lower (rootsFor F hK φ) (by omega) hk Fintype.one_lt_card
    hlarge hc.1 hc.2 A B hcost hp

/-- The base-field lower bound on the same promise. The observation at a
node is still a matrix rank over the ambient field. -/
theorem irreducible_ground_lower (hn : 10 ≤ n) (hlarge : orderCutoff k < n)
    (A : Ω → RankTree L (Irreducibles F n) n (Fintype.card F) k (OverBase F L n))
    (B : ℕ) (hcost : ∀ ω f, (A ω).cost ((rootsFor F hK φ).rep f) ≤ B)
    (hp : ∀ f : Irreducibles F n, 2 * Fintype.card Ω ≤
      3 * (Finset.univ.filter fun ω =>
        (A ω).predict ((rootsFor F hK φ).rep f) = f).card) :
    n ^ k * Fintype.card F ^ (n ⌈/⌉ k) ≤ 3 * B * (k * k * widthConstant k) := by
  classical
  letI := finite_labels F hK
  letI : Fintype (Irreducibles F n) := Fintype.ofFinite _
  have hc := irreducible_count F hK hn
  rw [Nat.card_eq_fintype_card] at hc
  exact RankTree.ground_lower F (rootsFor F hK φ) (by omega) hlarge hc.1 hc.2 A B hcost hp

end LabelledTrees

section PrimePower

variable {p a : ℕ} [Fact p.Prime]

/-- The concrete field with `(p^a)^n` elements. -/
theorem galoisField_card (p : ℕ) [Fact p.Prime] (ha : 0 < a) (hn : 0 < n)
    [Fintype (GaloisField p (a * n))] :
    Fintype.card (GaloisField p (a * n)) = (p ^ a) ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p (a * n) (Nat.mul_pos ha hn).ne', pow_mul]

/-- A prime-power instance for multi-affine tests. -/
theorem multiaffine_orbit_bound {I J : Type*} [Fintype I] [Fintype J]
    [Fintype (GaloisField p (a * n))] (ha : 0 < a) (hn : 0 < n) (hk : 0 < k)
    (e : Fin k → Fin n)
    (A : Matrix I J (MvPolynomial (Fin k) (GaloisField p (a * n))))
    (hA : ∀ i j l, (A i j).degreeOf l ≤ 1) :
    ∃ r : Fin n, (∀ j, (e j + r).val ≤ n - n ⌈/⌉ k) ∧
      (exceptions (p ^ a) e r A).card ≤
        genericRank (rotatedMatrix (p ^ a) e r A) * k * (p ^ a) ^ (n - n ⌈/⌉ k) := by
  have hq : 2 ≤ p ^ a := Nat.one_lt_pow ha.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨r, hr, h⟩ := exists_orbit_bound (I := I) (J := J)
    (galoisField_card p ha hn) hq hn hk e
  exact ⟨r, hr, h A fun i j => totalDegree_le_of_multiaffine _ (hA i j)⟩

/-- In a concrete Galois field the asymptotic collision statement needs
no field-cardinality hypothesis and no choice of enumeration in its statement. -/
theorem galoisField_collision {ι : Type*} [Fintype ι]
    (T : ι → RankTest (GaloisField p (a * n))) (ha : 0 < a) (hn : 10 ≤ n)
    {u b c : ℕ} (hu : 0 < u) (harity : ∀ i, (T i).arity ≤ u)
    (hw : familyWeight T ≤ c * n ^ b) (hlarge : cutoff u b c < n) :
    ∃ x y : GaloisField p (a * n), x ≠ y ∧ FullOrbit (p ^ a) n x ∧
      FullOrbit (p ^ a) n y ∧ Separate (p ^ a) n x y ∧
      ∀ i (e : Fin (T i).arity → Fin n), (T i).output (p ^ a) e x = (T i).output (p ^ a) e y := by
  letI : Fintype (GaloisField p (a * n)) := Fintype.ofFinite _
  have hq : 2 ≤ p ^ a := Nat.one_lt_pow ha.ne' (Fact.out : p.Prime).one_lt
  exact polynomial_weight_collision T (galoisField_card p ha (by omega))
    hq hn hu harity hw hlarge

end PrimePower

namespace RotationExample

/-! ## Why the reference rank must be chosen after rotation

Take `q = 2`, `n = 5`, `k = 2` and exponents `(0,4)`. The multi-affine
matrix with rows `(Z₁,Z₀)` and `(1,Z₁)` has determinant `Z₁² - Z₀`.
With no rotation this becomes `X³² - X`. Rotation by one makes it zero
as a formal polynomial. -/

variable (K : Type*) [Field K]

def indices : Fin 2 → Fin 5 := ![0, 4]

def test : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  Matrix.of fun i j => if i = j then MvPolynomial.X 1 else if i = 0 then MvPolynomial.X 0 else 1

theorem affine (i j l : Fin 2) : ((test K) i j).degreeOf l ≤ 1 := by
  simp only [test, Matrix.of_apply]
  split_ifs <;> simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_one]
  all_goals first | decide | split_ifs <;> decide

private theorem det_map {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) K →+* R) :
    ((test K).map f).det = f (MvPolynomial.X 1) ^ 2 - f (MvPolynomial.X 0) := by
  rw [Matrix.det_fin_two]
  change f (MvPolynomial.X 1) * f (MvPolynomial.X 1) - f (MvPolynomial.X 0) * f 1 = _
  rw [map_one, mul_one, pow_two]

theorem det_zero_shift :
    (rotatedMatrix 2 indices 0 (test K)).det = X ^ 32 - X := by
  rw [rotatedMatrix, det_map, orbitPolynomial, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X', ← pow_mul]
  change (X : K[X]) ^ 32 - X ^ 1 = X ^ 32 - X
  rw [pow_one]

theorem det_one_shift :
    (rotatedMatrix 2 indices 1 (test K)).det = 0 := by
  rw [rotatedMatrix, det_map, orbitPolynomial, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X', ← pow_mul]
  exact sub_self _

private theorem rank_one {L : Type*} [Field L] (A : Matrix (Fin 2) (Fin 2) L)
    (h : A.det = 0) (h10 : A 1 0 = 1) : A.rank = 1 := by
  have hlow : 1 ≤ A.rank := by
    apply le_rank_of_minor A (fun _ => 1) (fun _ => 0)
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, h10]
    exact one_ne_zero
  have hhigh : A.rank < 2 := by
    by_contra! hge
    have hlin : LinearIndependent L A.col := by
      rw [linearIndependent_iff_card_le_finrank_span, Set.finrank,
        ← Matrix.rank_eq_finrank_span_cols, Fintype.card_fin]
      exact hge
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hlin)
    exact hu.ne_zero h
  omega

theorem generic_zero_shift : genericRank (rotatedMatrix 2 indices 0 (test K)) = 2 := by
  let f := algebraMap K[X] (FractionRing K[X])
  let A := rotatedMatrix 2 indices 0 (test K)
  have h : (f.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    have hdet : A.det ≠ 0 := (det_zero_shift K).symm ▸
      FiniteField.X_pow_card_sub_X_ne_zero K (p := 32) (by decide)
    exact (IsFractionRing.injective K[X] (FractionRing K[X])).ne hdet |>.trans_eq (map_zero f)
  exact (Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr h))).trans (Fintype.card_fin _)

theorem generic_one_shift : genericRank (rotatedMatrix 2 indices 1 (test K)) = 1 := by
  let f := algebraMap K[X] (FractionRing K[X])
  change (f.mapMatrix (rotatedMatrix 2 indices 1 (test K))).rank = 1
  apply rank_one
  · rw [← RingHom.map_det, det_one_shift, map_zero]
  · change f (orbitPolynomial 2 indices 1 1) = 1
    rw [map_one, map_one]

variable [Fintype K]

theorem point_rank (hK : Fintype.card K = 32) (x : K) :
    (orbitMatrix 2 indices (test K) x).rank = 1 := by
  apply rank_one
  · rw [orbitMatrix, det_map, MvPolynomial.eval_X, MvPolynomial.eval_X, ← pow_mul]
    change x ^ 32 - x ^ 1 = 0
    rw [← hK, FiniteField.pow_card, pow_one, sub_self]
  · change MvPolynomial.eval (fun j => x ^ (2 ^ (indices j).val)) 1 = 1
    exact map_one _

/-- The proposed numerical bound would fail with the rank of the unrotated
matrix, even for two distinct exponents and multi-affine entries. -/
theorem unrotated_fails (hK : Fintype.card K = 32) :
    (∀ i j l, ((test K) i j).degreeOf l ≤ 1) ∧
    (∀ j, (indices j + 1).val ≤ 5 - 5 ⌈/⌉ 2) ∧
    genericRank (rotatedMatrix 2 indices 0 (test K)) = 2 ∧
    genericRank (rotatedMatrix 2 indices 1 (test K)) = 1 ∧
    (∀ x : K, (orbitMatrix 2 indices (test K) x).rank = 1) ∧
    2 * 2 * 2 ^ (5 - 5 ⌈/⌉ 2) < (exceptions 2 indices 0 (test K)).card := by
  refine ⟨affine K, by decide, generic_zero_shift K, generic_one_shift K, point_rank K hK, ?_⟩
  have he : exceptions 2 indices 0 (test K) = Finset.univ := by
    ext x
    simp [exceptions, point_rank K hK, generic_zero_shift K]
  rw [he, Finset.card_univ, hK]
  decide

end RotationExample

/-! ## Dependency audit -/

#print axioms exists_rotation
#print axioms exists_rotation_mod
#print axioms natDegree_substitute
#print axioms natDegree_minor
#print axioms exists_rank_minor
#print axioms rank_map_le_of_injective
#print axioms exists_generic_minor
#print axioms exists_certificate
#print axioms undo_rotation
#print axioms reversePower_injective
#print axioms eval_rotatedMatrix
#print axioms natDegree_rotatedMatrix
#print axioms natDegree_rotated_minor
#print axioms orbit_minor_bound
#print axioms orbit_exception_bound
#print axioms exists_orbit_bound
#print axioms pow_rankDefect_dvd_det
#print axioms defect_le_rootMultiplicity
#print axioms sum_orbit_defect
#print axioms sum_totalDefect_le
#print axioms defect_tail_bound
#print axioms family_exception_bound
#print axioms outside_familyExceptions
#print axioms exists_two_full_orbits
#print axioms separating_weight_lower_bound
#print axioms polynomial_weight_collision
#print axioms totalDegree_le_of_multiaffine
#print axioms multiaffine_orbit_bound
#print axioms galoisField_collision
#print axioms RotationExample.unrotated_fails
#print axioms shiftInvariant_of_base
#print axioms length_le_defect_of_lt
#print axioms invariant_collision
#print axioms invariant_weight_lower_bound
#print axioms base_field_weight_lower_bound
#print axioms card_width_ge
#print axioms width_layer_card
#print axioms sum_width_bound
#print axioms sum_totalDefect_le_width
#print axioms width_tail_bound
#print axioms width_weight_lower_bound
#print axioms invariant_width_weight_lower_bound
#print axioms base_field_exponential_bound
#print axioms sum_orbit_defect_over
#print axioms sum_width_min
#print axioms SplitProbe.total_loss_le
#print axioms SplitProbe.sum_loss_reps
#print axioms SplitProbe.fixedRanks_of_base
#print axioms SplitProbe.loss_of_better_answer
#print axioms SplitProbe.exception_arbitrary
#print axioms SplitProbe.exception_ground
#print axioms Query.weaken
#print axioms SplitProbe.asQuery
#print axioms SplitProbe.asGroundQuery
#print axioms Strategy.success_bound
#print axioms Strategy.randomized_bound
#print axioms exists_orbit_inputs
#print axioms rank_blockDiagonal
#print axioms SplitProbe.block_rank
#print axioms RankTest.plain_covariant
#print axioms RankTest.plain_answer
#print axioms order_comparison
#print axioms many_orbit_inputs
#print axioms SplitProbe.mixedQuery
#print axioms SplitProbe.mixedGroundQuery
#print axioms mixed_arbitrary_lower
#print axioms mixed_ground_lower
#print axioms RankTree.plainAsk
#print axioms RankTree.arbitrary_lower
#print axioms RankTree.ground_lower
#print axioms root_of_irreducible
#print axioms full_orbit_label
#print axioms labels_injective
#print axioms irreducible_orbit_inputs
#print axioms irreducible_count
#print axioms rootsFor_label
#print axioms irreducible_arbitrary_lower
#print axioms irreducible_ground_lower

end PTG.OrbitBound
