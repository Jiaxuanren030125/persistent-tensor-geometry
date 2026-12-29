import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-!
# Fixed observations of matrix words

The detector guarantee from F116-01, Corollary 5.2, is an explicit hypothesis
on a fixed tuple. This file constructs the required scalar/variable DAG,
proves the block span identity, and gives the finite-dimensional cutoff for
the generated unital algebra. Words are read from left to right.
-/

set_option autoImplicit false

namespace PTG.FixedObservation

open scoped Kronecker
open Module

variable {K : Type*} [Field K] {r n d L m : ℕ}

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Word (r : ℕ) := List (Fin r)
abbrev Joint (K : Type*) (d n : ℕ) := Matrix (Fin d × Fin n) (Fin d × Fin n) K

/-- The empty word has value one. -/
def word {M : Type*} [Monoid M] (A : Fin r → M) : Word r → M
  | [] => 1
  | a :: w => A a * word A w

/-- Every ordered word of length at most the cutoff occurs exactly once. -/
def words (r : ℕ) : ℕ → Finset (Word r)
  | 0 => {[]}
  | k + 1 => insert [] ((Finset.univ ×ˢ words r k).image
      (fun p : Fin r × Word r => p.1 :: p.2))

@[simp] theorem mem_words (w : Word r) (k : ℕ) : w ∈ words r k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words, Finset.mem_image, Prod.exists, ih]

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (f : Word r → M) (k : ℕ) :
    ∑ w ∈ words r (k + 1), f w =
      f [] + ∑ a : Fin r, ∑ w ∈ words r k, f (a :: w) := by
  rw [words, Finset.sum_insert (by simp), Finset.sum_image, Finset.sum_product]
  rintro ⟨i, u⟩ _ ⟨j, v⟩ _ h
  simpa using h

/-- All the Kronecker terms are combined before any blocks are read. -/
def observation (D : Fin r → Mat K d) (A : Fin r → Mat K n) (L : ℕ) : Joint K d n :=
  ∑ w ∈ words r L, word D w ⊗ₖ word A w

/-- Extract the actual n-by-n submatrix at a pair of detector indices. -/
def block (Z : Joint K d n) (i j : Fin d) : Mat K n :=
  Z.submatrix (fun s => (i, s)) (fun t => (j, t))

def blockSpan (Z : Joint K d n) : Submodule K (Mat K n) :=
  Submodule.span K (Set.range fun p : Fin d × Fin d => block Z p.1 p.2)

def wordSpan (A : Fin r → Mat K n) (L : ℕ) : Submodule K (Mat K n) :=
  Submodule.span K {X | ∃ w : Word r, w.length ≤ L ∧ word A w = X}

theorem word_mem (A : Fin r → Mat K n) (w : Word r) (hw : w.length ≤ L) :
    word A w ∈ wordSpan A L :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem block_observation (D : Fin r → Mat K d) (A : Fin r → Mat K n) (L : ℕ)
    (i j : Fin d) :
    block (observation D A L) i j = ∑ w ∈ words r L, word D w i j • word A w := by
  ext s t
  simp only [block, observation, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]

theorem blockSpan_le (D : Fin r → Mat K d) (A : Fin r → Mat K n) (L : ℕ) :
    blockSpan (observation D A L) ≤ wordSpan A L := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change block (observation D A L) i j ∈ wordSpan A L
  rw [block_observation]
  exact Submodule.sum_mem _ fun w hw =>
    Submodule.smul_mem _ _ (word_mem A w ((mem_words w L).mp hw))

/-- A single functional on all the blocks gives the entries of one matrix evaluation. -/
theorem dual_eval (D : Fin r → Mat K d) (A : Fin r → Mat K n) (L : ℕ)
    (φ : Dual K (Mat K n)) (i j : Fin d) :
    (∑ w ∈ words r L, φ (word A w) • word D w) i j =
      φ (block (observation D A L) i j) := by
  rw [block_observation, map_sum, Matrix.sum_apply]
  simp only [Matrix.smul_apply, map_smul, smul_eq_mul, mul_comm]

/-- The linear algebra step only needs detection on these scalar coefficients. -/
theorem blockSpan_eq_of_dual (D : Fin r → Mat K d) (A : Fin r → Mat K n) (L : ℕ)
    (detect : ∀ φ : Dual K (Mat K n),
      (∃ w : Word r, w.length ≤ L ∧ φ (word A w) ≠ 0) →
      (∑ w ∈ words r L, φ (word A w) • word D w) ≠ 0) :
    blockSpan (observation D A L) = wordSpan A L := by
  refine le_antisymm (blockSpan_le D A L) (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, hw, rfl⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  by_contra hx
  apply detect φ ⟨w, hw, hx⟩
  ext i j
  rw [dual_eval, Matrix.zero_apply]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _
    (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- A single linear pencil suffices to compute the observation without enumerating words. -/
theorem observation_eq_sum_powers (D : Fin r → Mat K d) (A : Fin r → Mat K n) (L : ℕ) :
    observation D A L =
      ∑ k ∈ Finset.range (L + 1), (∑ a : Fin r, D a ⊗ₖ A a) ^ k := by
  induction L with
  | zero => simp [observation, words, word]
  | succ L ih =>
    have recStep : observation D A (L + 1) =
        1 + (∑ a : Fin r, D a ⊗ₖ A a) * observation D A L := by
      unfold observation
      rw [sum_words_succ, Finset.sum_mul]
      simp only [word, Matrix.one_kronecker_one, Matrix.mul_kronecker_mul, Finset.mul_sum]
    rw [recStep, ih, Finset.sum_range_succ' _ (L + 1), pow_zero, add_comm, Finset.mul_sum]
    simp only [pow_succ']


/-! ## Stabilization of the word spaces -/

section Stabilization

variable (A : Fin r → Mat K n)

theorem wordSpan_mono {k l : ℕ} (h : k ≤ l) : wordSpan A k ≤ wordSpan A l := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  exact word_mem A w (hw.trans h)

theorem wordSpan_le_adjoin (k : ℕ) :
    wordSpan A k ≤ (Algebra.adjoin K (Set.range A)).toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, -, rfl⟩
  change word A w ∈ Algebra.adjoin K (Set.range A)
  induction w with
  | nil => exact (Algebra.adjoin K (Set.range A)).one_mem
  | cons a w ih =>
    exact (Algebra.adjoin K (Set.range A)).mul_mem (Algebra.subset_adjoin ⟨a, rfl⟩) ih

theorem prepend_mem {k : ℕ} (i : Fin r) {X : Mat K n} (hX : X ∈ wordSpan A k) :
    A i * X ∈ wordSpan A (k + 1) := by
  unfold wordSpan at hX
  induction hX using Submodule.span_induction with
  | mem X h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact word_mem A (i :: w) (Nat.succ_le_succ hw)
  | zero => simp
  | add X Y _ _ hX hY =>
    rw [mul_add]
    exact Submodule.add_mem _ hX hY
  | smul c X _ hX =>
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ hX

/-- A plateau forces invariance under left multiplication by every generator. -/
theorem wordSpan_eq_of_step {k : ℕ} (h : wordSpan A (k + 1) ≤ wordSpan A k) :
    wordSpan A k = (Algebra.adjoin K (Set.range A)).toSubmodule := by
  refine le_antisymm (wordSpan_le_adjoin A k) ((Algebra.adjoin_toSubmodule_le K).mpr ?_)
  intro X hX
  change X ∈ Submonoid.closure (Set.range A) at hX
  change X ∈ wordSpan A k
  induction hX using Submonoid.closure_induction_left with
  | one => exact word_mem A [] (Nat.zero_le k)
  | mul_left X hX Y _ ih =>
    obtain ⟨i, rfl⟩ := hX
    exact h (prepend_mem A i ih)

theorem wordSpan_growth (k : ℕ)
    (hne : wordSpan A k ≠ (Algebra.adjoin K (Set.range A)).toSubmodule) :
    k + 1 ≤ finrank K (wordSpan A k) := by
  induction k with
  | zero =>
    have hbot : (⊥ : Submodule K (Mat K n)) < wordSpan A 0 := by
      apply bot_lt_iff_ne_bot.mpr
      intro e
      have h1 : (1 : Mat K n) ∈ wordSpan A 0 := word_mem A [] le_rfl
      rw [e, Submodule.mem_bot] at h1
      letI := subsingleton_of_zero_eq_one h1.symm
      exact hne (Subsingleton.elim _ _)
    have h := Submodule.finrank_lt_finrank_of_lt hbot
    exact (Nat.zero_le _).trans_lt h
  | succ k ih =>
    have hprev : wordSpan A k ≠ (Algebra.adjoin K (Set.range A)).toSubmodule := by
      intro e
      apply hne
      refine le_antisymm (wordSpan_le_adjoin A _) ?_
      rw [← e]
      exact wordSpan_mono A (Nat.le_succ k)
    have hlt : wordSpan A k < wordSpan A (k + 1) :=
      lt_of_le_not_ge (wordSpan_mono A (Nat.le_succ k))
        (fun h => hprev (wordSpan_eq_of_step A h))
    exact Nat.succ_le_of_lt ((ih hprev).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))

/-- The dimension of the generated algebra itself suffices, counting the empty word. -/
theorem wordSpan_eq_adjoin_of_finrank
    (h : finrank K (Algebra.adjoin K (Set.range A)).toSubmodule ≤ L + 1) :
    wordSpan A L = (Algebra.adjoin K (Set.range A)).toSubmodule := by
  by_contra hne
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (wordSpan_le_adjoin A L) hne)
  exact (not_lt_of_ge h) ((wordSpan_growth A L hne).trans_lt hlt)

/-- In particular, the inclusive cutoff n² − 1 works, also in dimension zero. -/
theorem wordSpan_eq_adjoin (h : n ^ 2 ≤ L + 1) :
    wordSpan A L = (Algebra.adjoin K (Set.range A)).toSubmodule := by
  apply wordSpan_eq_adjoin_of_finrank A
  refine (Submodule.finrank_le _).trans ?_
  simpa only [Mat, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one, ← pow_two] using h

end Stabilization


/-! ## A scalar/variable path-program model for the upstream hypothesis

An outgoing edge has either a scalar label or a single variable. Different
edge indices may yield parallel edges. Strict height decrease certifies
acyclicity. The coefficient of a word is computed by grouping paths by
their first edge, with the empty path contributing one at the sink.
-/

structure Outgoing (K : Type*) (r : ℕ) (V : Type) where
  E : Type
  finite : Fintype E
  edge : E → (K ⊕ Fin r) × V

structure Program (K : Type*) (r : ℕ) (V : Type) where
  source : V
  sink : V
  height : V → ℕ
  out : V → Outgoing K r V
  decreases : ∀ (v : V) (e : (out v).E), height ((out v).edge e).2 < height v

/-- Prepending a scalar multiplies a coefficient. A variable consumes one letter. -/
def prefixCoeff : (K ⊕ Fin r) → (Word r → K) → Word r → K
  | .inl c, f, w => c * f w
  | .inr _, _, [] => 0
  | .inr a, f, b :: w => if b = a then f w else 0

namespace Program

variable {V : Type} [DecidableEq V] (P : Program K r V)

def step (v : V) (next : (P.out v).E → Word r → K) (w : Word r) : K :=
  if v = P.sink then if w = [] then 1 else 0
  else
    letI := (P.out v).finite
    ∑ e : (P.out v).E, prefixCoeff ((P.out v).edge e).1 (next e) w

def coeff (v : V) : Word r → K :=
  P.step v (fun e => coeff ((P.out v).edge e).2)
termination_by P.height v
decreasing_by exact P.decreases _ _

/-- Verify an explicit formula for every vertex by the DAG recurrence. -/
theorem verify (c : V → Word r → K)
    (rule : ∀ v, c v = P.step v (fun e => c ((P.out v).edge e).2))
    (v : V) : P.coeff v = c v := by
  induction v using (measure P.height).wf.induction with
  | h v ih =>
    rw [Program.coeff, rule v]
    apply congrArg (P.step v)
    funext e
    exact ih _ (P.decreases v e)

end Program

/-- The input from Corollary 5.2, over the chosen coefficient field.
The cutoff k must include the whole support of the program polynomial.
No tuple of input matrices or linear functional is a parameter here. -/
def PathHits (D : Fin r → Mat K d) (m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : Program K r V), Fintype.card V ≤ m →
    ∀ k : ℕ, (∀ w : Word r, k < w.length → P.coeff P.source w = 0) →
    (∃ w : Word r, P.coeff P.source w ≠ 0) →
    (∑ w ∈ words r k, P.coeff P.source w • word D w) ≠ 0

/-- Source, sink, n² states at each stage and r intermediate vertices per
state on stages that can still read a letter. -/
def budget (r n L : ℕ) : ℕ := 2 + ((L + 1) * n ^ 2 + L * (n ^ 2 * r))

namespace Encoding

inductive Vertex (r n L : ℕ)
  | source
  | sink
  | row (k : Fin (L + 1)) (i j : Fin n)
  | via (k : Fin L) (i j : Fin n) (a : Fin r)
  deriving DecidableEq

private def vertexEquiv (r n L : ℕ) : Vertex r n L ≃
    ((Unit ⊕ Unit) ⊕ (Fin (L + 1) × Fin n × Fin n) ⊕ (Fin L × Fin n × Fin n × Fin r)) where
  toFun
    | .source => .inl (.inl ())
    | .sink => .inl (.inr ())
    | .row k i j => .inr (.inl (k, i, j))
    | .via k i j a => .inr (.inr (k, i, j, a))
  invFun
    | .inl (.inl _) => .source
    | .inl (.inr _) => .sink
    | .inr (.inl (k, i, j)) => .row k i j
    | .inr (.inr (k, i, j, a)) => .via k i j a
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ((u | u) | (⟨k, i, j⟩ | ⟨k, i, j, a⟩)) <;> rfl

instance : Fintype (Vertex r n L) := Fintype.ofEquiv _ (vertexEquiv r n L).symm

theorem card_vertex (r n L : ℕ) : Fintype.card (Vertex r n L) = budget r n L := by
  rw [Fintype.card_congr (vertexEquiv r n L)]
  simp [budget, pow_two, mul_assoc]

def height : Vertex r n L → ℕ
  | .source => 2 * L + 2
  | .sink => 0
  | .row k _ _ => 2 * k.val + 1
  | .via k _ _ _ => 2 * k.val + 2

variable (A : Fin r → Mat K n) (φ : Dual K (Mat K n)) (L : ℕ)

/-- From row (i,j) one can stop or read a letter. The following scalar
edge updates j, preserving i to remember the starting row. -/
def outgoing : Vertex r n L → Outgoing K r (Vertex r n L)
  | .source => ⟨Fin n, inferInstance, fun i => (.inl 1, .row (Fin.last L) i i)⟩
  | .sink => ⟨Empty, inferInstance, Empty.elim⟩
  | .row ⟨0, _⟩ i j =>
      ⟨Unit, inferInstance, fun _ => (.inl (φ (Matrix.single i j 1)), .sink)⟩
  | .row ⟨k + 1, hk⟩ i j =>
      ⟨Option (Fin r), inferInstance, fun
        | none => (.inl (φ (Matrix.single i j 1)), .sink)
        | some a => (.inr a, .via ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i j a)⟩
  | .via k i j a =>
      ⟨Fin n, inferInstance, fun t => (.inl (A a j t), .row k.castSucc i t)⟩

def program : Program K r (Vertex r n L) where
  source := .source
  sink := .sink
  height := height
  out := outgoing A φ L
  decreases := by
    intro v e
    cases v with
    | source => simp [outgoing, height]
    | sink => exact Empty.elim e
    | row k i j =>
      rcases k with ⟨_ | k, hk⟩
      · exact Nat.zero_lt_succ _
      · change Option (Fin r) at e
        cases e <;> simp [outgoing, height]
        omega
    | via k i j a => simp [outgoing, height]


private theorem single_step (i j : Fin n) (X : Mat K n) :
    Matrix.single i j 1 * X = ∑ t : Fin n, X j t • Matrix.single i t 1 := by
  ext u v
  by_cases h : i = u
  · subst u
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_mul]
  · simp [Matrix.mul_apply, Matrix.sum_apply, h]

private theorem contract (i j : Fin n) (X Y : Mat K n) :
    φ (Matrix.single i j 1 * (X * Y)) =
      ∑ t : Fin n, X j t * φ (Matrix.single i t 1 * Y) := by
  rw [← mul_assoc, single_step, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul]

/-- At a row vertex the remaining word acts on the right of the matrix unit.
At a via vertex the letter has been read but the scalar edge is still pending. -/
def witness : Vertex r n L → Word r → K
  | .source, w => if w.length ≤ L then φ (word A w) else 0
  | .sink, w => if w = [] then 1 else 0
  | .row k i j, w =>
      if w.length ≤ k.val then φ (Matrix.single i j 1 * word A w) else 0
  | .via k i j a, w =>
      if w.length ≤ k.val then φ (Matrix.single i j 1 * (A a * word A w)) else 0

theorem witness_rule (v : Vertex r n L) :
    witness A φ L v = (program A φ L).step v
      (fun e => witness A φ L (((program A φ L).out v).edge e).2) := by
  funext w
  cases v with
  | source =>
    by_cases hw : w.length ≤ L
    · simp [Program.step, program, outgoing, witness, prefixCoeff, hw,
        ← map_sum, ← Finset.sum_mul, Matrix.sum_single_one]
    · simp [Program.step, program, outgoing, witness, prefixCoeff, hw]
  | sink => simp [Program.step, program, witness]
  | row k i j =>
    rcases k with ⟨_ | k, hk⟩
    · cases w <;>
        simp only [Program.step, program, outgoing, witness, Fintype.sum_unique,
          prefixCoeff, word] <;> simp
    · simp only [Program.step, program, outgoing, reduceCtorEq, ↓reduceIte]
      erw [Fintype.sum_option (α := Fin r)]
      cases w <;> simp [witness, prefixCoeff, word]
  | via k i j a =>
    by_cases hw : w.length ≤ k.val
    · simp [Program.step, program, outgoing, witness, prefixCoeff, hw, contract]
      rfl
    · simp [Program.step, program, outgoing, witness, prefixCoeff, hw]

/-- Exact coefficients, including the empty word and zero outside the cutoff. -/
theorem source_coeff (w : Word r) :
    (program A φ L).coeff (program A φ L).source w =
      if w.length ≤ L then φ (word A w) else 0 := by
  rw [Program.verify _ _ (witness_rule A φ L)]
  rfl

end Encoding


/-! ## One fixed detector works for every input family -/

/-- Apply the path-program hypothesis only after constructing an acyclic graph
with exactly the advertised vertex count and computing its full support. -/
theorem PathHits.detect {D : Fin r → Mat K d} (hit : PathHits D m)
    (hm : budget r n L ≤ m) (A : Fin r → Mat K n) (φ : Dual K (Mat K n))
    (hne : ∃ w : Word r, w.length ≤ L ∧ φ (word A w) ≠ 0) :
    (∑ w ∈ words r L, φ (word A w) • word D w) ≠ 0 := by
  let P := Encoding.program A φ L
  have hc (w : Word r) : P.coeff P.source w =
      if w.length ≤ L then φ (word A w) else 0 := Encoding.source_coeff A φ L w
  have heval : (∑ w ∈ words r L, P.coeff P.source w • word D w) =
      ∑ w ∈ words r L, φ (word A w) • word D w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hc, if_pos ((mem_words w L).mp hw)]
  rw [← heval]
  refine hit _ P ((Encoding.card_vertex r n L).le.trans hm) L ?_ ?_
  · intro w hw
    rw [hc, if_neg (not_le.mpr hw)]
  · obtain ⟨w, hw, h⟩ := hne
    exact ⟨w, by rw [hc, if_pos hw]; exact h⟩

/-- Main identity. The detector and its guarantee are fixed before A. -/
theorem PathHits.blocks_eq_words {D : Fin r → Mat K d} (hit : PathHits D m)
    (hm : budget r n L ≤ m) (A : Fin r → Mat K n) :
    blockSpan (observation D A L) = wordSpan A L :=
  blockSpan_eq_of_dual D A L (hit.detect hm A)

/-- The same blocks span the full unital algebra at any sufficient cutoff. -/
theorem PathHits.blocks_eq_adjoin {D : Fin r → Mat K d} (hit : PathHits D m)
    (hm : budget r n L ≤ m) (hL : n ^ 2 ≤ L + 1) (A : Fin r → Mat K n) :
    blockSpan (observation D A L) = (Algebra.adjoin K (Set.range A)).toSubmodule :=
  (hit.blocks_eq_words hm A).trans (wordSpan_eq_adjoin A hL)

/-- The requested n² cutoff, expressed directly using the one linear pencil. -/
theorem PathHits.powers_eq_adjoin {D : Fin r → Mat K d} (hit : PathHits D m)
    (hm : budget r n (n ^ 2) ≤ m) (A : Fin r → Mat K n) :
    blockSpan (∑ k ∈ Finset.range (n ^ 2 + 1), (∑ a : Fin r, D a ⊗ₖ A a) ^ k) =
      (Algebra.adjoin K (Set.range A)).toSubmodule := by
  rw [← observation_eq_sum_powers]
  exact hit.blocks_eq_adjoin hm (Nat.le_succ _) A


/-! ## Prime-field interface to F116-01, Corollary 5.2 -/

/-- The dimension given in the source, with r variables and m vertices. -/
def detectorDim (r m : ℕ) : ℕ :=
  let N := 1 + r * Nat.choose m 2
  let E := 1 + Nat.choose N 2 + r * (N - 1)
  N * E

/-- Interpret the same prime-field entries in any field of characteristic p. -/
def extendDetector (F : Type*) [Field F] {p : ℕ} [CharP F p]
    (D₀ : Fin r → Mat (ZMod p) d) : Fin r → Mat F d :=
  fun a => (D₀ a).map (ZMod.castHom (dvd_refl p) F)

/-- Explicit external input. Only existence and simultaneous detection are used.
There is no implementation or complexity assumption in this proposition. -/
def Corollary52.{u} : Prop :=
  ∀ p r m : ℕ, p.Prime → 0 < r → 0 < m →
    ∃ D₀ : Fin r → Mat (ZMod p) (detectorDim r m),
      ∀ (F : Type u) [Field F] [CharP F p], PathHits (extendDetector F D₀) m

theorem budget_mono {r' n' L' : ℕ} (hr : r' ≤ r) (hn : n' ≤ n) (hL : L' ≤ L) :
    budget r' n' L' ≤ budget r n L := by
  have hn2 := Nat.pow_le_pow_left hn 2
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul (Nat.succ_le_succ hL) hn2)
    (Nat.mul_le_mul hL (Nat.mul_le_mul hn2 hr))) _

/-- Choose D₀ once from p, r and upper bounds n, L. The same D₀ works
simultaneously for all extension fields, smaller sizes, cutoffs and input tuples. -/
theorem uniform_blocks.{u} (h52 : Corollary52.{u}) {p : ℕ} (hp : p.Prime)
    (hr : 0 < r) (n L : ℕ) :
    ∃ D₀ : Fin r → Mat (ZMod p) (detectorDim r (budget r n L)),
      ∀ (F : Type u) [Field F] [CharP F p],
      ∀ (s k : ℕ), s ≤ n → k ≤ L → ∀ A : Fin r → Mat F s,
        blockSpan (observation (extendDetector F D₀) A k) = wordSpan A k ∧
        (s ^ 2 ≤ k + 1 → blockSpan (observation (extendDetector F D₀) A k) =
          (Algebra.adjoin F (Set.range A)).toSubmodule) := by
  obtain ⟨D₀, hD⟩ := h52 p r (budget r n L) hp hr (by unfold budget; omega)
  refine ⟨D₀, ?_⟩
  intro F _ _ s k hs hk A
  have hm := budget_mono (le_refl r) hs hk
  exact ⟨(hD F).blocks_eq_words hm A, fun h => (hD F).blocks_eq_adjoin hm h A⟩

/-- At the requested cutoff n², a prime-field tuple independent of both
the extension field and the input generates the entire algebra by its blocks. -/
theorem uniform_adjoin.{u} (h52 : Corollary52.{u}) {p : ℕ} (hp : p.Prime)
    (hr : 0 < r) (n : ℕ) :
    ∃ D₀ : Fin r → Mat (ZMod p) (detectorDim r (budget r n (n ^ 2))),
      ∀ (F : Type u) [Field F] [CharP F p], ∀ A : Fin r → Mat F n,
        blockSpan (observation (extendDetector F D₀) A (n ^ 2)) =
          (Algebra.adjoin F (Set.range A)).toSubmodule := by
  obtain ⟨D₀, hD⟩ := uniform_blocks h52 hp hr n (n ^ 2)
  refine ⟨D₀, ?_⟩
  intro F _ _ A
  exact (hD F n (n ^ 2) le_rfl le_rfl A).2 (Nat.le_succ _)

end PTG.FixedObservation


/-! ## Public interface and kernel dependency audit -/
#print PTG.FixedObservation.PathHits
#print PTG.FixedObservation.Corollary52
#check PTG.FixedObservation.PathHits.blocks_eq_words
#check PTG.FixedObservation.PathHits.blocks_eq_adjoin
#check PTG.FixedObservation.uniform_blocks
#check PTG.FixedObservation.uniform_adjoin

#print axioms PTG.FixedObservation.observation_eq_sum_powers
#print axioms PTG.FixedObservation.wordSpan_eq_adjoin_of_finrank
#print axioms PTG.FixedObservation.wordSpan_eq_adjoin
#print axioms PTG.FixedObservation.Encoding.card_vertex
#print axioms PTG.FixedObservation.Encoding.source_coeff
#print axioms PTG.FixedObservation.PathHits.blocks_eq_words
#print axioms PTG.FixedObservation.PathHits.blocks_eq_adjoin
#print axioms PTG.FixedObservation.PathHits.powers_eq_adjoin
#print axioms PTG.FixedObservation.uniform_blocks
#print axioms PTG.FixedObservation.uniform_adjoin

