import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Idempotents
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Radical recovery by the power map on the commutator quotient

The quotient by the span of commutators is only a vector space.
Use cyclic additive maps and a central polynomial variable to prove additivity
of the p-th power there. No multiplication on this quotient is needed.
-/

set_option autoImplicit false

noncomputable section
open Module

namespace PTG08

variable {K A B M : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
  [AddCommGroup M] [Module K M]

section Cyclic

open Polynomial

/-- The derivative of a power, tested by a cyclic additive map.
The extra right factor makes the induction work in a noncommutative ring. -/
private lemma cyclic_derivative (L : A[X] →+ M) (cyc : ∀ a b, L (a*b) = L (b*a))
    (P : A[X]) (n m : ℕ) :
    L (derivative (P ^ (n+1)) * P^m) =
      (n+1) • L (derivative P * P^(n+m)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ P (n+1), derivative_mul, add_mul, map_add,
      mul_assoc, ← pow_succ', ih (m+1),
      mul_assoc (P^(n+1)), cyc (P^(n+1)), mul_assoc,
      ← pow_add, succ_nsmul _ (n+1)]
    rw [show n + (m+1) = n+1+m by omega, show m + (n+1) = n+1+m by omega]

/-- Extracting a coefficient preserves cyclicity after a cyclic linear map. -/
private lemma cyclic_coeff (T : A →ₗ[K] M) (cyc : ∀ a b, T (a*b) = T (b*a))
    (k : ℕ) (P Q : A[X]) :
    T ((P*Q).coeff k) = T ((Q*P).coeff k) := by
  rw [coeff_mul, coeff_mul, map_sum, map_sum]
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ij ↦ T (P.coeff ij.1 * Q.coeff ij.2))]
  exact Finset.sum_congr rfl fun ij _ ↦ cyc _ _

private lemma mixed_coeff (T : A →ₗ[K] M) (cyc : ∀ a b, T (a*b) = T (b*a))
    (P : A[X]) {p : ℕ} [CharP K p] {i : ℕ} (hi : 0 < i) (hip : i < p) :
    T ((P^p).coeff i) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let L : A[X] →+ M :=
    { toFun := fun f ↦ T (f.coeff k)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp }
  have hd := cyclic_derivative L (cyclic_coeff T cyc k) P (p-1) 0
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), pow_zero, mul_one,
    ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul] at hd
  change T ((derivative (P^p)).coeff k) = 0 at hd
  rw [coeff_derivative, ← Nat.cast_succ, ← Nat.cast_comm, ← nsmul_eq_mul,
    map_nsmul, ← Nat.cast_smul_eq_nsmul K] at hd
  have hn : (↑(k+1 : ℕ) : K) ≠ 0 := fun h ↦
    (Nat.not_dvd_of_pos_of_lt hi hip) ((CharP.cast_eq_zero_iff K p _).mp h)
  exact (smul_eq_zero.mp hd).resolve_left hn

/-- In characteristic p, a cyclic linear map kills every mixed term of a
p-th power, grouped by degree in the second summand. -/
theorem cyclic_add_pow (T : A →ₗ[K] M) (cyc : ∀ a b, T (a*b) = T (b*a))
    {p : ℕ} [CharP K p] (hp : 0 < p) (x y : A) :
    T ((x+y)^p) = T (x^p) + T (y^p) := by
  let P : A[X] := C x + C y * X
  have deg : P.natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simpa using (natDegree_X_le (R := A))))
  have low : (P^p).coeff 0 = x^p := by
    rw [← constantCoeff_apply, map_pow]
    simp [P]
  have high : (P^p).coeff p = y^p := by
    simpa [P, coeff_C, coeff_mul_X] using coeff_pow_of_natDegree_le (m := p) deg
  have ev : (P^p).eval 1 = (x+y)^p := by
    let e := eval₂RingHom' (RingHom.id A) 1 fun a ↦ Commute.one_right _
    change e (P^p) = _
    rw [map_pow]
    change (P.eval 1)^p = _
    simp [P]
  have le : (P^p).natDegree ≤ p := by simpa using natDegree_pow_le_of_le p deg
  rw [← ev, eval_eq_sum_range' (Nat.lt_succ_of_le le)]
  simp only [one_pow, mul_one, Finset.sum_range_succ, high]
  rw [map_add, map_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp) (by
    intro i hi hi0
    exact mixed_coeff T cyc P (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi)), low]

end Cyclic

/-- Linear span inside A. There is no ideal closure. -/
def comm (K A : Type*) [Field K] [Ring A] [Algebra K A] : Submodule K A :=
  Submodule.span K {z | ∃ x y : A, z = x*y - y*x}

theorem cyclic_mk (K : Type*) [Field K] [Algebra K A] (x y : A) :
    (comm K A).mkQ (x*y) = (comm K A).mkQ (y*x) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨x, y, rfl⟩)

theorem cyclic_pow_mul (T : A →ₗ[K] M) (cyc : ∀ a b, T (a*b) = T (b*a))
    (n : ℕ) (x y : A) : T ((x*y)^n) = T ((y*x)^n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, cyc, ← mul_assoc, ← pow_succ']

private theorem cyclic_pow_mem (K : Type*) [Field K] [Algebra K A] {n : ℕ}
    (h : ∀ x y : A, (comm K A).mkQ ((x+y)^n) =
                     (comm K A).mkQ (x^n) + (comm K A).mkQ (y^n))
    (hn : 0 < n) {z : A} (hz : z ∈ comm K A) :
    (comm K A).mkQ (z^n) = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    have e := h (x*y-y*x) (y*x)
    rw [sub_add_cancel, cyclic_pow_mul _ (cyclic_mk K) n x y] at e
    exact (add_right_cancel (e.symm.trans (zero_add _).symm))
  | zero => simp [zero_pow hn.ne']
  | add x y _ _ ih jh => rw [h, ih, jh, zero_add]
  | smul c x _ ih => rw [smul_pow, map_smul, ih, smul_zero]

private theorem cyclic_pow_congr (K : Type*) [Field K] [Algebra K A] {n : ℕ}
    (h : ∀ x y : A, (comm K A).mkQ ((x+y)^n) =
                     (comm K A).mkQ (x^n) + (comm K A).mkQ (y^n))
    (hn : 0 < n) {x y : A} (he : (comm K A).mkQ x = (comm K A).mkQ y) :
    (comm K A).mkQ (x^n) = (comm K A).mkQ (y^n) := by
  have e := h (x-y) y
  rw [sub_add_cancel, cyclic_pow_mem K h hn ((Submodule.Quotient.eq _).1 he), zero_add] at e
  exact e

theorem mk_add_pow_iter (K : Type*) [Field K] [Algebra K A]
    {p : ℕ} [CharP K p] (hp : 0 < p) (n : ℕ) (x y : A) :
    (comm K A).mkQ ((x+y)^(p^n)) =
      (comm K A).mkQ (x^(p^n)) + (comm K A).mkQ (y^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := cyclic_add_pow (comm K A).mkQ (cyclic_mk K) hp
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ← h]
    apply cyclic_pow_congr K h hp
    rw [ih, map_add]


theorem mk_add_pow_card (K : Type*) [Field K] [Fintype K] [Algebra K A] (x y : A) :
    (comm K A).mkQ ((x+y)^Fintype.card K) =
      (comm K A).mkQ (x^Fintype.card K) + (comm K A).mkQ (y^Fintype.card K) := by
  obtain ⟨n, hp, hq⟩ := FiniteField.card K (ringChar K)
  rw [hq]
  exact mk_add_pow_iter K hp.pos n x y

/-- The q-power endomorphism on the vector-space quotient by commutators. -/
def frob (K A : Type*) [Field K] [Fintype K] [Ring A] [Algebra K A] :
    Module.End K (A ⧸ comm K A) :=
  (comm K A).liftQ
    { toFun := fun x ↦ (comm K A).mkQ (x ^ Fintype.card K)
      map_add' := mk_add_pow_card K
      map_smul' := fun c x ↦ by simp [smul_pow, FiniteField.pow_card] }
    (fun _ hz ↦ LinearMap.mem_ker.mpr (cyclic_pow_mem K (mk_add_pow_card K)
        Fintype.card_pos hz))

theorem frob_mk (K : Type*) [Field K] [Fintype K] [Algebra K A] (x : A) :
    frob K A ((comm K A).mkQ x) = (comm K A).mkQ (x^Fintype.card K) := rfl

theorem frob_pow_mk (K : Type*) [Field K] [Fintype K] [Algebra K A] (a : ℕ) (x : A) :
    (frob K A ^ a) ((comm K A).mkQ x) = (comm K A).mkQ (x^(Fintype.card K ^ a)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih, frob_mk, pow_succ, pow_mul]


/-- A cyclic linear map vanishes on the full linear span of commutators. -/
theorem comm_le_ker (T : A →ₗ[K] M) (cyc : ∀ a b, T (a*b) = T (b*a)) :
    comm K A ≤ LinearMap.ker T := by
  apply Submodule.span_le.mpr
  rintro z ⟨a,b,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, cyc, sub_self]

theorem comm_map (f : A →ₐ[K] B) (hf : Function.Surjective f) :
    (comm K A).map f.toLinearMap = comm K B := by
  unfold comm
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨a,b,rfl⟩, rfl⟩
    exact ⟨f a, f b, by simp⟩
  · rintro ⟨a,b,rfl⟩
    obtain ⟨x,rfl⟩ := hf a
    obtain ⟨y,rfl⟩ := hf b
    exact ⟨_, ⟨x,y,rfl⟩, by simp⟩

section Matrices

open Matrix

variable {D ι : Type*} [Field D] [Algebra K D] [Fintype ι] [DecidableEq ι]

/-- A cyclic map on matrices factors through the ordinary D-valued trace.
There is no division by the block size. -/
theorem cyclic_matrix (T : Matrix ι ι D →ₗ[K] M)
    (cyc : ∀ a b, T (a*b) = T (b*a)) (o : ι) (X : Matrix ι ι D) :
    T X = T (single o o X.trace) := by
  have H : T = T ∘ₗ (singleLinearMap K o o ∘ₗ traceLinearMap ι K D) := by
    apply Matrix.ext_linearMap
    intro i j
    apply LinearMap.ext
    intro c
    simp only [LinearMap.comp_apply, singleLinearMap_apply, traceLinearMap_apply]
    have h := cyc (single i o c) (single o j 1)
    rw [single_mul_single_same, mul_one] at h
    by_cases e : j = i
    · subst j
      rw [single_mul_single_same, one_mul] at h
      rwa [trace_single_eq_same]
    · rw [single_mul_single_of_ne _ _ _ _ e] at h
      rwa [trace_single_eq_of_ne _ _ _ (Ne.symm e), single_zero]
  exact LinearMap.congr_fun H X

private lemma single_pow_pos (o : ι) (z : D) (n : ℕ) (hn : 0 < n) :
    (single o o z) ^ n = single o o (z^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (by omega), single_mul_single_same, ← pow_succ]

/-- q is the size of the base field K, not necessarily the size of D. -/
theorem trace_pow_base (K : Type*) [Field K] [Fintype K] [Algebra K D]
    (o : ι) (X : Matrix ι ι D) (a : ℕ) :
    (X^(Fintype.card K ^ a)).trace = X.trace ^ (Fintype.card K ^ a) := by
  have h0 := cyclic_matrix (K := K) (D := D) (ι := ι)
    (comm K (Matrix ι ι D)).mkQ (cyclic_mk K (A := Matrix ι ι D)) o X
  have h := congrArg (⇑(frob K (Matrix ι ι D) ^ a)) h0
  rw [frob_pow_mk, frob_pow_mk, single_pow_pos _ _ _ (pow_pos Fintype.card_pos a)] at h
  have ht : comm K (Matrix ι ι D) ≤ LinearMap.ker (traceLinearMap ι K D) :=
    comm_le_ker (A := Matrix ι ι D) (traceLinearMap ι K D) (fun a b ↦ trace_mul_comm a b)
  have e := ht ((Submodule.Quotient.eq (comm K (Matrix ι ι D))).mp h)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, traceLinearMap_apply, traceLinearMap_apply,
    trace_single_eq_same] at e
  exact e

end Matrices


/-- Matrix factors, with one coefficient field and one size per factor. -/
abbrev Blocks {I : Type*} (D : I → Type*) (d : I → ℕ) :=
  (i : I) → Matrix (Fin (d i)) (Fin (d i)) (D i)

section Product

variable {I : Type*} [Fintype I] {D : I → Type*} {d : I → ℕ}
  [∀ i, Field (D i)] [∀ i, Algebra K (D i)] [∀ i, NeZero (d i)]

/-- The trace coordinates are taken in the different fields D i. -/
theorem mem_comm_blocks (K : Type*) [Field K] [∀ i, Algebra K (D i)] (x : Blocks D d) :
    x ∈ comm K (Blocks D d) ↔ ∀ i, (x i).trace = 0 := by
  classical
  constructor
  · intro hx i
    let T : Blocks D d →ₗ[K] D i :=
      Matrix.traceLinearMap _ K (D i) ∘ₗ
        LinearMap.proj (φ := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) (D j)) i
    have ht : ∀ u v, T (u*v) = T (v*u) := fun u v ↦ Matrix.trace_mul_comm (u i) (v i)
    exact LinearMap.mem_ker.mp (comm_le_ker T ht hx)
  · intro h
    let Q := (comm K (Blocks D d)).mkQ
    suffices Q x = 0 from (Submodule.Quotient.mk_eq_zero _).mp this
    rw [← Finset.univ_sum_single x, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    let T := Q ∘ₗ LinearMap.single K
      (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) (D j)) i
    have ht : ∀ u v, T (u*v) = T (v*u) := by
      intro u v
      simp only [T, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_mul]
      exact cyclic_mk K (A := Blocks D d) _ _
    change T (x i) = 0
    rw [cyclic_matrix T ht 0, h i, Matrix.single_zero, map_zero]

/-- Frobenius detects the zero commutator class already at every iterate
on the semisimple algebra. -/
theorem pow_mem_comm_blocks (K : Type*) [Field K] [Fintype K] [∀ i, Algebra K (D i)]
    (x : Blocks D d) (a : ℕ) :
    x^(Fintype.card K ^ a) ∈ comm K (Blocks D d) ↔ x ∈ comm K (Blocks D d) := by
  rw [mem_comm_blocks, mem_comm_blocks]
  apply forall_congr'
  intro i
  rw [Pi.pow_apply, trace_pow_base K 0 (x i) a, pow_eq_zero_iff (pow_pos Fintype.card_pos a).ne']

/-- The product of the ordinary trace pairings has zero left radical. -/
theorem blocks_pairing (K : Type*) [Field K] [∀ i, Algebra K (D i)] (x : Blocks D d) :
    (∀ y : Blocks D d, x*y ∈ comm K (Blocks D d)) ↔ x = 0 := by
  classical
  constructor
  · intro h
    funext i
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro y
    have e := (mem_comm_blocks K _).mp (h (Pi.single i y)) i
    simpa using e
  · rintro rfl y
    rw [zero_mul]
    exact Submodule.zero_mem _

end Product


theorem mem_comm_equiv (e : A ≃ₐ[K] B) (x : A) :
    e x ∈ comm K B ↔ x ∈ comm K A := by
  rw [← comm_map e.toAlgHom e.surjective, Submodule.mem_map]
  exact ⟨fun ⟨y,hy,h⟩ ↦ e.injective h ▸ hy, fun hx ↦ ⟨x,hx,rfl⟩⟩

universe u

/-- Over a finite base field the finite division algebras in Wedderburn–Artin
are fields. Their K-dimensions need not be one. -/
theorem finite_wedderburn (K : Type*) (B : Type u) [Field K] [Fintype K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] [IsSemisimpleRing B] :
    ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, Field (D i))
      (_ : ∀ i, Algebra K (D i)) (_ : ∀ i, FiniteDimensional K (D i)), (∀ i, NeZero (d i)) ∧
      Nonempty (B ≃ₐ[K] Blocks D d) := by
  obtain ⟨n,D,d,hdiv,halg,hfin,hd,⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K B
  letI hD : ∀ i, Finite (D i) := fun i ↦ Module.finite_of_finite K
  letI hF : ∀ i, Field (D i) := fun i ↦ littleWedderburn (D i)
  exact ⟨n,D,d,hF,halg,hfin,hd,⟨e⟩⟩

/-- Both separation properties without an assumed Wedderburn decomposition. -/
theorem semisimple_tests (K B : Type*) [Field K] [Fintype K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] [IsSemisimpleRing B] :
    (∀ x : B, ∀ a : ℕ, x^(Fintype.card K ^ a) ∈ comm K B ↔ x ∈ comm K B) ∧
    (∀ x : B, (∀ y : B, x*y ∈ comm K B) ↔ x = 0) := by
  obtain ⟨n,D,d,hfield,halg,hfin,hd,⟨e⟩⟩ := finite_wedderburn K B
  constructor
  · intro x a
    rw [← mem_comm_equiv e, ← mem_comm_equiv e x, map_pow]
    exact pow_mem_comm_blocks K (D := D) (d := d) (e x) a
  · intro x
    constructor
    · intro hx
      apply e.injective
      rw [map_zero]
      apply (blocks_pairing K (D := D) (d := d) (e x)).mp
      intro z
      obtain ⟨y,rfl⟩ := e.surjective z
      rw [← map_mul]
      exact (mem_comm_equiv e _).mpr (hx y)
    · rintro rfl y
      rw [zero_mul]
      exact Submodule.zero_mem _

/-- The actual quotient by the Jacobson radical. -/
abbrev red (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    A →ₐ[K] A ⧸ Ring.jacobson A :=
  Ideal.Quotient.mkₐ K (Ring.jacobson A)

/-- The Jacobson radical viewed as a K-subspace. -/
def rad (K A : Type*) [Field K] [Ring A] [Algebra K A] : Submodule K A :=
  LinearMap.ker (red K A).toLinearMap

theorem red_onto (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Function.Surjective (red K A) := Ideal.Quotient.mk_surjective

theorem mem_rad (K : Type*) [Field K] [Algebra K A] (x : A) :
    x ∈ rad K A ↔ x ∈ Ring.jacobson A := Ideal.Quotient.eq_zero_iff_mem

theorem mem_rad_comm (K : Type*) [Field K] [Algebra K A] (x : A) :
    x ∈ rad K A ⊔ comm K A ↔ red K A x ∈ comm K (A ⧸ Ring.jacobson A) := by
  rw [← comm_map (red K A) (red_onto K A), sup_comm]
  change x ∈ comm K A ⊔ rad K A ↔ x ∈ Submodule.comap (red K A).toLinearMap
    ((comm K A).map (red K A).toLinearMap)
  rw [Submodule.comap_map_eq]
  rfl

private lemma nilpotent_end_bound [FiniteDimensional K M] {n : ℕ}
    (hn : finrank K M ≤ n) (T : Module.End K M) (ht : IsNilpotent T) : T^n = 0 := by
  obtain ⟨m,hm⟩ := ht
  apply LinearMap.ker_eq_top.mp
  rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hn]
  apply top_unique
  have base := Module.End.ker_pow_le_ker_pow_finrank T m
  rwa [hm, LinearMap.ker_zero] at base

/-- The exponent bound uses the regular representation and stabilization of kernels. -/
theorem rad_pow_zero [FiniteDimensional K A] {n : ℕ}
    (hn : finrank K A ≤ n) {x : A} (hx : x ∈ Ring.jacobson A) : x^n = 0 := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨m,hm⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have h := Ideal.pow_mem_pow hx m
  rw [hm] at h
  have hx0 : x^m = 0 := h
  let T := Algebra.lmul K A
  have hm0 : T x ^ m = 0 := by rw [← map_pow, hx0, map_zero]
  apply Algebra.lmul_injective (R := K)
  rw [map_zero, map_pow]
  exact nilpotent_end_bound hn (T x) ⟨m,hm0⟩

/-- A sharper exponent bound from any jointly faithful family. In a quiver
endomorphism algebra the vertex evaluations give such a family. -/
theorem rad_pow_zero_family [FiniteDimensional K A] {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (ρ : ∀ i, A →ₐ[K] Module.End K (V i))
    (hρ : Function.Injective (fun x : A ↦ fun i ↦ ρ i x))
    {n : ℕ} (hn : ∀ i, finrank K (V i) ≤ n) {x : A} (hx : x ∈ Ring.jacobson A) : x^n = 0 := by
  apply hρ
  funext i
  change ρ i (x^n) = ρ i 0
  rw [map_pow,map_zero]
  apply nilpotent_end_bound (hn i)
  exact ⟨finrank K A, by rw [← map_pow, rad_pow_zero (K := K) le_rfl hx, map_zero]⟩

theorem reduced_tests (K A : Type*) [Field K] [Fintype K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    (∀ x : A ⧸ Ring.jacobson A, ∀ a : ℕ,
      x^(Fintype.card K ^ a) ∈ comm K _ ↔ x ∈ comm K _) ∧
    (∀ x : A ⧸ Ring.jacobson A, (∀ y, x*y ∈ comm K _) ↔ x = 0) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI : FiniteDimensional K (A ⧸ Ring.jacobson A) :=
    FiniteDimensional.of_surjective (red K A).toLinearMap (red_onto K A)
  exact semisimple_tests K _

/-- Existence of the coordinates used in the multiplicity formulas. -/
theorem exists_blocks (K : Type*) (A : Type u) [Field K] [Fintype K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, Field (D i))
      (_ : ∀ i, Algebra K (D i)) (_ : ∀ i, FiniteDimensional K (D i)), (∀ i, NeZero (d i)) ∧
      Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks D d) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI : FiniteDimensional K (A ⧸ Ring.jacobson A) :=
    FiniteDimensional.of_surjective (red K A).toLinearMap (red_onto K A)
  exact finite_wedderburn K (A ⧸ Ring.jacobson A)


section Criterion

variable [Fintype K] [FiniteDimensional K A]

/-- On A the preimage of the iterated kernel is J + C. -/
theorem preimage_kernel_of_kill {a : ℕ}
    (hj0 : ∀ j ∈ Ring.jacobson A, j^(Fintype.card K ^ a) = 0) (x : A) :
    (frob K A ^ a) ((comm K A).mkQ x) = 0 ↔ x ∈ rad K A ⊔ comm K A := by
  constructor
  · intro hx
    rw [frob_pow_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [mem_rad_comm, ← (reduced_tests K A).1 _ a, ← map_pow,
      ← comm_map (red K A) (red_onto K A)]
    exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
  · intro hx
    obtain ⟨j,hj,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
    have hc0 : (comm K A).mkQ c = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hc
    rw [map_add, hc0, add_zero, frob_pow_mk, hj0 j ((mem_rad K j).mp hj), map_zero]

theorem preimage_kernel {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a) (x : A) :
    (frob K A ^ a) ((comm K A).mkQ x) = 0 ↔ x ∈ rad K A ⊔ comm K A :=
  preimage_kernel_of_kill (fun _ hx ↦ rad_pow_zero ha hx) x

/-- The exact kernel *in* the commutator quotient equals the image of J. -/
theorem kernel_frob_pow {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a) :
    LinearMap.ker (frob K A ^ a) = (rad K A).map (comm K A).mkQ := by
  ext z
  obtain ⟨x,rfl⟩ := (comm K A).mkQ_surjective z
  rw [LinearMap.mem_ker, preimage_kernel ha, ← Submodule.mem_comap,
    Submodule.comap_map_eq, Submodule.ker_mkQ]

/-- Universal right multipliers detect precisely the Jacobson radical. -/
theorem radical_pairing (K : Type*) [Field K] [Fintype K] [Algebra K A]
    [FiniteDimensional K A] (x : A) :
    x ∈ Ring.jacobson A ↔ ∀ y : A, x*y ∈ rad K A ⊔ comm K A := by
  rw [← mem_rad K, rad, LinearMap.mem_ker]
  change red K A x = 0 ↔ _
  rw [← (reduced_tests K A).2]
  simp_rw [show LinearMap.ker (red K A).toLinearMap = rad K A from rfl, mem_rad_comm,
    map_mul]
  exact (red_onto K A).forall

/-- Basis-free radical criterion for every finite-dimensional finite-field algebra. -/
theorem radical_criterion {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a) (x : A) :
    x ∈ Ring.jacobson A ↔
      ∀ y : A, (frob K A ^ a) ((comm K A).mkQ (x*y)) = 0 := by
  rw [radical_pairing K]
  exact forall_congr' fun y ↦ (preimage_kernel ha (x*y)).symm

theorem radical_criterion_pow {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a) (x : A) :
    x ∈ Ring.jacobson A ↔
      ∀ y : A, (x*y)^(Fintype.card K ^ a) ∈ comm K A := by
  simp_rw [radical_criterion ha, frob_pow_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The ambient bound in the rank construction, with only injectivity required. -/
theorem radical_criterion_ambient {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (i : A →ₗ[K] W) (hi : Function.Injective i)
    {a : ℕ} (ha : finrank K W ≤ Fintype.card K ^ a) (x : A) :
    x ∈ Ring.jacobson A ↔
      ∀ y : A, (frob K A ^ a) ((comm K A).mkQ (x*y)) = 0 :=
  radical_criterion ((LinearMap.finrank_le_finrank_of_injective hi).trans ha) x

end Criterion


/-! ## Dimensions of corners -/

/-- e A f as a K-subspace of A. -/
def corner (K : Type*) [Field K] [Algebra K A] (e f : A) : Submodule K A :=
  LinearMap.range (LinearMap.mulLeftRight K (e,f))

theorem mem_corner (e f x : A) :
    x ∈ corner K e f ↔ ∃ y : A, e*y*f = x := Iff.rfl

theorem corner_map (g : A →ₐ[K] B) (hg : Function.Surjective g) (e f : A) :
    (corner K e f).map g.toLinearMap = corner K (g e) (g f) := by
  ext x
  rw [Submodule.mem_map,mem_corner]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,rfl⟩ := (mem_corner _ _ _).mp hz
    exact ⟨g y, by simp⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := hg z
    exact ⟨e*y*f, (mem_corner _ _ _).mpr ⟨y,rfl⟩, by simp⟩

theorem corner_dim_equiv (g : A ≃ₐ[K] B) (e f : A) :
    finrank K (corner K e f) = finrank K (corner K (g e) (g f)) := by
  exact (g.toLinearEquiv.submoduleMap (corner K e f)).finrank_eq.trans
    (congrArg (fun p : Submodule K B ↦ finrank K p) (corner_map g.toAlgHom g.surjective e f))

/-- A quotient corner dimension uses two dimensions inside A. -/
theorem corner_dim_reduction (K : Type*) [Field K] [Algebra K A]
    [FiniteDimensional K A] (e f : A) :
    finrank K (corner K (red K A e) (red K A f)) +
      finrank K (corner K e f ⊓ rad K A : Submodule K A) = finrank K (corner K e f) := by
  let g := (red K A).toLinearMap
  let p := corner K e f
  have h := (g.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq p,
    LinearMap.ker_domRestrict, Submodule.map_comap_subtype] at h
  rw [← corner_map (red K A) (red_onto K A)]
  exact h

section Endomorphisms

variable {D V : Type*} [Field D] [AddCommGroup V] [Module D V]

/-- Extend a map between the images of two projections by first projecting
to its domain and then including its codomain. -/
def extend (p q : Module.End D V) :
    (LinearMap.range q →ₗ[D] LinearMap.range p) →ₗ[D] Module.End D V where
  toFun t := p.range.subtype ∘ₗ t ∘ₗ q.rangeRestrict
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private lemma project_range {p : Module.End D V} (hp : IsIdempotentElem p)
    (x : LinearMap.range p) : p.rangeRestrict x = x :=
  Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff hp).mp x.property)

private lemma extend_injective (p q : Module.End D V) :
    Function.Injective (extend p q) := by
  intro t u h
  apply LinearMap.ext
  intro x
  obtain ⟨v,hv⟩ := x.property
  have he : q.rangeRestrict v = x := Subtype.ext hv
  rw [← he]
  exact Subtype.ext (LinearMap.congr_fun h v)

private lemma range_extend {p q : Module.End D V} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    LinearMap.range (extend p q) = corner D p q := by
  ext X
  rw [LinearMap.mem_range, mem_corner]
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨extend p q t, ?_⟩
    apply LinearMap.ext
    intro v
    change (p.rangeRestrict (t (q.rangeRestrict (q.rangeRestrict v))) : V) =
      (t (q.rangeRestrict v) : V)
    rw [project_range hq, project_range hp]
  · rintro ⟨X,rfl⟩
    exact ⟨p.rangeRestrict ∘ₗ X ∘ₗ q.range.subtype, rfl⟩

theorem corner_dim_end [FiniteDimensional D V] {p q : Module.End D V}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    finrank D (corner D p q) = finrank D p.range * finrank D q.range := by
  rw [← range_extend hp hq, LinearMap.finrank_range_of_inj (extend_injective p q),
    Module.finrank_linearMap D D, Nat.mul_comm]

end Endomorphisms

section MatrixCorner

variable {D ι : Type*} [Field D] [Fintype ι] [DecidableEq ι]

/-- The two corner factors may have rank zero. -/
theorem corner_dim_matrix {p q : Matrix ι ι D} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    finrank D (corner D p q) = p.rank * q.rank := by
  rw [corner_dim_equiv Matrix.toLinAlgEquiv',
    corner_dim_end (hp.map Matrix.toLinAlgEquiv') (hq.map Matrix.toLinAlgEquiv')]
  rfl

/-- The weight is the field extension degree. -/
theorem corner_dim_block (K : Type*) [Field K] [Algebra K D]
    {p q : Matrix ι ι D} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    finrank K (corner K p q) = finrank K D * (p.rank * q.rank) := by
  rw [← corner_dim_matrix hp hq, Module.finrank_mul_finrank]
  rfl

end MatrixCorner


section ProductCorner

variable {I : Type*} {S : I → Type*} [∀ i, Ring (S i)] [∀ i, Algebra K (S i)]

private lemma mem_corner_pi (e f x : ∀ i, S i) :
    x ∈ corner K e f ↔ ∀ i, x i ∈ corner K (e i) (f i) := by
  simp only [mem_corner]
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨y i,rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y,funext hy⟩

private def cornerPiEquiv (K : Type*) [Field K] [∀ i, Algebra K (S i)] (e f : ∀ i, S i) :
    (corner K e f) ≃ₗ[K] ((i : I) → corner K (e i) (f i)) where
  toFun x i := ⟨x.val i, (mem_corner_pi e f x.val).mp x.property i⟩
  invFun y := ⟨fun i ↦ (y i).val, (mem_corner_pi e f _).mpr (fun i ↦ (y i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem corner_dim_pi (K : Type*) [Field K] [∀ i, Algebra K (S i)] [Fintype I]
    [∀ i, FiniteDimensional K (S i)] (e f : ∀ i, S i) :
    finrank K (corner K e f) = ∑ i, finrank K (corner K (e i) (f i)) := by
  rw [(cornerPiEquiv K e f).finrank_eq, Module.finrank_pi_fintype]

end ProductCorner

/-- All three dimensions are computed over the base field and the final
subtraction is in the integers. -/
def delta (K : Type*) [Field K] [Algebra K A] (e f : A) : ℤ :=
  (finrank K (corner K e e) : ℤ) + finrank K (corner K f f) -
    2 * finrank K (corner K e f)

theorem delta_equiv (g : A ≃ₐ[K] B) (e f : A) :
    delta K e f = delta K (g e) (g f) := by
  unfold delta
  rw [corner_dim_equiv g e e, corner_dim_equiv g f f, corner_dim_equiv g e f]

section Multiplicities

variable {I : Type*} [Fintype I] {D : I → Type*} {d : I → ℕ}
  [∀ i, Field (D i)]

omit [Fintype I] in
private lemma idem_apply {S : I → Type*} [∀ i, Ring (S i)] {e : ∀ i, S i}
    (he : IsIdempotentElem e) (i : I) : IsIdempotentElem (e i) :=
  congrFun he i

/-- Each multiplicity is the rank of the idempotent in the corresponding simple block. -/
theorem corner_dim_blocks (K : Type*) [Field K] [∀ i, Algebra K (D i)]
    [∀ i, FiniteDimensional K (D i)] {e f : Blocks D d}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    finrank K (corner K e f) = ∑ i, finrank K (D i) * ((e i).rank * (f i).rank) := by
  rw [corner_dim_pi K]
  exact Finset.sum_congr rfl fun i _ ↦ corner_dim_block K (idem_apply he i) (idem_apply hf i)

/-- Exact integer sum of squares, including the division-field weights. -/
theorem delta_blocks (K : Type*) [Field K] [∀ i, Algebra K (D i)]
    [∀ i, FiniteDimensional K (D i)] {e f : Blocks D d}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    delta K e f = ∑ i, (finrank K (D i) : ℤ) * ((e i).rank - ((f i).rank : ℤ))^2 := by
  rw [delta, corner_dim_blocks K he he, corner_dim_blocks K hf hf, corner_dim_blocks K he hf]
  push_cast
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem delta_blocks_zero (K : Type*) [Field K] [∀ i, Algebra K (D i)]
    [∀ i, FiniteDimensional K (D i)] {e f : Blocks D d}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    delta K e f = 0 ↔ ∀ i, (e i).rank = (f i).rank := by
  rw [delta_blocks K he hf, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _))]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro i
  have hw : finrank K (D i) ≠ 0 := Module.finrank_pos.ne'
  simp [mul_eq_zero, hw, sub_eq_zero]

end Multiplicities


/-! ## Equivalence of idempotents and lifting through the radical -/

/-- For idempotents these are the usual equations for isomorphic summands. -/
def Matched {R : Type*} [Mul R] (e f : R) : Prop := ∃ a b : R, a*b = e ∧ b*a = f

theorem Matched.map {R S : Type*} [Mul R] [Mul S] {F : Type*} [FunLike F R S]
    [MulHomClass F R S] (g : F) {e f : R} (h : Matched e f) : Matched (g e) (g f) := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨g a, g b, by rw [← map_mul,ha], by rw [← map_mul,hb]⟩

theorem matched_equiv (g : A ≃ₐ[K] B) (e f : A) :
    Matched (g e) (g f) ↔ Matched e f := by
  refine ⟨fun h ↦ ?_, Matched.map g⟩
  simpa using Matched.map g.symm h

section MatchedEnd

variable {D V : Type*} [Field D] [AddCommGroup V] [Module D V]

private lemma finrank_le_match [FiniteDimensional D V] {p q a b : Module.End D V}
    (hp : IsIdempotentElem p) (ha : a*b = p) (hb : b*a = q) :
    finrank D p.range ≤ finrank D q.range := by
  let g := q.rangeRestrict ∘ₗ b ∘ₗ p.range.subtype
  have h (x : p.range) : a (g x) = (x : V) := by
    have hx := (LinearMap.IsIdempotentElem.mem_range_iff hp).mp x.property
    change a (q (b (x : V))) = (x : V)
    rw [← Module.End.mul_apply, ← hb, ← mul_assoc, ha, Module.End.mul_apply,
      ← Module.End.mul_apply a b, ha, hx, hx]
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro x y hxy
  exact Subtype.ext ((h x).symm.trans ((congrArg (fun z : q.range ↦ a z) hxy).trans (h y)))

private lemma extend_inverse {p q : Module.End D V} (hq : IsIdempotentElem q)
    (t : q.range ≃ₗ[D] p.range) :
    extend p q t.toLinearMap * extend q p t.symm.toLinearMap = p := by
  apply LinearMap.ext
  intro v
  change (t (q.rangeRestrict (t.symm (p.rangeRestrict v))) : V) = p v
  rw [project_range hq, t.apply_symm_apply]
  rfl

theorem matched_end_iff [FiniteDimensional D V] {p q : Module.End D V}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    Matched p q ↔ finrank D p.range = finrank D q.range := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    exact le_antisymm (finrank_le_match hp ha hb) (finrank_le_match hq hb ha)
  · intro h
    let t := LinearEquiv.ofFinrankEq _ _ h.symm
    exact ⟨_, _, extend_inverse hq t, extend_inverse hp t.symm⟩

end MatchedEnd

theorem matched_matrix_iff {D ι : Type*} [Field D] [Fintype ι] [DecidableEq ι]
    {e f : Matrix ι ι D} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Matched e f ↔ e.rank = f.rank := by
  rw [← matched_equiv Matrix.toLinAlgEquiv',
    matched_end_iff (he.map Matrix.toLinAlgEquiv') (hf.map Matrix.toLinAlgEquiv')]
  rfl

theorem matched_pi {I : Type*} {S : I → Type*} [∀ i, Ring (S i)] (e f : ∀ i, S i) :
    Matched e f ↔ ∀ i, Matched (e i) (f i) := by
  constructor
  · rintro ⟨a,b,ha,hb⟩ i
    exact ⟨a i,b i,congrFun ha i,congrFun hb i⟩
  · intro h
    unfold Matched at h
    choose a b hab hba using h
    exact ⟨a,b,funext hab,funext hba⟩

/-- No structural premises beyond finite-dimensionality and semisimplicity. -/
theorem semisimple_delta_zero (K : Type*) [Field K] [Fintype K]
    [Algebra K A] [FiniteDimensional K A] [IsSemisimpleRing A]
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    delta K e f = 0 ↔ Matched e f := by
  obtain ⟨n,D,d,hfield,halg,hfin,hd,⟨g⟩⟩ := finite_wedderburn K A
  rw [delta_equiv g, ← matched_equiv g, matched_pi]
  rw [delta_blocks_zero K (D := D) (d := d) (he.map g) (hf.map g)]
  exact forall_congr' fun i ↦
    (matched_matrix_iff (idem_apply (he.map g) i) (idem_apply (hf.map g) i)).symm


private lemma cut_products {e f a b : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (ha : a*b = e) (hb : b*a = f) :
    (e*a*f)*b = e ∧ b*(e*a*f) = f := by
  constructor
  · calc
      (e*a*f)*b = e*(a*b)*(a*b) := by rw [← hb]; simp only [mul_assoc]
      _ = e := by rw [ha,he.eq,he.eq]
  · calc
      b*(e*a*f) = (b*a)*(b*a)*f := by rw [← ha]; simp only [mul_assoc]
      _ = f := by rw [hb,hf.eq,hf.eq]

/-- Correct both approximate inverses. Only the two errors must be nilpotent. -/
private lemma correct_inverses {e f u v : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hu : e*u = u) (hu' : u*f = u)
    (hr : IsNilpotent (e-u*v)) (hl : IsNilpotent (f-v*u)) : Matched e f := by
  obtain ⟨r,hr'⟩ := hr.isUnit_one_sub.exists_right_inv
  obtain ⟨l,hl'⟩ := hl.isUnit_one_sub.exists_left_inv
  have hab : u * (v*r) = e := by
    have h := congrArg (e * ·) hr'
    rwa [← mul_assoc, mul_sub, mul_one, mul_sub, he.eq, ← mul_assoc e u, hu,
      sub_sub_cancel, mul_assoc] at h
  have hba : (l*v) * u = f := by
    have h := congrArg (· * f) hl'
    rwa [mul_assoc, sub_mul, one_mul, sub_mul, hf.eq, mul_assoc v u, hu',
      sub_sub_cancel, ← mul_assoc] at h
  refine ⟨u,(l*v)*e,?_,by rw [mul_assoc,hu,hba]⟩
  calc
    u*((l*v)*e) = u*((l*v)*(u*(v*r))) := by rw [hab]
    _ = e := by rw [← mul_assoc (l*v), hba, ← mul_assoc, hu', hab]

/-- Equivalence of two *given* idempotents lifts through a surjection with nil kernel. -/
theorem matched_lift (g : A →ₐ[K] B) (hg : Function.Surjective g)
    (hn : ∀ z : A, g z = 0 → IsNilpotent z)
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Matched (g e) (g f) ↔ Matched e f := by
  refine ⟨?_,Matched.map g⟩
  rintro ⟨a,b,ha,hb⟩
  obtain ⟨x,rfl⟩ := hg a
  obtain ⟨y,rfl⟩ := hg b
  obtain ⟨h₁,h₂⟩ := cut_products (he.map g) (hf.map g) ha hb
  apply correct_inverses (u := e*x*f) (v := y) he hf
  · rw [← mul_assoc, ← mul_assoc, he.eq]
  · rw [mul_assoc, hf.eq]
  · apply hn
    rw [map_sub, map_mul, map_mul, map_mul, h₁, sub_self]
  · apply hn
    rw [map_sub, map_mul, map_mul, map_mul, h₂, sub_self]

/-- The rank-comparison quantity can be defined entirely in the original algebra.
The dimension of a quotient corner is obtained by subtracting the dimension
of its intersection with the radical. -/
def measured (K : Type*) [Field K] [Algebra K A] (e f : A) : ℤ :=
  (finrank K (corner K e f) : ℤ) - finrank K (corner K e f ⊓ rad K A : Submodule K A)

theorem measured_eq (K : Type*) [Field K] [Algebra K A] [FiniteDimensional K A] (e f : A) :
    measured K e f = finrank K (corner K (red K A e) (red K A f)) := by
  unfold measured
  rw [← corner_dim_reduction K e f, Nat.cast_add, add_sub_cancel_right]

/-- Complete dimension test for isomorphic summands in a finite-dimensional
algebra over a finite field. No chosen decomposition, orthogonality,
or complementarity of e and f is assumed. -/
theorem comparison (K : Type*) [Field K] [Fintype K] [Algebra K A] [FiniteDimensional K A]
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    measured K e e + measured K f f - 2 * measured K e f = 0 ↔ Matched e f := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI : FiniteDimensional K (A ⧸ Ring.jacobson A) :=
    FiniteDimensional.of_surjective (red K A).toLinearMap (red_onto K A)
  have hn (z : A) (h : red K A z = 0) : IsNilpotent z :=
    ⟨finrank K A, rad_pow_zero (K := K) le_rfl (x := z) (Ideal.Quotient.eq_zero_iff_mem.mp h)⟩
  simp_rw [measured_eq]
  exact (semisimple_delta_zero K (he.map (red K A)) (hf.map (red K A))).trans
    (matched_lift (red K A) (red_onto K A) hn he hf)


/-! ## A statement with only the power map and dimensions on the test side -/

/-- The intersection is over all right multipliers in A. -/
def detected (K A : Type*) [Field K] [Fintype K] [Ring A] [Algebra K A] (a : ℕ) :
    Submodule K A :=
  ⨅ y : A, LinearMap.ker ((frob K A ^ a) ∘ₗ (comm K A).mkQ ∘ₗ LinearMap.mulRight K y)

theorem detected_eq_rad [Fintype K] [FiniteDimensional K A]
    {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a) :
    detected K A a = rad K A := by
  ext x
  rw [mem_rad, radical_criterion ha]
  simp only [detected, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.mulRight_apply]

/-- A dimension difference computed in the initial algebra. -/
def observed (K : Type*) [Field K] [Fintype K] [Algebra K A] (a : ℕ) (e f : A) : ℤ :=
  (finrank K (corner K e f) : ℤ) -
    finrank K (corner K e f ⊓ detected K A a : Submodule K A)

theorem observed_eq [Fintype K] [FiniteDimensional K A]
    {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a) (e f : A) :
    observed K a e f = measured K e f := by
  rw [observed, detected_eq_rad ha, measured]

/-- End-to-end criterion, with no semisimple data, decomposition, choice of
basis, or radical given in the hypotheses or test expression. -/
theorem power_corner_test [Fintype K] [FiniteDimensional K A]
    {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a)
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    observed K a e e + observed K a f f - 2 * observed K a e f = 0 ↔
      ∃ u v : A, u*v = e ∧ v*u = f := by
  simp_rw [observed_eq ha]
  exact comparison K he hf


section FaithfulFamily

variable [Fintype K] [FiniteDimensional K A] {I : Type*} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (ρ : ∀ i, A →ₐ[K] Module.End K (V i))
    (hρ : Function.Injective (fun x : A ↦ fun i ↦ ρ i x))
    {a : ℕ} (ha : ∀ i, finrank K (V i) ≤ Fintype.card K ^ a)

include ρ hρ ha

theorem detected_eq_rad_family : detected K A a = rad K A := by
  ext x
  rw [mem_rad, radical_pairing K]
  simp only [detected, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.mulRight_apply]
  exact forall_congr' fun y ↦ preimage_kernel_of_kill
    (fun _ hj ↦ rad_pow_zero_family ρ hρ ha hj) (x*y)

/-- No factor for the number of vertices or the squares of their dimensions
is needed in the exponent when the evaluations are jointly faithful. -/
theorem power_corner_family {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    observed K a e e + observed K a f f - 2 * observed K a e f = 0 ↔
      ∃ u v : A, u*v = e ∧ v*u = f := by
  have hobs (x y : A) : observed K a x y = measured K x y := by
    rw [observed, detected_eq_rad_family ρ hρ ha, measured]
  simp_rw [hobs]
  exact comparison K he hf

end FaithfulFamily


/-! ## Block ranks count primitive summands in any given decomposition -/

/-- Minimal nonzero idempotent in the order r ≤ e given by e*r = r = r*e. -/
structure Primitive {R : Type*} [Ring R] (e : R) : Prop where
  idem : IsIdempotentElem e
  ne : e ≠ 0
  minimal : ∀ r : R, IsIdempotentElem r → e*r = r → r*e = r → r ≠ 0 → r = e

/-- Lift a putative proper sub-idempotent orthogonally to 1-e. -/
theorem Primitive.map_nil {e : A} (he : Primitive e) (g : A →ₐ[K] B)
    (hg : Function.Surjective g) (hn : ∀ x : A, g x = 0 → IsNilpotent x) :
    Primitive (g e) := by
  refine ⟨he.idem.map g,?_,?_⟩
  · intro h
    obtain ⟨n,he0⟩ := hn e h
    apply he.ne
    rw [← he.idem.pow_succ_eq n, pow_succ, he0, zero_mul]
  · intro r hr her hre hr0
    have er : g (1-e)*r = 0 := by rw [map_sub, map_one, sub_mul, one_mul, her, sub_self]
    have re : r*g (1-e) = 0 := by rw [map_sub, map_one, mul_sub, mul_one, hre, sub_self]
    obtain ⟨t,ht,htr,hte,het⟩ :=
      exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent g.toRingHom
        (fun x hx ↦ hn x hx) r (hg r) hr (1-e) he.idem.one_sub re er
    change g t = r at htr
    rw [mul_sub,mul_one,sub_eq_zero] at hte
    rw [sub_mul,one_mul,sub_eq_zero] at het
    have ht0 : t ≠ 0 := by rintro rfl; exact hr0 (htr.symm.trans (map_zero g))
    exact htr.symm.trans (congrArg g (he.minimal t ht het.symm hte.symm ht0))

private lemma rank_diagonal_unit {D ι : Type*} [Field D] [Fintype ι] [DecidableEq ι] (j : ι) :
    (Matrix.single j j (1 : D)).rank = 1 := by
  classical
  rw [← Matrix.diagonal_single, Matrix.rank_diagonal]
  letI : Unique {i : ι // Pi.single (M := fun _ : ι ↦ D) j (1 : D) i ≠ 0} :=
    { default := ⟨j, by simp⟩
      uniq := by
        intro i
        apply Subtype.ext
        change i.val = j
        exact by_contra fun h ↦ i.property (Pi.single_eq_of_ne h _) }
  exact Fintype.card_unique

/-- A nonzero entry cuts out a rank-one sub-idempotent, which must be all of e. -/
theorem Primitive.matrix_rank {D ι : Type*} [Field D] [Fintype ι] [DecidableEq ι]
    {e : Matrix ι ι D} (he : Primitive e) : e.rank = 1 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra! h
    exact he.ne (Matrix.ext fun i j ↦ h i j)
  let P := Matrix.single j j (1 : D)
  let T := Matrix.single j i (e i j)⁻¹
  have hP : IsIdempotentElem P := by simp [P, IsIdempotentElem]
  have hP0 : P ≠ 0 := by
    intro h
    have hz := congrArg (fun M : Matrix ι ι D ↦ M j j) h
    simp [P] at hz
  have hT : T * e * P = P := by
    rw [show T = Matrix.single j i (e i j)⁻¹ from rfl,
      show P = Matrix.single j j (1 : D) from rfl, Matrix.single_mul_mul_single,
      inv_mul_cancel₀ hij, mul_one]
  let a := e * P
  let b := T * e
  have ha : e*a = a := by rw [show a = e*P from rfl, ← mul_assoc, he.idem.eq]
  have hb : b*e = b := by rw [show b = T*e from rfl, mul_assoc, he.idem.eq]
  have haP : a*P = a := by rw [show a = e*P from rfl,mul_assoc,hP.eq]
  have hba : b*a = P := by rw [show a = e*P from rfl, ← mul_assoc, hb]; exact hT
  have hid : IsIdempotentElem (a*b) := by
    rw [IsIdempotentElem,mul_assoc,← mul_assoc b,hba,← mul_assoc,haP]
  have hne : a*b ≠ 0 := by
    intro h
    apply hP0
    calc
      P = (b*a)*(b*a) := by rw [hba,hP.eq]
      _ = 0 := by rw [mul_assoc, ← mul_assoc a, h, zero_mul, mul_zero]
  have hab := he.minimal (a*b) hid (by rw [← mul_assoc,ha]) (by rw [mul_assoc,hb]) hne
  exact ((matched_matrix_iff he.idem hP).mp ⟨a,b,hab,hba⟩).trans (rank_diagonal_unit j)

section PrimitiveProduct

variable {I : Type*} {S : I → Type*} [∀ i, Ring (S i)]

private theorem Primitive.component {e : ∀ i, S i} (he : Primitive e) (i : I) (hi : e i ≠ 0) :
    Primitive (e i) ∧ ∀ j, j ≠ i → e j = 0 := by
  classical
  have compare (r : S i) (hr : IsIdempotentElem r) (hl : e i*r = r) (hr' : r*e i = r)
      (hr0 : r ≠ 0) : Pi.single (M := S) i r = e := by
    apply he.minimal
    · rw [IsIdempotentElem, ← Pi.single_mul, hr.eq]
    · funext j
      by_cases h : j = i
      · subst j; simpa using hl
      · simp [Pi.single_eq_of_ne h]
    · funext j
      by_cases h : j = i
      · subst j; simpa using hr'
      · simp [Pi.single_eq_of_ne h]
    · intro h
      have hz := congrFun h i
      exact hr0 (by simpa using hz)
  have hi' := idem_apply he.idem i
  refine ⟨⟨hi', hi, fun r hr hl hrr hr0 ↦ ?_⟩,?_⟩
  · simpa using congrFun (compare r hr hl hrr hr0) i
  · intro j hj
    exact (congrFun (compare _ hi' hi'.eq hi'.eq hi) j).symm.trans (Pi.single_eq_of_ne hj _)

theorem Primitive.support {D : I → Type*} [∀ i, Field (D i)] {d : I → ℕ}
    {e : Blocks D d} (he : Primitive e) :
    ∃ i, (e i).rank = 1 ∧ ∀ j, j ≠ i → e j = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra! h
    exact he.ne (funext h)
  obtain ⟨hp,ho⟩ := he.component i hi
  exact ⟨i, hp.matrix_rank, ho⟩

end PrimitiveProduct


section Decompositions

/-- Strictness is measured on the right ideals pA and eA. -/
private lemma corner_lt (K : Type*) [Field K] [Algebra K A] [FiniteDimensional K A]
    {r e : A} (hr : IsIdempotentElem r)
    (hl : e*r = r) (hr' : r*e = r) (hne : r ≠ e) :
    finrank K (corner K r 1) < finrank K (corner K e 1) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ ?_
  · intro x hx
    obtain ⟨y,rfl⟩ := (mem_corner _ _ _).mp hx
    exact (mem_corner _ _ _).mpr ⟨r*y, by rw [← mul_assoc,hl]⟩
  · intro h
    have hm : e ∈ corner K e 1 := (mem_corner _ _ _).mpr ⟨1,by simp⟩
    obtain ⟨x,hx⟩ := (mem_corner _ _ _).mp (h hm)
    rw [mul_one] at hx
    apply hne
    calc
      r = r*e := hr'.symm
      _ = r*(r*x) := by rw [hx]
      _ = e := by rw [← mul_assoc,hr.eq,hx]

private lemma primitive_below (K : Type*) [Field K] [Fintype K] [Algebra K A]
    [FiniteDimensional K A] {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ r : A, Primitive r ∧ e*r = r ∧ r*e = r := by
  letI : Finite A := Module.finite_of_finite K
  let s : Set A := {r | IsIdempotentElem r ∧ e*r = r ∧ r*e = r ∧ r ≠ 0}
  obtain ⟨r,⟨hr,hl,hr',hr0⟩,hmin⟩ := Set.exists_min_image s
    (fun r ↦ finrank K (corner K r 1)) (Set.toFinite s) ⟨e,he,he.eq,he.eq,he0⟩
  refine ⟨r,⟨hr,hr0,?_⟩,hl,hr'⟩
  intro t ht h₁ h₂ ht0
  have hte : t*e = t := by rw [← h₂, mul_assoc, hr']
  have het : e*t = t := by rw [← h₁, ← mul_assoc, hl]
  by_contra hne
  exact (corner_lt K ht h₁ h₂ hne).not_ge (hmin t ⟨ht,het,hte,ht0⟩)

/-- Existence of a primitive decomposition, allowing the empty family for 0.
This is used to interpret the test, never to build it. -/
theorem exists_primitive_split (K : Type*) [Field K] [Fintype K] [Algebra K A]
    [FiniteDimensional K A] (e : A) (he : IsIdempotentElem e) :
    ∃ (J : Type) (_ : Fintype J) (u : J → A), OrthogonalIdempotents u ∧
      (∀ j, Primitive (u j)) ∧ ∑ j, u j = e := by
  induction h : finrank K (corner K e 1) using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases he0 : e = 0
    · subst e
      exact ⟨Empty, inferInstance, fun _ ↦ 0, ⟨fun j ↦ j.elim, fun j ↦ j.elim⟩,
        fun j ↦ j.elim, by simp⟩
    obtain ⟨r,hr,hl,hr'⟩ := primitive_below K he he0
    have hsr : (e-r)*r = 0 := by rw [sub_mul,hl,hr.idem.eq,sub_self]
    have hrs : r*(e-r) = 0 := by rw [mul_sub,hr',hr.idem.eq,sub_self]
    have hs : IsIdempotentElem (e-r) := by
      rw [IsIdempotentElem,sub_mul,hrs,sub_zero,mul_sub,he.eq,hl]
    have hne : e-r ≠ e := by
      intro hs'
      rw [hs',hr'] at hrs
      exact hr.ne hrs
    have hlt := corner_lt K hs (by rw [mul_sub,he.eq,hl] : e*(e-r) = e-r)
      (by rw [sub_mul,he.eq,hr']) hne
    obtain ⟨J,hJ,u,hu,pu,hsu⟩ := ih _ (hlt.trans_eq h) (e-r) hs rfl
    refine ⟨Option J, inferInstance, (Option.elim · r u),
      hu.option r hr.idem (by rw [hsu,hrs]) (by rw [hsu,hsr]), ?_, ?_⟩
    · rintro (_ | j)
      · exact hr
      · exact pu j
    · rw [Fintype.sum_option]
      change r + ∑ j, u j = e
      rw [hsu,add_sub_cancel]

end Decompositions


section RanksOfSums

variable {J : Type*} [Fintype J]

/-- Additivity of ranks of orthogonal projections. The range of the sum
is the direct sum of their ranges, even in small characteristic. -/
theorem rank_orthogonal_end {D V : Type*} [Field D] [AddCommGroup V] [Module D V]
    [FiniteDimensional D V] {p : J → Module.End D V} (h : OrthogonalIdempotents p) :
    finrank D (LinearMap.range (∑ j, p j)) = ∑ j, finrank D (p j).range := by
  classical
  let S : ((j : J) → (p j).range) →ₗ[D] V :=
    { toFun := fun x ↦ ∑ j, (x j).val
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.smul_sum] }
  have read (i : J) (x : (j : J) → (p j).range) : p i (S x) = (x i).val := by
    change p i (∑ j, (x j).val) = _
    rw [map_sum, Finset.sum_eq_single i]
    · exact (LinearMap.IsIdempotentElem.mem_range_iff (h.idem i)).mp (x i).property
    · intro j _ hji
      obtain ⟨v,hv⟩ := (x j).property
      rw [← hv, ← Module.End.mul_apply, h.ortho hji.symm, LinearMap.zero_apply]
    · simp
  have hi : Function.Injective S := by
    intro x y hxy
    funext i
    exact Subtype.ext ((read i x).symm.trans ((congrArg (p i) hxy).trans (read i y)))
  have hr : LinearMap.range (∑ j, p j) = LinearMap.range S := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨fun j ↦ (p j).rangeRestrict w, ?_⟩
      rw [LinearMap.sum_apply]
      rfl
    · rintro ⟨x,rfl⟩
      refine ⟨S x, ?_⟩
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun i _ ↦ read i x)
  rw [hr,LinearMap.finrank_range_of_inj hi,Module.finrank_pi_fintype]

theorem rank_orthogonal_matrix {D ι : Type*} [Field D] [Fintype ι] [DecidableEq ι]
    {p : J → Matrix ι ι D} (h : OrthogonalIdempotents p) :
    (∑ j, p j).rank = ∑ j, (p j).rank := by
  let g : Matrix ι ι D →+* Module.End D (ι → D) := Matrix.toLinAlgEquiv'.toAlgHom.toRingHom
  change finrank D (LinearMap.range (g (∑ j, p j))) = _
  rw [map_sum]
  exact rank_orthogonal_end (h.map g)

variable {I : Type*} {D : I → Type*} [∀ i, Field (D i)] [∀ i, Algebra K (D i)] {d : I → ℕ}

/-- Actual copy counts: the number of primitive terms supported on block i. -/
def copies (g : A →ₐ[K] Blocks D d) (u : J → A) (i : I) : ℕ :=
  Nat.card {j : J // g (u j) i ≠ 0}

/-- The block ranks coincide with the counts in *any* orthogonal primitive
decomposition, for any surjection with nil kernel. -/
theorem rank_counts (g : A →ₐ[K] Blocks D d)
    (hg : Function.Surjective g) (hn : ∀ x : A, g x = 0 → IsNilpotent x)
    {u : J → A} (ho : OrthogonalIdempotents u) (hp : ∀ j, Primitive (u j))
    (i : I) : (g (∑ j, u j) i).rank = copies g u i := by
  classical
  let F := (Pi.evalRingHom (fun k ↦ Matrix (Fin (d k)) (Fin (d k)) (D k)) i).comp g.toRingHom
  have hr : (g (∑ j, u j) i).rank = ∑ j, (g (u j) i).rank := by
    change (F (∑ j, u j)).rank = _
    rw [map_sum]
    exact rank_orthogonal_matrix (ho.map F)
  have one (j : J) : (g (u j) i).rank = if g (u j) i ≠ 0 then 1 else 0 := by
    split
    · next hi => exact (((hp j).map_nil g hg hn).component i hi).1.matrix_rank
    · next hi =>
        rw [not_ne_iff.mp hi, Matrix.rank_zero]
  rw [hr, copies, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [one]
  rw [Finset.sum_boole, Nat.cast_id]

end RanksOfSums


section Identification

variable {I : Type*} {D : I → Type*} [∀ i, Field (D i)] [∀ i, Algebra K (D i)] {d : I → ℕ}

/-- The single nonzero block indexes an equivalence class, not a chosen
copy within that class. -/
theorem same_block_iff (g : A →ₐ[K] Blocks D d)
    (hg : Function.Surjective g) (hn : ∀ x : A, g x = 0 → IsNilpotent x)
    {e f : A} (he : Primitive e) (hf : Primitive f) :
    Matched e f ↔ ∃ i, g e i ≠ 0 ∧ g f i ≠ 0 := by
  have pe := he.map_nil g hg hn
  have pf := hf.map_nil g hg hn
  rw [← matched_lift g hg hn he.idem hf.idem, matched_pi]
  constructor
  · intro h
    obtain ⟨i,hi,-⟩ := pe.support
    have hfi := (matched_matrix_iff (idem_apply pe.idem i) (idem_apply pf.idem i)).mp (h i)
    rw [hi] at hfi
    refine ⟨i,?_,?_⟩
    · intro h0
      rw [h0,Matrix.rank_zero] at hi
      contradiction
    · intro h0
      rw [h0,Matrix.rank_zero] at hfi
      contradiction
  · rintro ⟨i,h₁,h₂⟩ j
    obtain ⟨e₁,e₂⟩ := pe.component i h₁
    obtain ⟨f₁,f₂⟩ := pf.component i h₂
    apply (matched_matrix_iff (idem_apply pe.idem j) (idem_apply pf.idem j)).mpr
    by_cases hij : j = i
    · subst j
      rw [e₁.matrix_rank,f₁.matrix_rank]
    · rw [e₂ j hij, f₂ j hij]

/-- Composite quotient and a chosen decomposition, used only to *interpret*
the dimensions. -/
def factors (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks D d) : A →ₐ[K] Blocks D d :=
  φ.toAlgHom.comp (red K A)

theorem factors_onto (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks D d) :
    Function.Surjective (factors φ) :=
  φ.surjective.comp (red_onto K A)

theorem factors_nil [FiniteDimensional K A] (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks D d)
    (x : A) (hx : factors φ x = 0) : IsNilpotent x := by
  have hv : red K A x = 0 := φ.injective (hx.trans (map_zero φ).symm)
  exact ⟨finrank K A, rad_pow_zero (K := K) le_rfl (x := x)
    (Ideal.Quotient.eq_zero_iff_mem.mp hv)⟩

variable {J L : Type*} [Fintype J] [Fintype L] [Fintype I]
    [Fintype K] [FiniteDimensional K A] [∀ i, FiniteDimensional K (D i)]

/-- The three test dimensions measure products of actual copy counts. -/
theorem observed_counts {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a)
    (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks D d)
    {u : J → A} {v : L → A}
    (hu : OrthogonalIdempotents u) (pu : ∀ j, Primitive (u j))
    (hv : OrthogonalIdempotents v) (pv : ∀ l, Primitive (v l)) :
    observed K a (∑ j, u j) (∑ l, v l) =
      ∑ i, (finrank K (D i) : ℤ) * (copies (factors φ) u i * (copies (factors φ) v i : ℤ)) := by
  rw [observed_eq ha, measured_eq, corner_dim_equiv φ]
  change (finrank K (corner K (factors φ (∑ j, u j)) (factors φ (∑ l, v l))) : ℤ) = _
  rw [corner_dim_blocks K (D := D) (d := d) (hu.isIdempotentElem_sum.map (factors φ))
    (hv.isIdempotentElem_sum.map (factors φ)), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rank_counts _ (factors_onto φ) (factors_nil φ) hu pu,
    rank_counts _ (factors_onto φ) (factors_nil φ) hv pv, Nat.cast_mul, Nat.cast_mul]

/-- Weighted sum of squares for arbitrary finite primitive splittings.
Neither the numbers of summands nor the block sizes have to be units in K. -/
theorem delta_counts {a : ℕ} (ha : finrank K A ≤ Fintype.card K ^ a)
    (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks D d)
    {u : J → A} {v : L → A}
    (hu : OrthogonalIdempotents u) (pu : ∀ j, Primitive (u j))
    (hv : OrthogonalIdempotents v) (pv : ∀ l, Primitive (v l)) :
    observed K a (∑ j, u j) (∑ j, u j) + observed K a (∑ l, v l) (∑ l, v l)
      - 2 * observed K a (∑ j, u j) (∑ l, v l) =
    ∑ i, (finrank K (D i) : ℤ) * ((copies (factors φ) u i : ℤ) - copies (factors φ) v i)^2 := by
  rw [observed_counts ha φ hu pu hu pu, observed_counts ha φ hv pv hv pv,
    observed_counts ha φ hu pu hv pv, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Identification


/-! ## Interpretation for two summands in a linear category -/

section Splittings

open CategoryTheory

variable {C : Type*} [Category C] {U V W : C}

/-- Here i and j are inclusions and p and q are retractions. Multiplication
in the endomorphism monoid is reversed categorical composition. -/
theorem matched_splittings (i : U ⟶ W) (p : W ⟶ U) (j : V ⟶ W) (q : W ⟶ V)
    (hi : i ≫ p = 𝟙 U) (hj : j ≫ q = 𝟙 V) :
    Matched (CategoryTheory.End.of (p ≫ i)) (CategoryTheory.End.of (q ≫ j)) ↔
      Nonempty (U ≅ V) := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    change b ≫ a = p ≫ i at ha
    change a ≫ b = q ≫ j at hb
    refine ⟨⟨i ≫ b ≫ q, j ≫ a ≫ p, ?_, ?_⟩⟩
    · calc
        (i ≫ b ≫ q) ≫ j ≫ a ≫ p = i ≫ b ≫ (q ≫ j) ≫ a ≫ p := by simp [Category.assoc]
        _ = i ≫ (b ≫ a) ≫ (b ≫ a) ≫ p := by rw [← hb]; simp [Category.assoc]
        _ = 𝟙 U := by simp [ha, hi]
    · calc
        (j ≫ a ≫ p) ≫ i ≫ b ≫ q = j ≫ a ≫ (p ≫ i) ≫ b ≫ q := by simp [Category.assoc]
        _ = j ≫ (a ≫ b) ≫ (a ≫ b) ≫ q := by rw [← ha]; simp [Category.assoc]
        _ = 𝟙 V := by simp [hb, hj]
  · rintro ⟨t⟩
    refine ⟨CategoryTheory.End.of (q ≫ t.inv ≫ i), CategoryTheory.End.of (p ≫ t.hom ≫ j), ?_, ?_⟩
    · change (p ≫ t.hom ≫ j) ≫ q ≫ t.inv ≫ i = p ≫ i
      rw [Category.assoc, Category.assoc, ← Category.assoc j, hj]
      simp
    · change (q ≫ t.inv ≫ i) ≫ p ≫ t.hom ≫ j = q ≫ j
      rw [Category.assoc, Category.assoc, ← Category.assoc i, hi]
      simp

theorem split_idem (i : U ⟶ W) (p : W ⟶ U) (hi : i ≫ p = 𝟙 U) :
    IsIdempotentElem (CategoryTheory.End.of (p ≫ i)) := by
  change (p ≫ i) ≫ p ≫ i = p ≫ i
  rw [Category.assoc,← Category.assoc i,hi,Category.id_comp]

/-- The categorical test applies in particular to summands of a biproduct.
Only the two splitting equations and finiteness of the ambient end algebra enter. -/
theorem isomorphic_iff_test [Preadditive C] [Fintype K] [CategoryTheory.Linear K C]
    [FiniteDimensional K (CategoryTheory.End W)]
    {a : ℕ} (ha : finrank K (CategoryTheory.End W) ≤ Fintype.card K ^ a)
    (i : U ⟶ W) (p : W ⟶ U) (j : V ⟶ W) (q : W ⟶ V)
    (hi : i ≫ p = 𝟙 U) (hj : j ≫ q = 𝟙 V) :
    Nonempty (U ≅ V) ↔
      let e := CategoryTheory.End.of (p ≫ i)
      let f := CategoryTheory.End.of (q ≫ j)
      observed K a e e + observed K a f f - 2 * observed K a e f = 0 :=
  (matched_splittings i p j q hi hj).symm.trans
    (power_corner_test ha (split_idem i p hi) (split_idem j q hj)).symm

end Splittings


section Biproduct

open CategoryTheory CategoryTheory.Limits

/-- The comparison in the plan, for the biproduct U ⊞ V and a family of
faithful evaluations on its endomorphism algebra. -/
theorem biproduct_family_test {C : Type*} [Category C] [Preadditive C] [Fintype K]
    [CategoryTheory.Linear K C] {U V : C} [HasBinaryBiproduct U V]
    [FiniteDimensional K (CategoryTheory.End (U ⊞ V))]
    {I : Type*} {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)]
    (ρ : ∀ i, CategoryTheory.End (U ⊞ V) →ₐ[K] Module.End K (X i))
    (hρ : Function.Injective (fun z : CategoryTheory.End (U ⊞ V) ↦ fun i ↦ ρ i z))
    {a : ℕ} (ha : ∀ i, finrank K (X i) ≤ Fintype.card K ^ a) :
    Nonempty (U ≅ V) ↔
      let e : CategoryTheory.End (U ⊞ V) := biprod.fst ≫ biprod.inl
      let f : CategoryTheory.End (U ⊞ V) := biprod.snd ≫ biprod.inr
      observed K a e e + observed K a f f - 2 * observed K a e f = 0 :=
  (matched_splittings biprod.inl biprod.fst biprod.inr biprod.snd
    biprod.inl_fst biprod.inr_snd).symm.trans
    (power_corner_family ρ hρ ha (split_idem _ _ biprod.inl_fst)
      (split_idem _ _ biprod.inr_snd)).symm

end Biproduct


section Indecomposables

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

variable {C : Type*} [Category C] [Preadditive C] {U V W : C}

private lemma zero_split (i : U ⟶ W) (p : W ⟶ U) (hi : i ≫ p = 𝟙 U) :
    p ≫ i = 0 ↔ IsZero U := by
  constructor
  · intro h
    apply (IsZero.iff_id_eq_zero U).mpr
    calc
      𝟙 U = i ≫ (p ≫ i) ≫ p := by simp [hi]
      _ = 0 := by rw [h]; simp
  · intro h
    rw [h.eq_of_src i 0, comp_zero]

variable [HasBinaryBiproducts C] [IsIdempotentComplete C]

/-- The categorical definition of indecomposability agrees with having
only the trivial idempotents on a nonzero object. -/
theorem indecomposable_idempotents (U : C) :
    Indecomposable U ↔ ¬IsZero U ∧ ∀ r : U ⟶ U, r ≫ r = r → r = 0 ∨ r = 𝟙 U := by
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨hu,?_⟩
    intro r hr
    obtain ⟨Y,i,p,hi,hp⟩ := IsIdempotentComplete.idempotents_split U r hr
    obtain ⟨Z,j,q,hj,hq⟩ := IsIdempotentComplete.idempotents_split U (𝟙 U - r)
      (Idempotents.idem_of_id_sub_idem r hr)
    have hiq : i ≫ q = 0 := by
      calc
        i ≫ q = i ≫ (q ≫ j) ≫ q := by simp [hj]
        _ = 0 := by
          rw [hq, ← hp, ← Category.assoc, comp_sub, Category.comp_id, ← Category.assoc i,
            hi, Category.id_comp, sub_self, zero_comp]
    have hjp : j ≫ p = 0 := by
      have hz : j ≫ (𝟙 U - r) = j := by rw [← hq,← Category.assoc,hj,Category.id_comp]
      rw [comp_sub,Category.comp_id,sub_eq_self] at hz
      calc
        j ≫ p = j ≫ (p ≫ i) ≫ p := by simp [hi]
        _ = 0 := by rw [hp, ← Category.assoc, hz, zero_comp]
    let t : U ≅ Y ⊞ Z :=
      { hom := biprod.lift p q
        inv := biprod.desc i j
        hom_inv_id := by rw [biprod.lift_desc,hp,hq,add_sub_cancel]
        inv_hom_id := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hi,hj,hiq,hjp] }
    rcases h Y Z t with hy | hz
    · left
      rw [← hp]
      exact (zero_split i p hi).mpr hy
    · right
      have he := (zero_split j q hj).mpr hz
      rw [hq,sub_eq_zero] at he
      exact he.symm
  · rintro ⟨hu,h⟩
    refine ⟨hu,?_⟩
    intro Y Z t
    let i : Y ⟶ U := biprod.inl ≫ t.inv
    let p : U ⟶ Y := t.hom ≫ biprod.fst
    let j : Z ⟶ U := biprod.inr ≫ t.inv
    let q : U ⟶ Z := t.hom ≫ biprod.snd
    have hi : i ≫ p = 𝟙 Y := by simp [i,p]
    have hj : j ≫ q = 𝟙 Z := by simp [j,q]
    have hjp : j ≫ p = 0 := by simp [j,p]
    rcases h (p ≫ i) (by rw [Category.assoc,← Category.assoc i,hi,Category.id_comp]) with h0|h1
    · exact Or.inl ((zero_split i p hi).mp h0)
    · right
      apply (IsZero.iff_id_eq_zero Z).mpr
      calc
        𝟙 Z = j ≫ (p ≫ i) ≫ q := by rw [h1, Category.id_comp, hj]
        _ = 0 := by simp [reassoc_of% hjp]

/-- A split idempotent represents an indecomposable object precisely when
it is primitive. This identifies the summands counted by the block formulas. -/
theorem primitive_split_iff (i : U ⟶ W) (p : W ⟶ U) (hi : i ≫ p = 𝟙 U) :
    Primitive (CategoryTheory.End.of (p ≫ i)) ↔ Indecomposable U := by
  rw [indecomposable_idempotents]
  constructor
  · intro he
    refine ⟨fun h ↦ he.ne ((zero_split i p hi).mpr h),?_⟩
    intro r hr
    let t := CategoryTheory.End.of (p ≫ r ≫ i)
    have ht : IsIdempotentElem t := by
      change (p ≫ r ≫ i) ≫ p ≫ r ≫ i = p ≫ r ≫ i
      simp [reassoc_of% hi,reassoc_of% hr]
    have hl : CategoryTheory.End.of (p ≫ i)*t = t := by
      change (p ≫ r ≫ i) ≫ p ≫ i = p ≫ r ≫ i
      simp [reassoc_of% hi]
    have hr' : t*CategoryTheory.End.of (p ≫ i) = t := by
      change (p ≫ i) ≫ p ≫ r ≫ i = p ≫ r ≫ i
      simp [reassoc_of% hi]
    have hrec : i ≫ t ≫ p = r := by
      change i ≫ (p ≫ r ≫ i) ≫ p = r
      simp [hi,reassoc_of% hi]
    by_cases ht0 : t = 0
    · left
      rw [← hrec,ht0]
      change i ≫ (0 : W ⟶ W) ≫ p = 0
      simp
    · right
      have heq := he.minimal t ht hl hr' ht0
      change t = p ≫ i at heq
      rw [← hrec,heq]
      simp [hi]
  · rintro ⟨hU,h⟩
    refine ⟨split_idem i p hi,fun h0 ↦ hU ((zero_split i p hi).mp h0),?_⟩
    intro t ht hl hr ht0
    change t ≫ (p ≫ i) = t at hl
    change (p ≫ i) ≫ t = t at hr
    change t ≫ t = t at ht
    have hid : (i ≫ t ≫ p) ≫ i ≫ t ≫ p = i ≫ t ≫ p := by
      simp [reassoc_of% hr,reassoc_of% ht]
    have hrec : p ≫ (i ≫ t ≫ p) ≫ i = t := by
      rw [Category.assoc i, Category.assoc t, hl, ← Category.assoc,hr]
    rcases h _ hid with h0|h1
    · exfalso
      apply ht0
      change t = (0 : W ⟶ W)
      rw [← hrec,h0]; simp
    · change t = p ≫ i
      rw [← hrec,h1,Category.id_comp]

/-- Every primitive term in the algebraic decomposition splits off an
indecomposable object when the category is idempotent complete. -/
theorem primitive_represents {e : CategoryTheory.End W} (he : Primitive e) :
    ∃ (X : C) (i : X ⟶ W) (p : W ⟶ X), i ≫ p = 𝟙 X ∧ p ≫ i = e ∧ Indecomposable X := by
  obtain ⟨X,i,p,hi,hp⟩ := IsIdempotentComplete.idempotents_split W e he.idem
  refine ⟨X,i,p,hi,hp,(primitive_split_iff i p hi).mp ?_⟩
  rw [hp]
  exact he

/-- Two indecomposable summands have the same isomorphism type exactly
when their images meet the same simple factor. -/
theorem indecomposable_same_block [CategoryTheory.Linear K C]
    [FiniteDimensional K (CategoryTheory.End W)]
    {I : Type*} {D : I → Type*} [∀ k, Field (D k)] [∀ k, Algebra K (D k)] {d : I → ℕ}
    (φ : (CategoryTheory.End W ⧸ Ring.jacobson (CategoryTheory.End W)) ≃ₐ[K] Blocks D d)
    (i : U ⟶ W) (p : W ⟶ U) (j : V ⟶ W) (q : W ⟶ V)
    (hi : i ≫ p = 𝟙 U) (hj : j ≫ q = 𝟙 V) (hU : Indecomposable U) (hV : Indecomposable V) :
    Nonempty (U ≅ V) ↔ ∃ k, factors φ (CategoryTheory.End.of (p ≫ i)) k ≠ 0 ∧
      factors φ (CategoryTheory.End.of (q ≫ j)) k ≠ 0 :=
  (matched_splittings i p j q hi hj).symm.trans
    (same_block_iff (factors φ) (factors_onto φ) (factors_nil φ)
      ((primitive_split_iff i p hi).mpr hU) ((primitive_split_iff j q hj).mpr hV))

end Indecomposables


/-! ## Finite diagrams of vector spaces -/

section Diagrams

open CategoryTheory

universe v
variable {J : Type*} [Category J]

/-- A component of a natural endomorphism gives a genuine algebra representation. -/
def vertex (W : J ⥤ ModuleCat.{v} K) (i : J) :
    CategoryTheory.End W →ₐ[K] Module.End K (W.obj i) where
  toFun z := (z.app i).hom
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    rfl

theorem vertices_injective (W : J ⥤ ModuleCat.{v} K) :
    Function.Injective (fun z : CategoryTheory.End W ↦ fun i ↦ vertex W i z) := by
  intro x y h
  exact NatTrans.ext (funext fun i ↦ ModuleCat.hom_ext (congrFun h i))

theorem end_finite [Finite J] (W : J ⥤ ModuleCat.{v} K)
    [∀ i, FiniteDimensional K (W.obj i)] : FiniteDimensional K (CategoryTheory.End W) :=
  FiniteDimensional.of_injective
    (LinearMap.pi (fun i ↦ (vertex W i).toLinearMap)) (vertices_injective W)

/-- The radical criterion on an actual diagram, with the vertex bound. -/
theorem diagram_radical [Fintype K] [Finite J] (W : J ⥤ ModuleCat.{v} K)
    [∀ i, FiniteDimensional K (W.obj i)] {a : ℕ}
    (ha : ∀ i, finrank K (W.obj i) ≤ Fintype.card K ^ a) (x : CategoryTheory.End W) :
    x ∈ Ring.jacobson (CategoryTheory.End W) ↔
      ∀ y : CategoryTheory.End W, (frob K (CategoryTheory.End W) ^ a)
        ((comm K (CategoryTheory.End W)).mkQ (x*y)) = 0 := by
  letI : FiniteDimensional K (CategoryTheory.End W) := end_finite W
  rw [← mem_rad K, ← detected_eq_rad_family (vertex W) (vertices_injective W) ha]
  simp only [detected, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.mulRight_apply]

/-- The chosen pointwise sum uses the Cartesian product over the base field. -/
def joint (U V : J ⥤ ModuleCat.{v} K) : J ⥤ ModuleCat.{v} K where
  obj i := ModuleCat.of K (U.obj i × V.obj i)
  map f := ModuleCat.ofHom ((U.map f).hom.prodMap (V.map f).hom)
  map_id i := by rw [U.map_id,V.map_id]; rfl
  map_comp f g := by rw [U.map_comp,V.map_comp]; rfl

def incL (U V : J ⥤ ModuleCat.{v} K) : U ⟶ joint U V where
  app i := ModuleCat.ofHom (LinearMap.inl K (U.obj i) (V.obj i))
  naturality i j f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((U.map f).hom x, (0 : V.obj j)) = ((U.map f).hom x, (V.map f).hom 0)
    rw [map_zero]

def incR (U V : J ⥤ ModuleCat.{v} K) : V ⟶ joint U V where
  app i := ModuleCat.ofHom (LinearMap.inr K (U.obj i) (V.obj i))
  naturality i j f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((0 : U.obj j), (V.map f).hom x) = ((U.map f).hom 0, (V.map f).hom x)
    rw [map_zero]

def projL (U V : J ⥤ ModuleCat.{v} K) : joint U V ⟶ U where
  app i := ModuleCat.ofHom (LinearMap.fst K (U.obj i) (V.obj i))
  naturality _ _ _ := rfl

def projR (U V : J ⥤ ModuleCat.{v} K) : joint U V ⟶ V where
  app i := ModuleCat.ofHom (LinearMap.snd K (U.obj i) (V.obj i))
  naturality _ _ _ := rfl

theorem joint_finite [Finite J] (U V : J ⥤ ModuleCat.{v} K)
    [∀ i, FiniteDimensional K (U.obj i)] [∀ i, FiniteDimensional K (V.obj i)] :
    FiniteDimensional K (CategoryTheory.End (joint U V)) := by
  letI : ∀ i, FiniteDimensional K ((joint U V).obj i) := fun i ↦
    inferInstanceAs (FiniteDimensional K (U.obj i × V.obj i))
  exact end_finite _

theorem joint_splits (U V : J ⥤ ModuleCat.{v} K) :
    incL U V ≫ projL U V = 𝟙 U ∧ incR U V ≫ projR U V = 𝟙 V :=
  ⟨NatTrans.ext (funext fun _ ↦ rfl),NatTrans.ext (funext fun _ ↦ rfl)⟩


/-- A finite object set suffices. There is no finiteness hypothesis on hom sets.
For the path category, the power bound involves only the largest joint vertex. -/
theorem diagram_test [Fintype K] [Finite J] (U V : J ⥤ ModuleCat.{v} K)
    [∀ i, FiniteDimensional K (U.obj i)] [∀ i, FiniteDimensional K (V.obj i)]
    {a : ℕ} (ha : ∀ i, finrank K (U.obj i) + finrank K (V.obj i) ≤ Fintype.card K ^ a) :
    Nonempty (U ≅ V) ↔
      let e := CategoryTheory.End.of (projL U V ≫ incL U V)
      let f := CategoryTheory.End.of (projR U V ≫ incR U V)
      observed K a e e + observed K a f f - 2 * observed K a e f = 0 := by
  letI : ∀ i, FiniteDimensional K ((joint U V).obj i) := fun i ↦
    inferInstanceAs (FiniteDimensional K (U.obj i × V.obj i))
  letI : FiniteDimensional K (CategoryTheory.End (joint U V)) := joint_finite U V
  have hdim (i : J) : finrank K ((joint U V).obj i) ≤ Fintype.card K ^ a := by
    change finrank K (U.obj i × V.obj i) ≤ _
    rw [Module.finrank_prod]
    exact ha i
  obtain ⟨hl,hr⟩ := joint_splits U V
  exact (matched_splittings _ _ _ _ hl hr).symm.trans
    (power_corner_family (vertex (joint U V)) (vertices_injective _) hdim
      (split_idem _ _ hl) (split_idem _ _ hr)).symm

end Diagrams


section Example

private abbrev Two := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- A regression example for the necessity of right multipliers.
In M₂(F₂), the identity passes the test with y = 1 at every exponent.
The first diagonal matrix unit exposes it at every positive exponent. -/
theorem char_two_check :
    (∀ n : ℕ, (1 : Two)^n ∈ comm (ZMod 2) Two) ∧
    (1 : Two) ∉ Ring.jacobson Two ∧
    ∀ n : ℕ, 0 < n →
      ((1 : Two) * Matrix.single 0 0 1)^n ∉ comm (ZMod 2) Two := by
  have htr : (1 : Two).trace = 0 := by
    rw [Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.one_apply_eq]
    decide
  refine ⟨?_,?_,?_⟩
  · intro n
    rw [one_pow]
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (comm (ZMod 2) Two).mkQ 1 = 0
    rw [cyclic_matrix (comm (ZMod 2) Two).mkQ (cyclic_mk (ZMod 2) (A := Two)) 0, htr,
      Matrix.single_zero, map_zero]
  · intro h
    have h0 := rad_pow_zero (K := ZMod 2) (A := Two) le_rfl h
    rw [one_pow] at h0
    exact one_ne_zero h0
  · intro n hn h
    rw [one_mul, single_pow_pos _ _ _ hn, one_pow] at h
    have h0 := comm_le_ker (A := Two) (Matrix.traceLinearMap (Fin 2) (ZMod 2) (ZMod 2))
      (fun x y ↦ Matrix.trace_mul_comm x y) h
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_single_eq_same] at h0
    exact one_ne_zero h0

end Example


/-! ## Kernel dependency audit for the main results -/
#check PTG08.frob_pow_mk
#check PTG08.kernel_frob_pow
#check PTG08.radical_criterion_ambient
#check PTG08.delta_counts
#check PTG08.power_corner_test
#check PTG08.isomorphic_iff_test
#check PTG08.diagram_radical
#check PTG08.diagram_test

#print axioms PTG08.cyclic_add_pow
#print axioms PTG08.frob_pow_mk
#print axioms PTG08.trace_pow_base
#print axioms PTG08.mem_comm_blocks
#print axioms PTG08.blocks_pairing
#print axioms PTG08.exists_blocks
#print axioms PTG08.rad_pow_zero
#print axioms PTG08.kernel_frob_pow
#print axioms PTG08.radical_criterion_pow
#print axioms PTG08.radical_criterion_ambient
#print axioms PTG08.corner_dim_blocks
#print axioms PTG08.delta_blocks_zero
#print axioms PTG08.matched_lift
#print axioms PTG08.power_corner_test
#print axioms PTG08.exists_primitive_split
#print axioms PTG08.rank_counts
#print axioms PTG08.same_block_iff
#print axioms PTG08.delta_counts
#print axioms PTG08.isomorphic_iff_test
#print axioms PTG08.primitive_represents
#print axioms PTG08.indecomposable_same_block
#print axioms PTG08.char_two_check
#print axioms PTG08.detected_eq_rad_family
#print axioms PTG08.power_corner_family
#print axioms PTG08.biproduct_family_test
#print axioms PTG08.diagram_radical
#print axioms PTG08.diagram_test

end PTG08
