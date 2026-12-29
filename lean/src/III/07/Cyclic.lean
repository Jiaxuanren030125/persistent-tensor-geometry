import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Projective
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
Cyclic linearization over finite fields. The arity is a power of the
characteristic. No dimension bound, choice of a basis of the subspace or
division by the order of the rotation occurs in the linear relation.
-/

noncomputable section

open scoped TensorProduct
open PiTensorProduct

namespace PTG.Cyclic

section Words
open Equiv Perm Finset Fin.NatCast

variable {α M : Type*} [Fintype α] [AddCommMonoid M] {p k n : ℕ}

/-- Every nontrivial cycle has size divisible by p, including shorter cycles. -/
theorem sum_support_eq_zero [DecidableEq α] (σ : Perm α) (hp : Nat.Prime p)
    (ho : σ ^ (p ^ k) = 1) (hM : ∀ m : M, p • m = 0)
    (f : α → M) (hf : ∀ a, f (σ a) = f a) :
    ∑ a ∈ σ.support, f a = 0 := by
  have hd : (σ.cycleFactorsFinset : Set (Perm α)).PairwiseDisjoint Perm.support :=
    fun _ hc _ hd hne => (σ.cycleFactorsFinset_pairwise_disjoint hc hd hne).disjoint_support
  have hu : σ.support = σ.cycleFactorsFinset.biUnion Perm.support := by
    ext x
    rw [mem_biUnion, mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
  rw [hu, sum_biUnion hd]
  apply sum_eq_zero
  intro c hc
  have hsize : c.support.card ∈ σ.cycleType := by
    rw [cycleType, Multiset.mem_map]
    exact ⟨c, hc, rfl⟩
  have hdvd := (dvd_of_mem_cycleType hsize).trans (orderOf_dvd_of_pow_eq_one ho)
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hpos : s ≠ 0 := by
    intro h
    exact (one_lt_of_mem_cycleType hsize).ne (hs.trans (by rw [h, pow_zero])).symm
  obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  have hconst : ∀ x ∈ c.support, f x = f a := by
    intro x hx
    have hcyc := (isCycleOn_support_of_mem_cycleFactorsFinset hc).2 ha hx
    obtain ⟨l, hl, rfl⟩ := hcyc.exists_pow_eq'
    clear hx hcyc hl
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ', Perm.mul_apply, hf, ih]
  rw [sum_congr rfl hconst, sum_const, hs]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [pow_succ', mul_smul, hM]

/-- Rotate the slots of a word one step to the left. -/
def rotateWord (α : Type*) (n : ℕ) : Perm (Fin n → α) :=
  (finRotate n).symm.arrowCongr (Equiv.refl α)

omit [Fintype α] in
theorem rotateWord_pow [NeZero n] (l : ℕ) (w : Fin n → α) (i : Fin n) :
    (rotateWord α n ^ l) w i = w (i + (l : Fin n)) := by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', Perm.mul_apply]
    change (rotateWord α n ^ l) w (finRotate n i) = _
    rw [ih, finRotate_apply, Nat.cast_succ, add_assoc, add_comm (1 : Fin n)]

/-- A rotation-invariant sum of words of length p^k sees only constant words. -/
theorem sum_words [NeZero n] (hp : Nat.Prime p) (hn : n = p ^ k)
    (hM : ∀ m : M, p • m = 0) (f : (Fin n → α) → M)
    (hf : ∀ w, f (w ∘ finRotate n) = f w) :
    ∑ w, f w = ∑ a, f (fun _ => a) := by
  classical
  have ho : rotateWord α n ^ (p ^ k) = 1 := by
    ext w i
    rw [rotateWord_pow, ← hn, Fin.natCast_eq_zero.mpr (dvd_refl n), add_zero]
    rfl
  have hzero := sum_support_eq_zero _ hp ho hM f hf
  let const : α → Fin n → α := fun a _ => a
  have hfix : (rotateWord α n).supportᶜ = univ.image const := by
    ext w
    rw [mem_compl, Perm.notMem_support, mem_image]
    constructor
    · intro hw
      refine ⟨w 0, mem_univ _, funext fun i => ?_⟩
      have e : ∀ l : ℕ, (rotateWord α n ^ l) w = w := by
        intro l
        exact Perm.pow_apply_eq_self_of_apply_eq_self hw l
      have hi := congrFun (e i.val) 0
      rw [rotateWord_pow, zero_add, Fin.cast_val_eq_self] at hi
      exact hi.symm
    · rintro ⟨a, _, rfl⟩
      rfl
  have hconst : Function.Injective const := fun _ _ h => congrFun h 0
  rw [← sum_add_sum_compl (rotateWord α n).support f, hzero, zero_add,
    hfix, sum_image hconst.injOn]

end Words

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {n p k : ℕ}

/-- The linear cyclic difference, with the first factor moved to the end. -/
def diff (K : Type*) [Field K] (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    TensorPower K n V →ₗ[K] TensorPower K n V :=
  LinearMap.id - (reindex K (fun _ => V) (finRotate n).symm).toLinearMap

theorem diff_tprod (v : Fin n → V) :
    diff K n V (tprod K v) = tprod K v - tprod K (v ∘ finRotate n) := by
  simp only [diff, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    reindex_tprod, Equiv.symm_symm, Function.comp_def]

theorem range_diff :
    LinearMap.range (diff K n V) = Submodule.span K
      (Set.range fun v : Fin n → V => tprod K v - tprod K (v ∘ finRotate n)) := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul, diff_tprod]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨v, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact ⟨tprod K v, diff_tprod v⟩

/-- The space of cyclic coinvariants. -/
abbrev Cyc (K : Type*) [Field K] (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :=
  TensorPower K n V ⧸ LinearMap.range (diff K n V)

def proj (K : Type*) [Field K] (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] :
    TensorPower K n V →ₗ[K] Cyc K n V :=
  (LinearMap.range (diff K n V)).mkQ

theorem proj_eq_iff (s t : TensorPower K n V) :
    proj K n V s = proj K n V t ↔ s - t ∈ LinearMap.range (diff K n V) :=
  Submodule.Quotient.eq _

theorem proj_rotate (v : Fin n → V) :
    proj K n V (tprod K (v ∘ finRotate n)) = proj K n V (tprod K v) :=
  ((proj_eq_iff _ _).mpr ⟨tprod K v, diff_tprod v⟩).symm

/-- Pure tensor with a single vector repeated n times. -/
def purePower (K : Type*) [Field K] (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
    (x : V) : TensorPower K n V := tprod K (fun _ => x)

theorem purePower_smul (a : K) (x : V) :
    purePower K n (a • x) = a ^ n • purePower K n x := by
  have h := (tprod K (s := fun _ : Fin n => V)).map_smul_univ (fun _ => a) (fun _ => x)
  simpa only [purePower, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Additivity for every p-power arity over any field of characteristic p. -/
theorem purePower_add [CharP K p] (hp : Nat.Prime p) (hn : n = p ^ k) (x y : V) :
    proj K n V (purePower K n (x + y)) =
      proj K n V (purePower K n x) + proj K n V (purePower K n y) := by
  haveI : NeZero n := ⟨hn.symm ▸ pow_ne_zero k hp.ne_zero⟩
  let m : MultilinearMap K (fun _ : Fin n => V) (Cyc K n V) :=
    (proj K n V).compMultilinearMap (tprod K)
  let g : Bool → V := fun i => cond i x y
  have hM : ∀ z : Cyc K n V, p • z = 0 := by
    intro z
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
  have h := sum_words (α := Bool) hp hn hM (fun w => m (fun i => g (w i)))
    (fun w => proj_rotate (K := K) (g ∘ w))
  rw [← m.map_sum (α := fun _ => Bool) (fun _ => g), Fintype.sum_bool, Fintype.sum_bool] at h
  exact h

/-- Semilinear version when the scalar field may be infinite. -/
def twisted (K : Type*) [Field K] (p k : ℕ) [CharP K p] [Fact p.Prime]
    (V : Type*) [AddCommGroup V] [Module K V] :
    V →ₛₗ[iterateFrobenius K p k] Cyc K (p ^ k) V where
  toFun x := proj K (p ^ k) V (purePower K (p ^ k) x)
  map_add' := purePower_add (k := k) (Fact.out : Nat.Prime p) rfl
  map_smul' a x := by rw [purePower_smul, map_smul]; rfl

/-- For general characteristic p the coordinates must be Frobenius-twisted. -/
theorem twisted_coordinates [CharP K p] [Fact p.Prime] (k : ℕ)
    (b : Module.Basis ι K V) (x : V) :
    proj K (p ^ k) V ((b.repr x).sum fun i a => a ^ (p ^ k) • purePower K (p ^ k) (b i)) =
    proj K (p ^ k) V (purePower K (p ^ k) x) := by
  have h := congrArg (twisted K p k V) (b.linearCombination_repr x)
  rw [Finsupp.linearCombination_apply, map_finsuppSum] at h
  simp only [map_finsuppSum, map_smul]
  simp only [map_smulₛₗ, iterateFrobenius_def] at h
  exact h

/-- Ambient diagonal linear map at any arity. -/
def diagonal (n : ℕ) (b : Module.Basis ι K V) : V →ₗ[K] TensorPower K n V :=
  b.constr K fun i => purePower K n (b i)

theorem diagonal_apply (b : Module.Basis ι K V) (x : V) :
    diagonal n b x = (b.repr x).sum fun i a => a • purePower K n (b i) :=
  b.constr_apply K _ x

/-- The same map in every slot. -/
def powerMap (n : ℕ) (j : V →ₗ[K] W) : TensorPower K n V →ₗ[K] TensorPower K n W :=
  PiTensorProduct.map (fun _ => j)

theorem powerMap_pure (j : V →ₗ[K] W) (x : V) :
    powerMap n j (purePower K n x) = purePower K n (j x) :=
  map_tprod _ _

theorem powerMap_diff (j : V →ₗ[K] W) (z : TensorPower K n V) :
    powerMap n j (diff K n V z) = diff K n W (powerMap n j z) := by
  simp only [diff, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub]
  unfold powerMap
  rw [map_reindex (fun _ => j) (finRotate n).symm z]

theorem powerMap_retract (j : V →ₗ[K] W) (r : W →ₗ[K] V)
    (hr : r.comp j = LinearMap.id) (z : TensorPower K n V) :
    powerMap n r (powerMap n j z) = z := by
  simp only [powerMap, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, hr,
    PiTensorProduct.map_id, LinearMap.id_apply]

/-- Cyclic coinvariants reflect equality along injections over fields, for any arity. -/
theorem reflect (j : V →ₗ[K] W) (hj : Function.Injective j) (z : TensorPower K n V) :
    powerMap n j z ∈ LinearMap.range (diff K n W) ↔ z ∈ LinearMap.range (diff K n V) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
    refine ⟨powerMap n r u, ?_⟩
    rw [← powerMap_diff, hu, powerMap_retract j r hr]
  · rintro ⟨u, rfl⟩
    exact ⟨powerMap n j u, (powerMap_diff j u).symm⟩

theorem reflect_eq (j : V →ₗ[K] W) (hj : Function.Injective j)
    (s t : TensorPower K n V) :
    proj K n W (powerMap n j s) = proj K n W (powerMap n j t) ↔
      proj K n V s = proj K n V t := by
  rw [proj_eq_iff, ← map_sub, reflect j hj, proj_eq_iff]

section FiniteField
variable [Fintype K]
local notation "q" => Fintype.card K

/-- The untwisted, basis-free linear map over F_q. -/
def qLinear (K : Type*) [Field K] [Fintype K] (V : Type*) [AddCommGroup V] [Module K V] :
    V →ₗ[K] Cyc K (Fintype.card K) V where
  toFun x := proj K _ V (purePower K _ x)
  map_add' x y := by
    obtain ⟨p, hchar, k, hp, hn⟩ := FiniteField.card' K
    exact purePower_add hp hn x y
  map_smul' a x := by rw [purePower_smul, FiniteField.pow_card, map_smul]; rfl

/-- The ambient linear diagonal and pure q-th tensor power agree in coinvariants. -/
theorem diagonal_eq_power (b : Module.Basis ι K V) (x : V) :
    proj K q V (diagonal q b x) = proj K q V (purePower K q x) := by
  have h : (proj K q V).comp (diagonal q b) = qLinear K V := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, diagonal, Module.Basis.constr_basis]
    rfl
  exact LinearMap.congr_fun h x

/-- A homogeneous linear constraint. Membership in the range can be witnessed
by one unconstrained ambient tensor. -/
def IsLift (b : Module.Basis ι K W) (j : V →ₗ[K] W) (x : V) (t : TensorPower K q V) : Prop :=
  powerMap q j t - diagonal q b (j x) ∈ LinearMap.range (diff K q W)

theorem isLift_iff (b : Module.Basis ι K W) (j : V →ₗ[K] W)
    (hj : Function.Injective j) (x : V) (t : TensorPower K q V) :
    IsLift b j x t ↔ t - purePower K q x ∈ LinearMap.range (diff K q V) := by
  rw [IsLift, ← proj_eq_iff, diagonal_eq_power, ← powerMap_pure,
    reflect_eq j hj, proj_eq_iff]

theorem pure_isLift (b : Module.Basis ι K W) (j : V →ₗ[K] W) (x : V) :
    IsLift b j x (purePower K q x) := by
  rw [IsLift, ← proj_eq_iff, diagonal_eq_power, powerMap_pure]

/-- The subspace version uses its canonical inclusion. -/
theorem subspace_lifts (b : Module.Basis ι K W) (P : Submodule K W) (x : P) :
    IsLift b P.subtype x (purePower K q x) ∧
      ∀ t u, IsLift b P.subtype x t → IsLift b P.subtype x u →
        t - u ∈ LinearMap.range (diff K q P) := by
  refine ⟨pure_isLift _ _ _, ?_⟩
  simp only [isLift_iff b P.subtype P.subtype_injective, ← proj_eq_iff]
  exact fun t u ht hu => ht.trans hu.symm

end FiniteField

section Products
variable {A : Type*} [Ring A] [Algebra K A]

/-- Linear span of additive commutators. This is a vector subspace. -/
def commSpace (K A : Type*) [Field K] [Ring A] [Algebra K A] : Submodule K A :=
  Submodule.span K (Set.range fun p : A × A => p.1 * p.2 - p.2 * p.1)

theorem comm_mem (a b : A) : a * b - b * a ∈ commSpace K A :=
  Submodule.subset_span ⟨(a,b), rfl⟩

/-- A scalar can be absorbed into one argument of a commutator. -/
theorem comm_change {F : Type*} [Field F] [Algebra F A] {a : A}
    (ha : a ∈ commSpace K A) : a ∈ commSpace F A := by
  suffices ∀ c : K, c • a ∈ commSpace F A by simpa only [one_smul] using this 1
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,v⟩, rfl⟩ := hx
    intro c
    change c • (u * v - v * u) ∈ commSpace F A
    rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact comm_mem _ _
  | zero => simp
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add]
    exact Submodule.add_mem _ (hx c) (hy c)
  | smul d x _ hx =>
    intro c
    rw [smul_smul]
    exact hx _

/-- The underlying commutator subgroup agrees over either scalar field. -/
theorem comm_change_iff {F : Type*} [Field F] [Algebra F A] (a : A) :
    a ∈ commSpace K A ↔ a ∈ commSpace F A := ⟨comm_change, comm_change⟩

/-- Ordered multiplication in an associative algebra. -/
def product (K : Type*) [Field K] (n : ℕ) (A : Type*) [Ring A] [Algebra K A] :
    TensorPower K n A →ₗ[K] A :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin K n A)

theorem product_tprod (v : Fin n → A) :
    product K n A (tprod K v) = (List.ofFn v).prod := by
  rw [product, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply]

theorem product_pure (x : A) :
    product K n A (purePower K n x) = x ^ n := by
  rw [purePower, product_tprod, List.ofFn_const, List.prod_replicate]

theorem product_diff_cons (a : A) (v : Fin n → A) :
    product K (n+1) A (diff K (n+1) A (tprod K (Fin.cons a v : Fin (n+1) → A))) =
      a * (List.ofFn v).prod - (List.ofFn v).prod * a := by
  rw [diff_tprod, map_sub, product_tprod, product_tprod, List.ofFn_cons, List.prod_cons]
  have e : (Fin.cons a v : Fin (n+1) → A) ∘ finRotate (n+1) = Fin.snoc v a :=
    (Fin.snoc_eq_cons_rotate v a).symm
  rw [e, List.ofFn_succ', List.prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Products of a rotation difference are in the commutator span. -/
theorem product_diff_mem (z : TensorPower K n A) :
    product K n A (diff K n A z) ∈ commSpace K A := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, map_smul]
    apply Submodule.smul_mem
    cases n with
    | zero =>
      rw [diff_tprod, finRotate_zero]
      simp
    | succ n =>
      obtain ⟨a, v, rfl⟩ := Fin.exists_cons f
      rw [product_diff_cons]
      exact comm_mem _ _
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy

/-- In arity at least two the entire commutator span is realized. Pad the
two factors of each commutator by units. -/
theorem image_diff (hn : 2 ≤ n) :
    (LinearMap.range (diff K n A)).map (product K n A) = commSpace K A := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact product_diff_mem z
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm] at hm
    subst n
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩, rfl⟩
    let v : Fin (m+1) → A := Fin.cons b (fun _ => 1)
    refine ⟨_, ⟨tprod K (Fin.cons a v : Fin (m+2) → A), rfl⟩, ?_⟩
    rw [product_diff_cons]
    simp [v]

/-- Multiplication followed by the additive quotient respects cyclic rotation. -/
def cyclicProduct (K : Type*) [Field K] (n : ℕ) (A : Type*) [Ring A] [Algebra K A] :
    Cyc K n A →ₗ[K] A ⧸ commSpace K A :=
  (LinearMap.range (diff K n A)).liftQ ((commSpace K A).mkQ.comp (product K n A)) (by
    rintro _ ⟨z, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (product_diff_mem z))

theorem cyclicProduct_proj (t : TensorPower K n A) :
    cyclicProduct K n A (proj K n A t) = (commSpace K A).mkQ (product K n A t) := rfl

/-- Even in a noncommutative algebra these powers are equal modulo commutators. -/
theorem mul_pow_sub_mem (a b : A) (m : ℕ) :
    (a * b) ^ m - (b * a) ^ m ∈ commSpace K A := by
  cases m with
  | zero => simp
  | succ m =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, mul_assoc, pow_succ (b * a),
      ← mul_assoc ((b * a) ^ m)]
    exact comm_mem _ _

/-- Any representative of the prescribed cyclic class gives the same product coset. -/
theorem prescribed_product_iff (hn : 2 ≤ n) (j : A →ₗ[K] W) (hj : Function.Injective j)
    (x y : A) (u : TensorPower K n W)
    (hu : proj K n W u = proj K n W (purePower K n (j x))) :
    (∃ t, powerMap n j t - u ∈ LinearMap.range (diff K n W) ∧ product K n A t = y) ↔
      y - x ^ n ∈ commSpace K A := by
  have ht (t : TensorPower K n A) : powerMap n j t - u ∈ LinearMap.range (diff K n W) ↔
      t - purePower K n x ∈ LinearMap.range (diff K n A) := by
    rw [← proj_eq_iff, hu, ← powerMap_pure, reflect_eq j hj, proj_eq_iff]
  simp only [ht]
  rw [← image_diff (K := K) (A := A) hn]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht, by rw [map_sub, product_pure]⟩
  · rintro ⟨u, hu, he⟩
    refine ⟨u + purePower K n x, by simpa only [add_sub_cancel_right], ?_⟩
    rw [map_add, product_pure, he, sub_add_cancel]

section Twisted
variable [CharP K p] [Fact p.Prime]

/-- The product theorem also works with Frobenius-twisted coordinates over
an arbitrary field of characteristic p. -/
theorem twisted_product_iff (hk : k ≠ 0) (b : Module.Basis ι K W) (j : A →ₗ[K] W)
    (hj : Function.Injective j) (x y : A) :
    (∃ t, powerMap (p ^ k) j t -
      (b.repr (j x)).sum (fun i a => a ^ (p ^ k) • purePower K (p ^ k) (b i)) ∈
        LinearMap.range (diff K (p ^ k) W) ∧ product K (p ^ k) A t = y) ↔
      y - x ^ (p ^ k) ∈ commSpace K A :=
  prescribed_product_iff (Nat.one_lt_pow hk (Fact.out : Nat.Prime p).one_lt)
    j hj x y _ (twisted_coordinates k b (j x))

def twistedClass (K : Type*) [Field K] (p k : ℕ) [CharP K p] [Fact p.Prime]
    (A : Type*) [Ring A] [Algebra K A] :
    A →ₛₗ[iterateFrobenius K p k] A ⧸ commSpace K A :=
  (cyclicProduct K (p ^ k) A).comp (twisted K p k A)

theorem twistedClass_apply (x : A) :
    twistedClass K p k A x = (commSpace K A).mkQ (x ^ (p ^ k)) := by
  change cyclicProduct K (p ^ k) A (proj K _ A (purePower K _ x)) = _
  rw [cyclicProduct_proj, product_pure]

/-- The semilinear power operation on the additive commutator quotient. -/
def twistedEnd (K : Type*) [Field K] (p k : ℕ) [CharP K p] [Fact p.Prime]
    (A : Type*) [Ring A] [Algebra K A] :
    (A ⧸ commSpace K A) →ₛₗ[iterateFrobenius K p k] A ⧸ commSpace K A :=
  (commSpace K A).liftQ (twistedClass K p k A) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩, rfl⟩
    change twistedClass K p k A (a * b - b * a) = 0
    rw [map_sub, sub_eq_zero, twistedClass_apply, twistedClass_apply]
    exact (Submodule.Quotient.eq _).mpr (mul_pow_sub_mem a b _))

theorem twistedEnd_apply (x : A) :
    twistedEnd K p k A ((commSpace K A).mkQ x) = (commSpace K A).mkQ (x ^ (p ^ k)) :=
  twistedClass_apply x

end Twisted

variable [Fintype K]
local notation "q" => Fintype.card K

/-- Exact projection of the linear relation, with no extra output slack.
Only an injective linear encoding j of the algebra in the ambient space is needed. -/
theorem product_iff (b : Module.Basis ι K W) (j : A →ₗ[K] W)
    (hj : Function.Injective j) (x y : A) :
    (∃ t, IsLift b j x t ∧ product K q A t = y) ↔ y - x ^ q ∈ commSpace K A :=
  prescribed_product_iff Fintype.one_lt_card j hj x y _ (diagonal_eq_power b (j x))

theorem product_ambiguity (b : Module.Basis ι K W) (j : A →ₗ[K] W)
    (hj : Function.Injective j) {x : A} {t u : TensorPower K q A}
    (ht : IsLift b j x t) (hu : IsLift b j x u) :
    product K q A t - product K q A u ∈ commSpace K A := by
  rw [isLift_iff b j hj, ← proj_eq_iff] at ht hu
  obtain ⟨z,hz⟩ := (proj_eq_iff _ _).mp (ht.trans hu.symm)
  rw [← map_sub, ← hz]
  exact product_diff_mem z

/-- Additive q-th powering on representatives, valued in A/[A,A]. -/
def qClass (K : Type*) [Field K] [Fintype K] (A : Type*) [Ring A] [Algebra K A] :
    A →ₗ[K] A ⧸ commSpace K A :=
  (cyclicProduct K (Fintype.card K) A).comp (qLinear K A)

theorem qClass_apply (x : A) :
    qClass K A x = (commSpace K A).mkQ (x ^ q) := by
  change cyclicProduct K q A (proj K q A (purePower K q x)) = _
  rw [cyclicProduct_proj, product_pure]

theorem qClass_kills_comm : commSpace K A ≤ LinearMap.ker (qClass K A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩, rfl⟩
  change qClass K A (a * b - b * a) = 0
  rw [map_sub, sub_eq_zero, qClass_apply, qClass_apply]
  exact (Submodule.Quotient.eq _).mpr (mul_pow_sub_mem a b q)

/-- The linear endomorphism on the additive quotient. -/
def qEnd (K : Type*) [Field K] [Fintype K] (A : Type*) [Ring A] [Algebra K A] :
    Module.End K (A ⧸ commSpace K A) :=
  (commSpace K A).liftQ (qClass K A) qClass_kills_comm

theorem qEnd_apply (x : A) :
    qEnd K A ((commSpace K A).mkQ x) = (commSpace K A).mkQ (x ^ q) :=
  qClass_apply x

theorem qEnd_pow (x : A) (m : ℕ) :
    (qEnd K A ^ m) ((commSpace K A).mkQ x) = (commSpace K A).mkQ (x ^ (q ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, qEnd_apply, pow_succ, pow_mul]

theorem qEnd_pow_ker (x : A) (m : ℕ) :
    (commSpace K A).mkQ x ∈ LinearMap.ker (qEnd K A ^ m) ↔ x ^ (q ^ m) ∈ commSpace K A := by
  rw [LinearMap.mem_ker, qEnd_pow, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The preimage of the image of F-I under the additive quotient. -/
def H (K : Type*) [Field K] [Fintype K] (A : Type*) [Ring A] [Algebra K A] : Submodule K A :=
  (LinearMap.range (qEnd K A - LinearMap.id)).comap (commSpace K A).mkQ

theorem mem_H_iff (a : A) :
    a ∈ H K A ↔ ∃ x : A, (commSpace K A).mkQ (x + a) =
      qEnd K A ((commSpace K A).mkQ x) := by
  change (∃ z, qEnd K A z - z = (commSpace K A).mkQ a) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := (commSpace K A).mkQ_surjective z
    refine ⟨x, ?_⟩
    rw [map_add, ← hz, add_sub_cancel]
  · rintro ⟨x, hx⟩
    refine ⟨(commSpace K A).mkQ x, ?_⟩
    rw [← hx, map_add, add_sub_cancel_left]

theorem mem_H_pow (a : A) :
    a ∈ H K A ↔ ∃ x : A, x + a - x ^ q ∈ commSpace K A := by
  rw [mem_H_iff]
  simp only [qEnd_apply]
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]

theorem mem_H_diff (a : A) :
    a ∈ H K A ↔ ∃ x : A, (commSpace K A).mkQ a = (commSpace K A).mkQ (x ^ q - x) := by
  rw [mem_H_iff]
  apply exists_congr
  intro x
  rw [qEnd_apply, map_add, map_sub, eq_sub_iff_add_eq, add_comm]

end Products

section Slots
variable {U : Type*} [AddCommGroup U] [Module K U]

/-- A fixed codomain W × U accommodates both the identity and L. Only
the specified slot contains L. -/
def slotFamily (L : W →ₗ[K] U) (i a : Fin n) : W →ₗ[K] W × U :=
  if a = i then (LinearMap.inr K W U).comp L else LinearMap.inl K W U

def slot (L : W →ₗ[K] U) (i : Fin n) :
    TensorPower K n W →ₗ[K] TensorPower K n (W × U) :=
  PiTensorProduct.map (slotFamily L i)

/-- Varying L changes only one factor of each slot map. -/
def slotLinear (K W U : Type*) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] (i : Fin n) :
    (W →ₗ[K] U) →ₗ[K] TensorPower K n W →ₗ[K] TensorPower K n (W × U) :=
  ((PiTensorProduct.mapMultilinear K (fun _ : Fin n => W) (fun _ => W × U)).toLinearMap
    (fun _ => LinearMap.inl K W U) i).comp (LinearMap.compRight K (LinearMap.inr K W U))

theorem slot_eq (L : W →ₗ[K] U) (i : Fin n) :
    slot L i = slotLinear K W U i L := by
  change PiTensorProduct.map (slotFamily L i) = PiTensorProduct.map
    (Function.update (fun _ => LinearMap.inl K W U) i ((LinearMap.inr K W U).comp L))
  congr 1
  funext a
  by_cases ha : a = i <;> simp [ha, slotFamily]

theorem slot_powerMap (j : V →ₗ[K] W) (L : W →ₗ[K] U)
    (h : LinearMap.range j ≤ LinearMap.ker L) (i : Fin n) (t : TensorPower K n V) :
    slot L i (powerMap n j t) = 0 := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, map_smul, powerMap, slot, map_tprod, map_tprod]
    have hzero : L (j (v i)) = 0 := h ⟨v i, rfl⟩
    rw [MultilinearMap.map_coord_zero _ i (by simp [slotFamily, hzero]), smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- Postcomposing a vanishing slot equation allows arbitrary maps in the other slots. -/
theorem map_zero_of_slot (L : W →ₗ[K] U) (i : Fin n) (t : TensorPower K n W)
    (h : slot L i t = 0) (f : Fin n → W →ₗ[K] W)
    (B : U →ₗ[K] W) (hi : f i = B.comp L) :
    PiTensorProduct.map f t = 0 := by
  let g : Fin n → W × U →ₗ[K] W := fun a => (f a).coprod B
  have he : (fun a => (g a).comp (slotFamily L i a)) = f := by
    funext a
    apply LinearMap.ext
    intro w
    by_cases ha : a = i
    · subst a
      simp [g, slotFamily, hi]
    · simp [g, slotFamily, ha]
  have hcomp := PiTensorProduct.map_comp g (slotFamily L i)
  rw [he] at hcomp
  rw [hcomp, LinearMap.comp_apply]
  change PiTensorProduct.map g (slot L i t) = _
  rw [h, map_zero]

/-- Elementary factorization through the image of a linear map. -/
theorem factors (L : W →ₗ[K] U) (D : W →ₗ[K] V) (h : LinearMap.ker L ≤ LinearMap.ker D) :
    ∃ B : U →ₗ[K] V, B.comp L = D := by
  let F := ((LinearMap.ker L).liftQ D h).comp L.quotKerEquivRange.symm.toLinearMap
  obtain ⟨B, hB⟩ := F.exists_extend
  refine ⟨B, LinearMap.ext fun w => ?_⟩
  have e := LinearMap.congr_fun hB (⟨L w, ⟨w, rfl⟩⟩ : LinearMap.range L)
  simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image] at e
  exact e

/-- This splitting is an existence argument only. Its maps do not enter the equations. -/
theorem split_exact (j : V →ₗ[K] W) (hj : Function.Injective j) (L : W →ₗ[K] U)
    (h : LinearMap.range j = LinearMap.ker L) :
    ∃ (r : W →ₗ[K] V) (B : U →ₗ[K] W), j.comp r + B.comp L = LinearMap.id := by
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have hk : LinearMap.ker L ≤ LinearMap.ker (LinearMap.id - j.comp r) := by
    rw [← h]
    rintro _ ⟨v, rfl⟩
    have hv : r (j v) = v := LinearMap.congr_fun hr v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      hv, sub_self]
  obtain ⟨B, hB⟩ := factors L _ hk
  exact ⟨r, B, by rw [hB, add_sub_cancel]⟩

/-- Simultaneous kernel equations in every slot give exactly the image
of the tensor power of the kernel. This works for any arity. -/
theorem slots_iff (j : V →ₗ[K] W) (hj : Function.Injective j) (L : W →ₗ[K] U)
    (h : LinearMap.range j = LinearMap.ker L) (t : TensorPower K n W) :
    (∀ i, slot L i t = 0) ↔ t ∈ LinearMap.range (powerMap n j) := by
  constructor
  · intro ht
    obtain ⟨r, B, hB⟩ := split_exact j hj L h
    let f : Fin n → W →ₗ[K] W := fun _ => j.comp r
    let g : Fin n → W →ₗ[K] W := fun _ => B.comp L
    have he : f + g = fun _ => LinearMap.id := funext fun _ => hB
    have hh := LinearMap.congr_fun ((PiTensorProduct.mapMultilinear K
      (fun _ : Fin n => W) (fun _ => W)).map_add_univ f g) t
    rw [he] at hh
    change PiTensorProduct.map (fun _ : Fin n => (LinearMap.id : W →ₗ[K] W)) t =
      (∑ s : Finset (Fin n), PiTensorProduct.map (s.piecewise f g)) t at hh
    rw [PiTensorProduct.map_id, LinearMap.id_apply, LinearMap.sum_apply,
      Finset.sum_eq_single Finset.univ] at hh
    · rw [Finset.piecewise_univ] at hh
      refine ⟨powerMap n r t, ?_⟩
      rw [powerMap, powerMap, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      exact hh.symm
    · intro s _ hs
      obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hs)
      exact map_zero_of_slot L i t (ht i) _ B (s.piecewise_eq_of_notMem f g hi)
    · simp
  · rintro ⟨u, rfl⟩ i
    exact slot_powerMap j L h.le i u

theorem kernel_slots (L : W →ₗ[K] U) (t : TensorPower K n W) :
    (∀ i, slot L i t = 0) ↔ t ∈ LinearMap.range (powerMap n (LinearMap.ker L).subtype) :=
  slots_iff _ (LinearMap.ker L).subtype_injective L (Submodule.range_subtype _) t

end Slots

section Ambient

variable {A R U : Type*} [Ring A] [Algebra K A] [Ring R] [Algebra K R]
  [AddCommGroup U] [Module K U]

/-- Ordered multiplication commutes with encoding the small algebra. -/
theorem product_powerMap (j : A →ₐ[K] R) (t : TensorPower K n A) :
    product K n R (powerMap n j.toLinearMap t) = j (product K n A t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul, map_smul, map_smul, map_smul, powerMap, map_tprod, product_tprod,
      product_tprod, map_list_prod, List.map_ofFn]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Fintype K]
local notation "q" => Fintype.card K
local notation "T" => TensorPower K (Fintype.card K) R

/-- One homogeneous system on (input, output, lift, rotation witness). Every
coefficient is defined from the ambient algebra R, its basis b and the map L. -/
def stepMap (b : Module.Basis ι K R) (L : R →ₗ[K] U) :
    (R × R × T × T) →ₗ[K] U × (Fin q → TensorPower K q (R × U)) × T × R :=
  let X := LinearMap.fst K R (R × T × T)
  let Y := (LinearMap.fst K R (T × T)).comp (LinearMap.snd K R (R × T × T))
  let Z := (LinearMap.snd K R (T × T)).comp (LinearMap.snd K R (R × T × T))
  let D := (LinearMap.fst K T T).comp Z
  let C := (LinearMap.snd K T T).comp Z
  (L.comp X).prod ((LinearMap.pi (fun i : Fin q => (slot L i).comp D)).prod
    ((D - (diagonal q b).comp X - (diff K q R).comp C).prod ((product K q R).comp D - Y)))

theorem stepMap_eq_zero_iff (b : Module.Basis ι K R) (L : R →ₗ[K] U)
    (x y : R) (t z : T) :
    stepMap b L (x, y, t, z) = 0 ↔
      L x = 0 ∧ (∀ i, slot L i t = 0) ∧ t - diagonal q b x = diff K q R z ∧
        product K q R t = y := by
  change (L x, (fun i => slot L i t), t - diagonal q b x - diff K q R z,
    product K q R t - y) = (0, 0, 0, 0) ↔ _
  simp only [Prod.mk.injEq, funext_iff, Pi.zero_apply, sub_eq_zero]

/-- With the ambient algebra and basis fixed the system depends affinely on L. -/
theorem stepMap_affine (b : Module.Basis ι K R) :
    ∃ D : (R →ₗ[K] U) →ₗ[K] (R × R × T × T) →ₗ[K]
        U × (Fin q → TensorPower K q (R × U)) × T × R,
      ∀ L, stepMap b L = stepMap b (0 : R →ₗ[K] U) + D L := by
  have hd (L : R →ₗ[K] U) (x y : R) (t z : T) :
      (stepMap b L - stepMap b (0 : R →ₗ[K] U)) (x, y, t, z) =
        (L x, (fun i : Fin q => slotLinear K R U i L t), 0, 0) := by
    change (L x - (0 : R →ₗ[K] U) x, (fun i => slot L i t - slot (0 : R →ₗ[K] U) i t),
      (t - diagonal q b x - diff K q R z) - (t - diagonal q b x - diff K q R z),
      (product K q R t - y) - (product K q R t - y)) = _
    simp [slot_eq]
  refine ⟨{ toFun := fun L => stepMap b L - stepMap b (0 : R →ₗ[K] U)
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro L M
    apply LinearMap.ext
    rintro ⟨x,y,t,z⟩
    rw [LinearMap.add_apply, hd, hd, hd]
    simp [Pi.add_def]
  · intro c L
    apply LinearMap.ext
    rintro ⟨x,y,t,z⟩
    rw [LinearMap.smul_apply, hd, hd]
    simp [Pi.smul_def]
  · intro L
    change stepMap b L = stepMap b (0 : R →ₗ[K] U) +
      (stepMap b L - stepMap b (0 : R →ₗ[K] U))
    apply LinearMap.ext
    intro v
    rw [LinearMap.add_apply, LinearMap.sub_apply, add_sub_cancel]

/-- Project the kernel of the explicitly given step map. -/
def Step (b : Module.Basis ι K R) (L : R →ₗ[K] U) (x y : R) : Prop :=
  ∃ t z, stepMap b L (x, y, t, z) = 0

/-- Replace the input/output pair by (difference, input). -/
def pack : Module.End K (R × R × T × T) :=
  let D := LinearMap.fst K R (R × T × T)
  let Z := LinearMap.snd K R (R × T × T)
  let X := (LinearMap.fst K R (T × T)).comp Z
  X.prod ((X + D).prod ((LinearMap.snd K R (T × T)).comp Z))

/-- Single-step system for H. Its first variable is the tested difference. -/
def hMap (b : Module.Basis ι K R) (L : R →ₗ[K] U) :
    (R × R × T × T) →ₗ[K] U × (Fin q → TensorPower K q (R × U)) × T × R :=
  (stepMap b L).comp (pack (K := K) (R := R))

theorem hMap_affine (b : Module.Basis ι K R) :
    ∃ D : (R →ₗ[K] U) →ₗ[K] (R × R × T × T) →ₗ[K]
        U × (Fin q → TensorPower K q (R × U)) × T × R,
      ∀ L, hMap b L = hMap b (0 : R →ₗ[K] U) + D L := by
  obtain ⟨D, hD⟩ := stepMap_affine (U := U) b
  refine ⟨(LinearMap.lcomp K _ (pack (K := K) (R := R))).comp D, fun L => ?_⟩
  rw [hMap, hD L, LinearMap.add_comp]
  rfl

theorem hMap_iff_step (b : Module.Basis ι K R) (L : R →ₗ[K] U) (d : R) :
    (∃ w, hMap b L (d, w) = 0) ↔ ∃ x, Step b L x (x + d) := by
  constructor
  · rintro ⟨⟨x,t,z⟩, hw⟩
    exact ⟨x, t, z, hw⟩
  · rintro ⟨x, t, z, hw⟩
    exact ⟨(x,t,z), hw⟩

variable (b : Module.Basis ι K R) (L : R →ₗ[K] U)
  (j : A →ₐ[K] R) (hj : Function.Injective j)
  (h : LinearMap.range j.toLinearMap = LinearMap.ker L)

include hj h in
/-- Correctness on an encoded input, allowing any ambient output. -/
theorem step_iff (x : A) (y : R) :
    Step b L (j x) y ↔ ∃ a : A, j a = y ∧
      (commSpace K A).mkQ a = qEnd K A ((commSpace K A).mkQ x) := by
  rw [qEnd_apply]
  simp only [Step, stepMap_eq_zero_iff, slots_iff j.toLinearMap hj L h,
    Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← product_iff b j.toLinearMap hj]
  constructor
  · rintro ⟨_, z, _, ⟨t, rfl⟩, he, hy⟩
    rw [product_powerMap] at hy
    exact ⟨_, hy, t, ⟨z, he.symm⟩, rfl⟩
  · rintro ⟨_, rfl, t, ⟨z, hz⟩, rfl⟩
    exact ⟨powerMap q j.toLinearMap t, z, h.le ⟨x, rfl⟩,
      ⟨t, rfl⟩, hz.symm, product_powerMap j t⟩

include hj h in
/-- Projecting this single homogeneous system gives the encoded H exactly. -/
theorem hMap_iff (d : R) :
    (∃ w, hMap b L (d, w) = 0) ↔ d ∈ (H K A).map j.toLinearMap := by
  rw [hMap_iff_step]
  constructor
  · rintro ⟨x, hx⟩
    have hxker : x ∈ LinearMap.ker L := by
      obtain ⟨t,z,he⟩ := hx
      exact ((stepMap_eq_zero_iff b L _ _ _ _).mp he).1
    obtain ⟨a, rfl⟩ := h.ge hxker
    obtain ⟨c, hc, he⟩ := (step_iff b L j hj h a _).mp hx
    refine ⟨c - a, (mem_H_iff _).mpr ⟨a, ?_⟩, ?_⟩
    · rwa [add_sub_cancel]
    · change j (c - a) = d
      change j c = j a + d at hc
      rw [map_sub, hc, add_sub_cancel_left]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx⟩ := (mem_H_iff _).mp ha
    exact ⟨j x, (step_iff b L j hj h _ _).mpr ⟨x+a, map_add j x a, hx⟩⟩

/-- A chain of homogeneous systems, sharing each output with the next input. -/
def Steps : ℕ → R → R → Prop
  | 0, x, y => x = y
  | m+1, x, y => ∃ z, Step b L x z ∧ Steps m z y

theorem steps_succ (m : ℕ) (x y : R) :
    Steps b L (m+1) x y ↔ ∃ z, Step b L x z ∧ Steps b L m z y := Iff.rfl

include hj h in
/-- The output set of every positive length chain is exactly one
commutator coset in the smaller algebra, embedded in R. -/
theorem steps_iff (m : ℕ) (x : A) (y : R) :
    Steps b L (m+1) (j x) y ↔ ∃ a : A, j a = y ∧
      (commSpace K A).mkQ a = (qEnd K A ^ (m+1)) ((commSpace K A).mkQ x) := by
  induction m generalizing x with
  | zero =>
    simpa [Steps] using step_iff b L j hj h x y
  | succ m ih =>
    rw [steps_succ, pow_succ _ (m+1), Module.End.mul_apply]
    constructor
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨u, rfl, hu⟩ := (step_iff b L j hj h x z).mp hz
      rw [← hu]
      exact (ih u).mp hzy
    · intro hy
      refine ⟨j (x ^ q), (step_iff b L j hj h _ _).mpr
        ⟨_, rfl, (qEnd_apply x).symm⟩, (ih _).mpr ?_⟩
      rwa [qEnd_apply] at hy

include hj h in
/-- Fully ambient test. The input is arbitrary and the final output is zero.
No commutator variable or basis for A is used on the left. -/
theorem steps_zero_iff (m : ℕ) (x : R) :
    Steps b L (m+1) x 0 ↔ ∃ a : A, j a = x ∧ a ^ (q ^ (m+1)) ∈ commSpace K A := by
  constructor
  · intro hs
    obtain ⟨_, ⟨t, z, he⟩, _⟩ := (steps_succ b L m x 0).mp hs
    have hx : x ∈ LinearMap.ker L := ((stepMap_eq_zero_iff b L _ _ _ _).mp he).1
    obtain ⟨a, rfl⟩ := h.ge hx
    obtain ⟨c, hc, e⟩ := (steps_iff b L j hj h m a 0).mp hs
    have hc0 := hj (hc.trans (map_zero j).symm)
    rw [hc0, map_zero, qEnd_pow] at e
    exact ⟨a, rfl, (Submodule.Quotient.mk_eq_zero _).mp e.symm⟩
  · rintro ⟨a, rfl, ha⟩
    refine (steps_iff b L j hj h m a 0).mpr ⟨0, map_zero j, ?_⟩
    rw [map_zero, qEnd_pow]
    exact ((Submodule.Quotient.mk_eq_zero _).mpr ha).symm

end Ambient

section Prime

variable {p : ℕ} [Fact p.Prime] {A R U : Type*} [Ring A] [Ring R] [AddCommGroup U]
  [Algebra (ZMod p) A] [Algebra (ZMod p) R] [Module (ZMod p) U]

/-- Restricting scalars permits a p-slot system. The commutator span can
still be taken over the larger field K. The image here uses p-th powering. -/
theorem hMap_prime_iff [Algebra K A] (b : Module.Basis ι (ZMod p) R)
    (L : R →ₗ[ZMod p] U) (j : A →ₐ[ZMod p] R) (hj : Function.Injective j)
    (h : LinearMap.range j.toLinearMap = LinearMap.ker L) (d : R) :
    (∃ w, hMap b L (d, w) = 0) ↔
    ∃ a x : A, j a = d ∧ x + a - x ^ p ∈ commSpace K A := by
  rw [hMap_iff b L j hj h]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx⟩ := (mem_H_pow _).mp ha
    rw [ZMod.card] at hx
    exact ⟨a, x, rfl, comm_change hx⟩
  · rintro ⟨a, x, rfl, hx⟩
    refine ⟨a, (mem_H_pow _).mpr ⟨x, ?_⟩, rfl⟩
    rw [ZMod.card]
    exact comm_change hx

end Prime

section Restriction

/-! Restriction of scalars for the multiplier test. The two H spaces can
differ. Taking all scalar multiples on the smaller-field side recovers
the larger-field space. Neither separability nor a block decomposition is
needed in this argument. -/

open Finset
variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [Algebra K A]

theorem mk_change {a b : A} (h : (commSpace F A).mkQ a = (commSpace F A).mkQ b) :
    (commSpace K A).mkQ a = (commSpace K A).mkQ b :=
  (Submodule.Quotient.eq _).mpr (comm_change ((Submodule.Quotient.eq _).mp h))

variable [Fintype F] [Fintype K] {d : ℕ}
local notation "s" => Fintype.card F
local notation "q" => Fintype.card K

theorem mem_H_smaller (hd : q = s ^ d) {a : A} (ha : a ∈ H K A) : a ∈ H F A := by
  obtain ⟨x, hx⟩ := (mem_H_diff _).mp ha
  refine (mem_H_diff _).mpr ⟨∑ i ∈ range d, x ^ (s ^ i), ?_⟩
  rw [hd] at hx
  rw [mk_change (K := F) hx, map_sub, map_sub, ← qEnd_apply, map_sum, map_sum,
    ← sum_sub_distrib]
  have he (i : ℕ) : qEnd F A ((commSpace F A).mkQ (x ^ (s ^ i))) =
      (commSpace F A).mkQ (x ^ (s ^ (i+1))) := by
    rw [qEnd_apply, pow_succ s, pow_mul]
  simp_rw [he]
  rw [sum_range_sub (fun i => (commSpace F A).mkQ (x ^ (s ^ i)))]
  simp

/-- The sum of d consecutive Frobenius powers telescopes modulo commutators. -/
theorem sum_mem_H_larger (hd : q = s ^ d) {a : A} (ha : a ∈ H F A) :
    (∑ i ∈ range d, a ^ (s ^ i)) ∈ H K A := by
  obtain ⟨x, hx⟩ := (mem_H_diff _).mp ha
  refine (mem_H_diff _).mpr ⟨x, ?_⟩
  rw [hd]
  apply mk_change (F := F)
  have he (i : ℕ) : (commSpace F A).mkQ (a ^ (s ^ i)) =
      (commSpace F A).mkQ (x ^ (s ^ (i+1))) - (commSpace F A).mkQ (x ^ (s ^ i)) := by
    rw [← qEnd_pow, hx, map_sub, map_sub, qEnd_pow, qEnd_pow, ← pow_mul, pow_succ' s]
  rw [map_sum, map_sub]
  simp_rw [he]
  rw [sum_range_sub (fun i => (commSpace F A).mkQ (x ^ (s ^ i)))]
  simp

/-- Extract the first term by a weighted sum over the nonzero scalars.
This uses no division by the extension degree. -/
theorem weighted_sum [DecidableEq K] {n : ℕ} (hn : 1 < n) (hd : q = n ^ d) (a : A) :
    (∑ u : Kˣ, (u : K)⁻¹ • (∑ i ∈ range d, ((u : K) • a) ^ (n ^ i))) = -a := by
  classical
  have hdpos : 0 < d := by
    by_contra! h
    have := Fintype.one_lt_card (α := K)
    rw [hd, Nat.eq_zero_of_le_zero h, pow_zero] at this
    exact lt_irrefl _ this
  have hu (u : Kˣ) (i : ℕ) : (u : K)⁻¹ * (u : K) ^ (n ^ i) = (u : K) ^ (n ^ i - 1) := by
    have hp : 0 < n ^ i := pow_pos (Nat.zero_lt_of_lt hn) _
    calc
      _ = (u : K)⁻¹ * ((u : K) * (u : K) ^ (n ^ i - 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel hp]
      _ = _ := inv_mul_cancel_left₀ u.ne_zero _
  simp_rw [Finset.smul_sum, smul_pow, smul_smul, hu]
  rw [sum_comm, sum_eq_single 0]
  · rw [← Finset.sum_smul, FiniteField.sum_pow_units]
    simp
  · intro i hi hi0
    have h1 : 1 < n ^ i := Nat.one_lt_pow hi0 hn
    have h2 : n ^ i < q := hd ▸ Nat.pow_lt_pow_right hn (mem_range.mp hi)
    have hnd : ¬ q - 1 ∣ n ^ i - 1 := by
      intro hv
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hv
      omega
    rw [← Finset.sum_smul, FiniteField.sum_pow_units, if_neg hnd, zero_smul]
  · exact fun h => (h (mem_range.mpr hdpos)).elim

/-- Exact change-of-scalars criterion for H. -/
theorem mem_H_iff_all_smul (hd : q = s ^ d) (a : A) :
    a ∈ H K A ↔ ∀ c : K, c • a ∈ H F A := by
  classical
  refine ⟨fun c r => mem_H_smaller hd ((H K A).smul_mem r c), ?_⟩
  intro h
  have hneg : -a ∈ H K A := by
    rw [← weighted_sum Fintype.one_lt_card hd]
    exact Submodule.sum_mem _ fun u _ =>
      (H K A).smul_mem _ (sum_mem_H_larger hd (h (u : K)))
  simpa using hneg

/-- In particular the universal multiplier condition is unchanged by
restriction to the prime field. -/
theorem multiplier_change_iff (hd : q = s ^ d) (x : A) :
    (∀ y : A, x * y ∈ H K A) ↔ ∀ y : A, x * y ∈ H F A := by
  refine ⟨fun h y => mem_H_smaller hd (h y), fun h y => ?_⟩
  rw [mem_H_iff_all_smul hd]
  intro c
  rw [← mul_smul_comm]
  exact h _

end Restriction

section Elimination

variable {U Z D : Type*} [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]
  [AddCommGroup D] [Module K D]

/-- Choose a linear preimage on the range, then extend it to the codomain. -/
theorem partial_inverse (f : Z →ₗ[K] D) :
    ∃ r : D →ₗ[K] Z, ∀ z, f (r (f z)) = f z := by
  obtain ⟨g, hg⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r, hr⟩ := g.exists_extend
  refine ⟨r, fun z => ?_⟩
  have e : r (f z) = g (f.rangeRestrict z) := LinearMap.congr_fun hr (f.rangeRestrict z)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict z))

/-- Simultaneous linear witnesses for a projected kernel over another kernel.
The universal quantifier is replaced by equality of linear maps. -/
theorem forall_kernel_iff (L : W →ₗ[K] U) (G : V × Z →ₗ[K] D) (M : W →ₗ[K] V) :
    (∀ y, L y = 0 → ∃ z, G (M y, z) = 0) ↔
      ∃ (P : W →ₗ[K] Z) (B : U →ₗ[K] D), G.comp (M.prod P) = B.comp L := by
  constructor
  · intro h
    let f := G.comp (LinearMap.inr K V Z)
    let g := (G.comp (LinearMap.inl K V Z)).comp M
    obtain ⟨r, hr⟩ := partial_inverse f
    let P := r.comp (-g)
    have hker : LinearMap.ker L ≤ LinearMap.ker (G.comp (M.prod P)) := by
      intro y hy
      obtain ⟨z, hz⟩ := h y hy
      have he (w : Z) : g y + f w = G (M y, w) := by
        change G (M y, 0) + G (0, w) = _
        rw [← map_add]
        simp
      have hf : -g y = f z := neg_eq_of_add_eq_zero_right ((he z).trans hz)
      change G (M y, r (-g y)) = 0
      rw [← he, hf, hr, he, hz]
    obtain ⟨B,hB⟩ := factors L _ hker
    exact ⟨P, B, hB.symm⟩
  · rintro ⟨P, B, he⟩ y hy
    refine ⟨P y, ?_⟩
    change (G.comp (M.prod P)) y = 0
    rw [he, LinearMap.comp_apply, hy, map_zero]

variable {R : Type*} [Ring R] [Algebra K R]

/-- Test x in ker L and the map identity G(x·-, P-) = B ∘ L.
The variables x, P and B occur linearly. -/
def multiplierMap (L : R →ₗ[K] U) (G : R × Z →ₗ[K] D) :
    (R × (R →ₗ[K] Z) × (U →ₗ[K] D)) →ₗ[K] U × (R →ₗ[K] D) where
  toFun v := (L v.1, G.comp ((LinearMap.mul K R v.1).prod v.2.1) - v.2.2.comp L)
  map_add' := by
    rintro ⟨x, P, B⟩ ⟨x', P', B'⟩
    refine Prod.ext (map_add L _ _) (LinearMap.ext fun y => ?_)
    change G ((x + x') * y, P y + P' y) - (B (L y) + B' (L y)) =
      G (x * y, P y) - B (L y) + (G (x' * y, P' y) - B' (L y))
    rw [add_mul, ← Prod.mk_add_mk, map_add, sub_add_sub_comm]
  map_smul' := by
    rintro c ⟨x, P, B⟩
    refine Prod.ext (map_smul L _ _) (LinearMap.ext fun y => ?_)
    change G ((c • x) * y, c • P y) - c • B (L y) =
      c • (G (x * y, P y) - B (L y))
    rw [smul_mul_assoc, ← Prod.smul_mk, map_smul, smul_sub]

theorem multiplierMap_iff (L : R →ₗ[K] U) (G : R × Z →ₗ[K] D) (x : R) :
    (∃ w, multiplierMap L G (x,w) = 0) ↔
      L x = 0 ∧ ∀ y, L y = 0 → ∃ z, G (x * y, z) = 0 := by
  have e (P : R →ₗ[K] Z) (B : U →ₗ[K] D) :
      multiplierMap L G (x,P,B) = 0 ↔
      L x = 0 ∧ G.comp ((LinearMap.mul K R x).prod P) = B.comp L := by
    change (L x, G.comp ((LinearMap.mul K R x).prod P) - B.comp L) = (0,0) ↔ _
    rw [Prod.mk.injEq, sub_eq_zero]
  constructor
  · rintro ⟨⟨P,B⟩, h⟩
    obtain ⟨hx,he⟩ := (e P B).mp h
    exact ⟨hx, (forall_kernel_iff L G (LinearMap.mul K R x)).mpr ⟨P,B,he⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨P,B,he⟩ := (forall_kernel_iff L G (LinearMap.mul K R x)).mp hy
    exact ⟨(P,B), (e P B).mpr ⟨hx,he⟩⟩

/-- The coefficient map itself is linear in the pair (L,G). -/
def multiplierCoeffs :
    ((R →ₗ[K] U) × (R × Z →ₗ[K] D)) →ₗ[K]
      (R × (R →ₗ[K] Z) × (U →ₗ[K] D)) →ₗ[K] U × (R →ₗ[K] D) where
  toFun v := multiplierMap v.1 v.2
  map_add' := by
    rintro ⟨L,G⟩ ⟨L',G'⟩
    apply LinearMap.ext
    rintro ⟨x,P,B⟩
    refine Prod.ext rfl (LinearMap.ext fun y => ?_)
    change G (x * y, P y) + G' (x * y, P y) - B (L y + L' y) =
      G (x * y, P y) - B (L y) + (G' (x * y, P y) - B (L' y))
    rw [map_add, sub_add_sub_comm]
  map_smul' := by
    rintro c ⟨L,G⟩
    apply LinearMap.ext
    rintro ⟨x,P,B⟩
    refine Prod.ext rfl (LinearMap.ext fun y => ?_)
    change c • G (x * y, P y) - B (c • L y) = c • (G (x * y, P y) - B (L y))
    rw [map_smul, smul_sub]

variable [Fintype K] {A : Type*} [Ring A] [Algebra K A]

local notation "T" => TensorPower K (Fintype.card K) R
local notation "Out" => U × (Fin (Fintype.card K) → TensorPower K (Fintype.card K) (R × U)) × T × R

/-- The full one-step test is affine in L, including the auxiliary map variables. -/
theorem multiplier_H_affine (b : Module.Basis ι K R) :
    ∃ C : (R →ₗ[K] U) →ₗ[K] (R × (R →ₗ[K] R × T × T) × (U →ₗ[K] Out)) →ₗ[K]
        U × (R →ₗ[K] Out),
      ∀ L, multiplierMap L (hMap b L) =
        multiplierMap (0 : R →ₗ[K] U) (hMap b 0) + C L := by
  obtain ⟨D', hD'⟩ := hMap_affine (U := U) b
  refine ⟨multiplierCoeffs.comp (LinearMap.id.prod D'), fun L => ?_⟩
  have he : (L, hMap b L) = ((0 : R →ₗ[K] U), hMap b (0 : R →ₗ[K] U)) + (L, D' L) := by
    rw [Prod.mk_add_mk, zero_add, hD' L]
  exact (congrArg (multiplierCoeffs (R := R) (Z := R × T × T) (D := Out)) he).trans
    (map_add _ _ _)

/-- Final projected kernel of the tensor construction. Its right side is
the algebraic multiplier criterion, prior to any radical identification. -/
theorem multiplier_H_iff (b : Module.Basis ι K R) (L : R →ₗ[K] U)
    (j : A →ₐ[K] R) (hj : Function.Injective j)
    (h : LinearMap.range j.toLinearMap = LinearMap.ker L) (x : R) :
    (∃ w, multiplierMap L (hMap b L) (x,w) = 0) ↔
    ∃ a : A, j a = x ∧ ∀ y : A, a * y ∈ H K A := by
  rw [multiplierMap_iff]
  simp only [hMap_iff b L j hj h]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨a, rfl⟩ := h.ge (show x ∈ LinearMap.ker L from hx)
    refine ⟨a, rfl, fun y => ?_⟩
    obtain ⟨c, hc, he⟩ := hy (j y) (h.le ⟨y, rfl⟩)
    have e : c = a * y := hj (he.trans (map_mul j a y).symm)
    rwa [← e]
  · rintro ⟨a, rfl, ha⟩
    refine ⟨h.le ⟨a, rfl⟩, fun y hy => ?_⟩
    obtain ⟨v, rfl⟩ := h.ge (show y ∈ LinearMap.ker L from hy)
    exact ⟨_, ha v, map_mul j a v⟩

end Elimination

/-- The p-slot system computes the original larger-field multiplier test
after restriction of scalars. -/
theorem multiplier_prime_iff {p : ℕ} [Fact p.Prime] [Fintype K] [CharP K p]
    {A R U : Type*} [Ring A] [Ring R] [AddCommGroup U] [Algebra K A]
    [Algebra (ZMod p) A] [Algebra (ZMod p) R] [Module (ZMod p) U]
    (b : Module.Basis ι (ZMod p) R) (L : R →ₗ[ZMod p] U)
    (j : A →ₐ[ZMod p] R) (hj : Function.Injective j)
    (h : LinearMap.range j.toLinearMap = LinearMap.ker L) (x : R) :
    (∃ w, multiplierMap L (hMap b L) (x,w) = 0) ↔
    ∃ a : A, j a = x ∧ ∀ y : A, a * y ∈ H K A := by
  obtain ⟨d, _, hd⟩ := FiniteField.card K p
  have he : Fintype.card K = Fintype.card (ZMod p) ^ (d : ℕ) := by
    rwa [ZMod.card]
  rw [multiplier_H_iff b L j hj h]
  simp only [multiplier_change_iff he]

#print axioms sum_words
#print axioms range_diff
#print axioms twisted_coordinates
#print axioms twisted_product_iff
#print axioms twistedEnd_apply
#print axioms diagonal_eq_power
#print axioms reflect_eq
#print axioms subspace_lifts
#print axioms product_ambiguity
#print axioms product_iff
#print axioms qEnd_pow_ker
#print axioms kernel_slots
#print axioms step_iff
#print axioms steps_zero_iff
#print axioms hMap_iff
#print axioms hMap_prime_iff
#print axioms mem_H_iff_all_smul
#print axioms multiplier_change_iff
#print axioms forall_kernel_iff
#print axioms multiplier_H_iff
#print axioms multiplier_H_affine
#print axioms multiplier_prime_iff

end PTG.Cyclic
