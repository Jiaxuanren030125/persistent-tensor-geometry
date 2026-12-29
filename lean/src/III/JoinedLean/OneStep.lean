import Cyclic
import Radical

/-!
# The one-step multiplier criterion

The cyclic tensor construction and the finite-algebra argument meet on the
same commutator subspace. On a simple block, right multiplication realizes
every field-valued trace as soon as the left factor is nonzero. The image
of t ↦ t^q - t misses a field element by finiteness. This is enough for
separation, including when the characteristic divides the extension degree.
-/

set_option autoImplicit false
noncomputable section
open Module PTG.Cyclic PTG08

namespace PTG.Joined

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- The two imported descriptions of the commutator span agree. -/
theorem comm_eq (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    commSpace K A = comm K A := by
  unfold commSpace PTG08.comm
  congr 1
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨x,y,rfl⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨(x,y),rfl⟩

variable [Fintype K]

/-- A change of notation for the representative test, using the span in Radical. -/
theorem mem_H_rep (a : A) :
    a ∈ H K A ↔ ∃ x : A, x + a - x ^ Fintype.card K ∈ comm K A := by
  rw [mem_H_pow, comm_eq]

/-- Every commutator class represented by a nilpotent lies in the image
of the single difference. The exponent is used only in this proof. -/
theorem nil_mem_H {a : A} (ha : IsNilpotent a) : a ∈ H K A := by
  obtain ⟨n,hn⟩ := ha
  have h : a ^ (Fintype.card K ^ n) ∈ H K A := by
    rw [pow_eq_zero_of_le (Nat.lt_pow_self Fintype.one_lt_card).le hn]
    exact Submodule.zero_mem _
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    let b := a ^ (Fintype.card K ^ n)
    have hb : b ^ Fintype.card K - b ∈ H K A :=
      (mem_H_diff _).mpr ⟨b, rfl⟩
    rw [pow_succ, pow_mul] at h
    simpa only [b, sub_sub_cancel] using (H K A).sub_mem h hb

theorem comm_le_H : comm K A ≤ H K A := by
  intro a ha
  exact (mem_H_rep _).mpr ⟨0, by simpa [zero_pow Fintype.card_pos.ne'] using ha⟩

/-- H pulls back along every surjection with nil kernel. -/
theorem mem_H_map (g : A →ₐ[K] B) (hg : Function.Surjective g)
    (hn : ∀ a, g a = 0 → IsNilpotent a) (a : A) :
    a ∈ H K A ↔ g a ∈ H K B := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (mem_H_rep _).mp h
    refine (mem_H_rep _).mpr ⟨g x, ?_⟩
    rw [← comm_map g hg]
    exact ⟨_,hx,by simp⟩
  · intro h
    obtain ⟨b,hb⟩ := (mem_H_rep _).mp h
    obtain ⟨x,rfl⟩ := hg b
    rw [← comm_map g hg] at hb
    obtain ⟨z,hz,he⟩ := hb
    have hnil : IsNilpotent (a - z - (x ^ Fintype.card K - x)) := by
      apply hn
      change g z = _ at he
      rw [map_sub, map_sub, map_sub, map_pow, he]
      abel
    have hpow : x ^ Fintype.card K - x ∈ H K A := (mem_H_diff _).mpr ⟨x,rfl⟩
    have h' := (H K A).add_mem ((H K A).add_mem (nil_mem_H hnil) hpow) (comm_le_H hz)
    simpa only [sub_add_cancel] using h'

section Blocks
variable {I : Type*} [Fintype I] {D : I → Type*} {d : I → ℕ}
  [∀ i, Field (D i)] [∀ i, Algebra K (D i)] [∀ i, NeZero (d i)]

/-- Exact obstruction on every block, with a single q-power difference. -/
theorem mem_H_blocks (K : Type*) [Field K] [Fintype K] [∀ i, Algebra K (D i)]
    (x : Blocks D d) :
    x ∈ H K (Blocks D d) ↔ ∀ i, ∃ t : D i, (x i).trace = t ^ Fintype.card K - t := by
  have tr (i : I) (m : Matrix (Fin (d i)) (Fin (d i)) (D i)) :
      (m ^ Fintype.card K).trace = m.trace ^ Fintype.card K := by
    simpa using trace_pow_base K 0 m 1
  rw [mem_H_rep]
  constructor
  · rintro ⟨z,hz⟩ i
    have ht := (mem_comm_blocks K _).mp hz i
    rw [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Matrix.trace_sub, Matrix.trace_add, tr,
      sub_eq_zero, add_comm, ← eq_sub_iff_add_eq] at ht
    exact ⟨(z i).trace,ht⟩
  · intro h
    choose t ht using h
    refine ⟨fun i ↦ Matrix.single 0 0 (t i), (mem_comm_blocks K _).mpr ?_⟩
    intro i
    rw [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Matrix.trace_sub, Matrix.trace_add, tr,
      Matrix.trace_single_eq_same, ht, add_sub_cancel, sub_self]

/-- Over a finite field, no nonzero scalar has all its multiples in
the image of t ↦ t^q - t. The field need not have cardinality q. -/
theorem all_scaled_zero {F : Type*} [Field F] [Finite F] {q : ℕ} (hq : q ≠ 0)
    {z : F} (h : ∀ c : F, ∃ t : F, c * z = t ^ q - t) : z = 0 := by
  by_contra hz
  have hs : Function.Surjective (fun t : F ↦ t ^ q - t) := by
    intro w
    obtain ⟨t,ht⟩ := h (w / z)
    exact ⟨t,ht.symm.trans (div_mul_cancel₀ w hz)⟩
  have he : (0 : F) = 1 := Finite.injective_iff_surjective.mpr hs (by simp [zero_pow hq])
  exact zero_ne_one he

/-- Scaled right multipliers force every ordinary matrix trace to vanish. -/
theorem blocks_separate [∀ i, FiniteDimensional K (D i)] (x : Blocks D d)
    (h : ∀ y, x * y ∈ H K (Blocks D d)) : x = 0 := by
  classical
  apply (blocks_pairing K x).mp
  intro y
  apply (mem_comm_blocks K _).mpr
  intro i
  letI : Finite (D i) := Module.finite_of_finite K
  apply all_scaled_zero (q := Fintype.card K) Fintype.card_pos.ne'
  intro c
  obtain ⟨t,ht⟩ := (mem_H_blocks K _).mp (h (Pi.single i (c • y i))) i
  rw [Pi.mul_apply, Pi.single_eq_same, mul_smul_comm, Matrix.trace_smul, smul_eq_mul] at ht
  exact ⟨t,ht⟩

/-- The exact obstruction for an arbitrary finite-dimensional algebra
in any choice of Wedderburn coordinates of its reduced quotient. -/
theorem mem_H_factors [FiniteDimensional K A]
    (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks D d) (x : A) :
    x ∈ H K A ↔ ∀ i, ∃ t : D i,
      (PTG08.factors φ x i).trace = t ^ Fintype.card K - t :=
  (mem_H_map _ (factors_onto φ) (factors_nil φ) x).trans (mem_H_blocks K _)

end Blocks

/-- The one-step criterion holds for every finite-dimensional associative
unital algebra over a finite field, including the zero algebra. -/
theorem radical_iff (K : Type*) [Field K] [Fintype K] [Algebra K A] [FiniteDimensional K A]
    (x : A) : x ∈ Ring.jacobson A ↔ ∀ y, x * y ∈ H K A := by
  constructor
  · intro hx y
    exact nil_mem_H ⟨finrank K A, rad_pow_zero (K := K) le_rfl
      ((Ring.jacobson A).mul_mem_right y hx)⟩
  · intro h
    obtain ⟨n,D,d,hfield,halg,hfin,hd,⟨φ⟩⟩ := exists_blocks K A
    have hz : PTG08.factors φ x = 0 := by
      apply blocks_separate (K := K)
      intro z
      obtain ⟨y,rfl⟩ := factors_onto φ z
      rw [← map_mul]
      exact (mem_H_map _ (factors_onto φ) (factors_nil φ) _).mp (h y)
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (show red K A x = 0 from φ.injective (hz.trans (map_zero φ).symm))

section System
variable {R U ι : Type*} [Ring R] [Algebra K R] [AddCommGroup U] [Module K U]

/-- The kernel projection of the concrete cyclic multiplier system is
exactly the embedded radical. No basis of A and no power bound are inputs. -/
theorem multiplier_radical [FiniteDimensional K A] (b : Basis ι K R) (L : R →ₗ[K] U)
    (j : A →ₐ[K] R) (hj : Function.Injective j)
    (h : LinearMap.range j.toLinearMap = LinearMap.ker L) (x : R) :
    (∃ w, multiplierMap L (hMap b L) (x,w) = 0) ↔
      ∃ a : A, j a = x ∧ a ∈ Ring.jacobson A := by
  rw [multiplier_H_iff b L j hj h]
  simp_rw [radical_iff K]

omit [Algebra K R] [Module K U] in
/-- Prime arity with the original extension-algebra constraints retained. -/
theorem multiplier_radical_prime {p : ℕ} [Fact p.Prime] [CharP K p]
    [FiniteDimensional K A] [Algebra (ZMod p) A] [Algebra (ZMod p) R] [Module (ZMod p) U]
    (b : Basis ι (ZMod p) R) (L : R →ₗ[ZMod p] U)
    (j : A →ₐ[ZMod p] R) (hj : Function.Injective j)
    (h : LinearMap.range j.toLinearMap = LinearMap.ker L) (x : R) :
    (∃ w, multiplierMap L (hMap b L) (x,w) = 0) ↔
      ∃ a : A, j a = x ∧ a ∈ Ring.jacobson A := by
  rw [multiplier_prime_iff (K := K) b L j hj h]
  simp_rw [radical_iff K]

end System

#print axioms mem_H_map
#print axioms mem_H_blocks
#print axioms mem_H_factors
#print axioms all_scaled_zero
#print axioms blocks_separate
#print axioms radical_iff
#print axioms multiplier_radical
#print axioms multiplier_radical_prime

end PTG.Joined
