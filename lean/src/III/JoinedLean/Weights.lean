import RankSystem

/-!
# Why a block degree is the residue dimension of its summands

For an inclusion of a corner the unit need not map to the ambient unit.
The argument below handles this by testing nilpotence of all right
multiples and using only positive powers of the inclusion.
-/

set_option autoImplicit false
noncomputable section
open Module PTG08

namespace PTG.Joined

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

theorem radical_nil (K : Type*) [Field K] [Fintype K] [Algebra K A]
    [FiniteDimensional K A] (x : A) :
    x ∈ Ring.jacobson A ↔ ∀ y, IsNilpotent (x * y) := by
  constructor
  · intro hx y
    exact ⟨finrank K A, rad_pow_zero (K := K) le_rfl ((Ring.jacobson A).mul_mem_right y hx)⟩
  · intro h
    exact (radical_iff K x).mpr fun y ↦ nil_mem_H (h y)

private lemma nil_compress {e x : A} (h : e * x = x) (hn : IsNilpotent (x * e)) :
    IsNilpotent x := by
  have hp (n : ℕ) : (x * e)^n * x = x^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (x * e), mul_assoc, mul_assoc x, h, ← mul_assoc, ih, ← pow_succ]
  obtain ⟨n,hn⟩ := hn
  exact ⟨n+1, by rw [← hp,hn,zero_mul]⟩

section Embedding
variable (j : B →ₗ[K] A) (hj : Function.Injective j)
  (hm : ∀ x y, j (x*y) = j x * j y) (hr : LinearMap.range j = corner K (j 1) (j 1))

include hj hm in
theorem nil_map_iff (x : B) : IsNilpotent (j x) ↔ IsNilpotent x := by
  have hp (n : ℕ) : j (x^(n+1)) = (j x)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ x, hm, ih, ← pow_succ]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n+1,hj ?_⟩
    rw [hp,map_zero,pow_succ,hn,zero_mul]
  · rintro ⟨n,hn⟩
    exact ⟨n+1,by rw [← hp,pow_succ,hn,zero_mul,map_zero]⟩

variable [Fintype K] [FiniteDimensional K A]
include hj hm hr

/-- A multiplicative linear injection onto an idempotent corner detects
precisely the radical, with no assumption about the ambient unit. -/
theorem radical_corner_comap : (rad K A).comap j = rad K B := by
  letI : FiniteDimensional K B := FiniteDimensional.of_injective j hj
  ext x
  rw [Submodule.mem_comap, mem_rad, mem_rad, radical_nil K, radical_nil K]
  constructor
  · intro h y
    rw [← nil_map_iff j hj hm,hm]
    exact h (j y)
  · intro h y
    obtain ⟨z,hz⟩ := hr.ge ((mem_corner _ _ _).mpr ⟨y,rfl⟩)
    have he : j 1 * (j x * y) = j x * y := by rw [← mul_assoc, ← hm, one_mul]
    apply nil_compress he
    have hn := (nil_map_iff j hj hm (x*z)).mpr (h z)
    rw [hm,hz,← mul_assoc,← mul_assoc,← hm x 1,mul_one] at hn
    exact hn

/-- The residue dimension of the smaller algebra is a quotient corner
dimension of the larger algebra. -/
theorem residue_corner :
    finrank K (B ⧸ Ring.jacobson B) =
      finrank K (corner K (red K A (j 1)) (red K A (j 1))) := by
  letI : FiniteDimensional K B := FiniteDimensional.of_injective j hj
  have h := (red K B).toLinearMap.finrank_range_add_finrank_ker
  have ho : LinearMap.range (red K B).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (red_onto K B)
  rw [ho,finrank_top] at h
  have hc := corner_dim_reduction K (j 1) (j 1)
  have hd : (rad K B).map j = corner K (j 1) (j 1) ⊓ rad K A := by
    rw [← radical_corner_comap j hj hm hr,Submodule.map_comap_eq,hr]
  rw [← hd, ← hr, LinearMap.finrank_range_of_inj hj,
    ← (Submodule.equivMapOfInjective j hj (rad K B)).finrank_eq] at hc
  exact Nat.add_right_cancel (h.trans hc.symm)

end Embedding

section Split
open CategoryTheory
variable {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear K C] {X W : C}

/-- Extend an endomorphism on the summand by zero on its complement. -/
def extendEnd (K : Type*) [Field K] [CategoryTheory.Linear K C] (i : X ⟶ W) (p : W ⟶ X) :
    CategoryTheory.End X →ₗ[K] CategoryTheory.End W where
  toFun a := CategoryTheory.End.of (p ≫ a ≫ i)
  map_add' a b := by
    change X ⟶ X at a b
    change p ≫ (a+b) ≫ i = p ≫ a ≫ i + p ≫ b ≫ i
    simp
  map_smul' c a := by
    change X ⟶ X at a
    change p ≫ (c • a) ≫ i = c • p ≫ a ≫ i
    simp

variable (i : X ⟶ W) (p : W ⟶ X) (hi : i ≫ p = 𝟙 X)
include hi

theorem extend_inj : Function.Injective (extendEnd K i p) := by
  intro a b h
  change X ⟶ X at a b
  change a = b
  change p ≫ a ≫ i = p ≫ b ≫ i at h
  have t := congrArg (fun f : W ⟶ W ↦ i ≫ f ≫ p) h
  simp only [Category.assoc] at t
  simpa only [← Category.assoc i p, hi, Category.id_comp, Category.comp_id] using t

theorem extend_mul (a b : CategoryTheory.End X) :
    extendEnd K i p (a*b) = extendEnd K i p a * extendEnd K i p b := by
  change X ⟶ X at a b
  change p ≫ (b ≫ a) ≫ i = (p ≫ b ≫ i) ≫ p ≫ a ≫ i
  rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc i p, hi, Category.id_comp]

omit hi in
theorem extend_one : extendEnd K i p 1 = CategoryTheory.End.of (p ≫ i) := by
  change p ≫ 𝟙 X ≫ i = p ≫ i
  rw [Category.id_comp]

theorem extend_range :
    LinearMap.range (extendEnd K i p) =
      corner K (extendEnd K i p 1) (extendEnd K i p 1) := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact (mem_corner _ _ _).mpr ⟨extendEnd K i p a, by
      rw [← extend_mul i p hi,← extend_mul i p hi,one_mul,mul_one]⟩
  · rw [extend_one]
    intro h
    obtain ⟨b,rfl⟩ := (mem_corner _ _ _).mp h
    refine ⟨CategoryTheory.End.of (i ≫ b ≫ p),?_⟩
    change p ≫ (i ≫ b ≫ p) ≫ i = (p ≫ i) ≫ b ≫ p ≫ i
    simp only [Category.assoc]

/-- Endomorphism residue dimension of an arbitrary split summand. -/
theorem split_weight [Fintype K] [FiniteDimensional K (CategoryTheory.End W)] :
    let e := CategoryTheory.End.of (p ≫ i)
    finrank K (CategoryTheory.End X ⧸ Ring.jacobson (CategoryTheory.End X)) =
      finrank K (corner K (red K (CategoryTheory.End W) e) (red K (CategoryTheory.End W) e)) := by
  have h := residue_corner (extendEnd K i p) (extend_inj i p hi) (extend_mul i p hi)
    (extend_range i p hi)
  rw [extend_one] at h
  exact h

/-- A primitive projection supported at block t carries exactly the
weight dim_K End(X)/Jac End(X). -/
theorem primitive_weight [Fintype K] [FiniteDimensional K (CategoryTheory.End W)]
    {I : Type*} [Fintype I] {D : I → Type*} {d : I → ℕ}
    [∀ k, Field (D k)] [∀ k, Algebra K (D k)] [∀ k, FiniteDimensional K (D k)]
    (φ : (CategoryTheory.End W ⧸ Ring.jacobson (CategoryTheory.End W)) ≃ₐ[K] Blocks D d)
    (he : Primitive (CategoryTheory.End.of (p ≫ i))) (t : I)
    (ht : PTG08.factors φ (CategoryTheory.End.of (p ≫ i)) t ≠ 0) :
    finrank K (CategoryTheory.End X ⧸ Ring.jacobson (CategoryTheory.End X)) =
      finrank K (D t) := by
  classical
  let e := CategoryTheory.End.of (p ≫ i)
  let g := PTG08.factors φ
  have hp : Primitive (g e) := he.map_nil g (factors_onto φ) (factors_nil φ)
  obtain ⟨k,hk,h0⟩ := hp.support (D := D) (d := d)
  have htk : t = k := by
    by_contra hn
    exact ht (h0 t hn)
  subst k
  have hw := split_weight (K := K) i p hi
  dsimp only at hw
  rw [hw,corner_dim_equiv φ]
  change finrank K (corner K (g e) (g e)) = _
  rw [corner_dim_blocks K (D := D) (d := d) hp.idem hp.idem]
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (by
    intro j _ hj
    rw [h0 j hj,Matrix.rank_zero,zero_mul,mul_zero]), hk, one_mul, mul_one]

end Split

#print axioms radical_nil
#print axioms radical_corner_comap
#print axioms residue_corner
#print axioms split_weight
#print axioms primitive_weight

end PTG.Joined
