import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Order.TeichmullerTukey
import Mathlib.Order.Minimal

/-!
# Scalar reflection for arbitrary families of finite-dimensional observations

The local argument uses the stabilization of ranges and coefficient contractions.
No finiteness assumption on the extension or on the set of observations is needed.
The gluing argument works with linear spaces of actual maps and preserves finite
realizability in both directions. Applied to quivers, it gives a natural isomorphism.

The second part eliminates switches on finite paths, including paths through objects
of unrestricted dimension. It proves the q-tame quotient equality and separates
the geometric input from the algebraic comparison. See RESULT.md for entry points.
-/

noncomputable section
namespace TensorTDA.R3.FieldReflection
open TensorProduct Module
universe u v w r s t

section Coefficients
variable {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
variable {X : Type v} [AddCommGroup X] [Module k X]
variable {Y : Type r} [AddCommGroup Y] [Module k Y]

/-- Apply a linear functional to the coefficient factor. -/
def coeff (ℓ : K →ₗ[k] k) : (K ⊗[k] X) →ₗ[k] X :=
  (TensorProduct.lid k X).toLinearMap.comp (ℓ.rTensor X)

@[simp] theorem coeff_tmul (ℓ : K →ₗ[k] k) (a : K) (x : X) :
    coeff ℓ (a ⊗ₜ[k] x) = ℓ a • x := by
  simp [coeff]

def contract (F : (K ⊗[k] X) →ₗ[K] (K ⊗[k] Y)) (ℓ : K →ₗ[k] k) : X →ₗ[k] Y :=
  (coeff ℓ).comp ((F.restrictScalars k).comp (TensorProduct.mk k K X 1))

@[simp] theorem contract_apply (F : (K ⊗[k] X) →ₗ[K] (K ⊗[k] Y)) (ℓ : K →ₗ[k] k) (x : X) :
    contract F ℓ x = coeff ℓ (F (1 ⊗ₜ[k] x)) := rfl

theorem coeff_baseChange (ℓ : K →ₗ[k] k) (f : X →ₗ[k] Y) (z : K ⊗[k] X) :
    coeff ℓ (f.baseChange K z) = f (coeff ℓ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

theorem one_tensor_ne_zero (K : Type w) [Field K] [Algebra k K] {x : X} (hx : x ≠ 0) :
    (1 : K) ⊗ₜ[k] x ≠ 0 := by
  obtain ⟨ℓ, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  have h1 : ℓ 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  intro h
  apply hx
  simpa [h1] using congrArg (coeff ℓ) h

/-- Every tensor has a finite coefficient expansion even for an infinite extension. -/
theorem expand {ι : Type*} (b : Basis ι k K) (z : K ⊗[k] X) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      z = ∑ i ∈ t, b i ⊗ₜ[k] coeff (b.coord i) z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ => by simp⟩
  | tmul a x =>
    refine ⟨(b.repr a).support, fun t ht => ?_⟩
    have h := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ ht _ (by intro i hi; exact zero_smul _ _)] at h
    have e := congrArg (fun c : K => c ⊗ₜ[k] x) h.symm
    simpa only [sum_tmul, TensorProduct.smul_tmul, coeff_tmul, Basis.coord_apply] using e
  | add x y ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := jh
    refine ⟨s ∪ t, fun u hu => ?_⟩
    simp only [map_add, tmul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hs u (Finset.Subset.trans Finset.subset_union_left hu))
      (ht u (Finset.Subset.trans Finset.subset_union_right hu))

theorem base_mem {P : Submodule k X} {z : K ⊗[k] X}
    (h : ∀ ℓ : K →ₗ[k] k, coeff ℓ z ∈ P) : z ∈ P.baseChange K := by
  obtain ⟨s,hs⟩ := expand (Module.Free.chooseBasis k K) z
  rw [hs s (Finset.Subset.refl _)]
  exact Submodule.sum_mem _ fun _ _ => Submodule.tmul_mem_baseChange_of_mem _ (h _)

theorem on_base (P : Submodule k X) (D : Submodule K (K ⊗[k] X))
    (h : ∀ x ∈ P, (1 : K) ⊗ₜ[k] x ∈ D) : P.baseChange K ≤ D := by
  rw [Submodule.baseChange_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

end Coefficients

section Stabilization
variable {k : Type u} [Field k] {Y : Type r} [AddCommGroup Y] [Module k Y]
  {Z : Type s} [AddCommGroup Z] [Module k Z]

/-- On a finite-dimensional space, a one-sided inverse modulo an invariant
subspace cannot miss a direction detected by E. -/
theorem stabilized [FiniteDimensional k Y] (S T : Module.End k Y)
    (E : Y →ₗ[k] Z) (U N : Submodule k Y)
    (hs : ∀ y ∈ U, S y ∈ U) (ht : ∀ y ∈ N, T y ∈ N)
    (he : ∀ y ∈ N, E y = 0) (hes : ∀ y, E (S y) = 0)
    (hst : ∀ y ∈ U, y - T (S y) ∈ N) : ∀ y ∈ U, E y = 0 := by
  have hn (n : ℕ) (y : Y) (hy : y ∈ N) : (T ^ n) y ∈ N := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact ht _ ih
  let R : Module.End k U := S.restrict hs
  have eq (n : ℕ) (y : U) : E ((T ^ n) ((R ^ n) y).val) = E y.val := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ T, pow_succ' R, Module.End.mul_apply, Module.End.mul_apply]
      have hy := ((R ^ n) y).property
      have h := he _ (hn n _ (hst _ hy))
      rw [map_sub, map_sub, sub_eq_zero] at h
      exact h.symm.trans (ih y)
  obtain ⟨n,hn'⟩ := IsArtinian.monotone_stabilizes R.iterateRange
  have hr : LinearMap.range (R ^ n) = LinearMap.range (R ^ (n+1)) := hn' _ (Nat.le_succ n)
  intro y hy
  obtain ⟨z,hz⟩ := (show (R ^ n) ⟨y,hy⟩ ∈ LinearMap.range (R ^ (n+1)) from
    hr ▸ LinearMap.mem_range_self _ _)
  rw [pow_succ, Module.End.mul_apply] at hz
  change E (⟨y,hy⟩ : U).val = 0
  rw [← eq n, ← hz, eq]
  exact hes z.val

end Stabilization

section Local
variable {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
variable {X : Type v} [AddCommGroup X] [Module k X]
variable {Y : Type r} [AddCommGroup Y] [Module k Y]
variable {H : Submodule k (X →ₗ[k] Y)} {J : Submodule k (Y →ₗ[k] X)}

/-- The two spaces of available components are closed under alternating triples. -/
structure Closed (H : Submodule k (X →ₗ[k] Y)) (J : Submodule k (Y →ₗ[k] X)) : Prop where
  hjh : ∀ {a b c}, a ∈ H → b ∈ J → c ∈ H → a ∘ₗ b ∘ₗ c ∈ H
  jhj : ∀ {a b c}, a ∈ J → b ∈ H → c ∈ J → a ∘ₗ b ∘ₗ c ∈ J

structure Witness (H : Submodule k (X →ₗ[k] Y)) (J : Submodule k (Y →ₗ[k] X))
    (K : Type w) [Field K] [Algebra k K] where
  iso : (K ⊗[k] X) ≃ₗ[K] (K ⊗[k] Y)
  toH : ∀ ℓ, contract iso.toLinearMap ℓ ∈ H
  toJ : ∀ ℓ, contract iso.symm.toLinearMap ℓ ∈ J

/-- The residual map e can detect a path through the complementary part on Y.
The proof applies the isomorphism only over K and contracts arbitrary coefficients. -/
theorem detect [FiniteDimensional k Y] (C : Closed H J) (W : Witness H J K)
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] X} (hf : f ∈ H) (hg : g ∈ J)
    (e : Module.End k X) (eg : ∀ y, e (g y) = 0) {x : X} (hx : e x ≠ 0) :
    ∃ a ∈ H, ∃ b ∈ J, e (b (a x - f (g (a x)))) ≠ 0 := by
  by_contra! h
  let U : Submodule k Y := H.map (LinearMap.applyₗ x)
  let N : Submodule k Y :=
    { carrier := {y | ∀ b ∈ J, e (b y) = 0}
      zero_mem' := by intro b _; simp
      add_mem' := by
        intro y z hy hz b hb
        rw [map_add, map_add, hy b hb, hz b hb, add_zero]
      smul_mem' := by
        intro c y hy b hb
        rw [map_smul, map_smul, hy b hb, smul_zero] }
  let S : Module.End K (K ⊗[k] Y) := W.iso.toLinearMap ∘ₗ g.baseChange K
  let T : Module.End K (K ⊗[k] Y) := f.baseChange K ∘ₗ W.iso.symm.toLinearMap
  let E := e.baseChange K ∘ₗ W.iso.symm.toLinearMap
  have hs : U.baseChange K ≤ (U.baseChange K).comap S := by
    apply on_base
    rintro _ ⟨a,ha,rfl⟩
    change W.iso (g.baseChange K (1 ⊗ₜ[k] a x)) ∈ U.baseChange K
    rw [LinearMap.baseChange_tmul]
    apply base_mem
    intro ℓ
    exact ⟨_, C.hjh (W.toH ℓ) hg ha, rfl⟩
  have ht : N.baseChange K ≤ (N.baseChange K).comap T := by
    apply on_base
    intro y hy
    change f.baseChange K (W.iso.symm (1 ⊗ₜ[k] y)) ∈ N.baseChange K
    apply base_mem
    intro ℓ
    rw [coeff_baseChange]
    intro b hb
    exact hy _ (C.jhj hb hf (W.toJ ℓ))
  have he : N.baseChange K ≤ LinearMap.ker E := by
    apply on_base
    intro y hy
    change e.baseChange K (W.iso.symm (1 ⊗ₜ[k] y)) = 0
    have hz : e.baseChange K (W.iso.symm (1 ⊗ₜ[k] y)) ∈ (⊥ : Submodule k X).baseChange K := by
      apply base_mem
      intro ℓ
      rw [coeff_baseChange, Submodule.mem_bot]
      exact hy _ (W.toJ ℓ)
    simpa using hz
  have hes (z : K ⊗[k] Y) : E (S z) = 0 := by
    change e.baseChange K (W.iso.symm (W.iso (g.baseChange K z))) = 0
    rw [W.iso.symm_apply_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a y => simp [eg]
    | add _ _ ih jh => simp only [map_add, ih, jh, add_zero]
  have hst : U.baseChange K ≤ (N.baseChange K).comap (LinearMap.id - T ∘ₗ S) := by
    apply on_base
    rintro _ ⟨a,ha,rfl⟩
    change (1 ⊗ₜ[k] a x) - f.baseChange K
      (W.iso.symm (W.iso (g.baseChange K (1 ⊗ₜ[k] a x)))) ∈ N.baseChange K
    rw [W.iso.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← tmul_sub]
    exact Submodule.tmul_mem_baseChange_of_mem _ (h a ha)
  have hu : W.iso (1 ⊗ₜ[k] x) ∈ U.baseChange K :=
    base_mem fun ℓ => ⟨_, W.toH ℓ, rfl⟩
  letI : FiniteDimensional K (K ⊗[k] Y) := Module.Finite.of_basis ((finBasis k Y).baseChange K)
  have bad := stabilized S T E (U.baseChange K) (N.baseChange K)
    (fun _ h => hs h) (fun _ h => ht h) (fun _ h => he h) hes (fun _ h => hst h) _ hu
  change e.baseChange K (W.iso.symm (W.iso (1 ⊗ₜ[k] x))) = 0 at bad
  rw [W.iso.symm_apply_apply, LinearMap.baseChange_tmul] at bad
  exact one_tensor_ne_zero K hx bad

/-- Given a partial inverse pair, one nonzero residual vector can be fixed exactly.
Minimality is taken among subspaces e J y, which already consist of single values. -/
theorem move [FiniteDimensional k X] [FiniteDimensional k Y]
    (C : Closed H J) (W : Witness H J K)
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] X} (hf : f ∈ H) (hg : g ∈ J)
    (hfgf : ∀ x, f (g (f x)) = f x) (hgfg : ∀ y, g (f (g y)) = g y)
    (miss : ∃ x, g (f x) ≠ x) :
    ∃ a ∈ H, ∃ b ∈ J, ∃ x : X, x ≠ 0 ∧ f x = 0 ∧
      (LinearMap.id - g ∘ₗ f : Module.End k X) (b (a x - f (g (a x)))) = x := by
  let e : Module.End k X := LinearMap.id - g ∘ₗ f
  let d : Module.End k Y := LinearMap.id - f ∘ₗ g
  have eg (y : Y) : e (g y) = 0 := sub_eq_zero.mpr (hgfg y).symm
  have fe (x : X) : f (e x) = 0 := by simp [e,hfgf]
  let P (y : Y) := J.map (e ∘ₗ LinearMap.applyₗ y)
  have hn : ∃ y, ∃ x ∈ P y, x ≠ 0 := by
    obtain ⟨x,hx⟩ := miss
    obtain ⟨a,_,b,hb,h⟩ := detect C W hf hg e eg (x := x) (sub_ne_zero.mpr (Ne.symm hx))
    exact ⟨d (a x),_,⟨b,hb,rfl⟩,h⟩
  obtain ⟨y,⟨x,⟨b,hb,rfl⟩,hx⟩,hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun y => ∃ x ∈ P y, x ≠ 0) P hn
  let z := e (b y)
  have hz : e z = z := by simp only [e, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, show f z = 0 from fe _, map_zero, sub_zero]
  obtain ⟨a,ha,c,hc,hh⟩ := detect C W hf hg e eg (x := z) (by rw [hz]; exact hx)
  have hle : P (d (a z)) ≤ P y := by
    rintro _ ⟨j,hj,rfl⟩
    have hd : d ∘ₗ a ∈ H := H.sub_mem ha (C.hjh hf hg ha)
    have he : e ∘ₗ b ∈ J := J.sub_mem hb (C.jhj hg hf hb)
    exact ⟨_, C.jhj hj hd he,rfl⟩
  have hge : P y ≤ P (d (a z)) := hmin ⟨_,⟨c,hc,rfl⟩,hh⟩ hle
  obtain ⟨j,hj,hj'⟩ := hge (show z ∈ P y from ⟨b,hb,rfl⟩)
  exact ⟨a,ha,j,hj,z,hx,fe _,hj'⟩

/-- Add a map supported on the two residual parts. -/
def adapt (f : X →ₗ[k] Y) (g : Y →ₗ[k] X) (a : X →ₗ[k] Y) : X →ₗ[k] Y :=
  f + (LinearMap.id - f ∘ₗ g) ∘ₗ a ∘ₗ (LinearMap.id - g ∘ₗ f)

theorem adapt_apply (f : X →ₗ[k] Y) (g : Y →ₗ[k] X) (a : X →ₗ[k] Y) (x : X) :
    adapt f g a x = f x + (a (x - g (f x)) - f (g (a (x - g (f x))))) := rfl

theorem adapt_fixed {f : X →ₗ[k] Y} {g : Y →ₗ[k] X} (a : X →ₗ[k] Y)
    {x : X} (h : g (f x) = x) : adapt f g a x = f x := by
  simp [adapt_apply,h]

theorem improve [FiniteDimensional k X] [FiniteDimensional k Y]
    (C : Closed H J) (W : Witness H J K)
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] X} (hf : f ∈ H) (hg : g ∈ J)
    (hfgf : ∀ x, f (g (f x)) = f x) (hgfg : ∀ y, g (f (g y)) = g y)
    (miss : ∃ x, g (f x) ≠ x) :
    ∃ a ∈ H, ∃ b ∈ J, (g ∘ₗ f).fixedSubmodule <
      (adapt g f b ∘ₗ adapt f g a).fixedSubmodule := by
  obtain ⟨a,ha,b,hb,x,hx,fx,he⟩ := move C W hf hg hfgf hgfg miss
  refine ⟨a,ha,b,hb,?_,?_⟩
  · intro z hz
    change g (f z) = z at hz
    change adapt g f b (adapt f g a z) = z
    rw [adapt_fixed a hz, adapt_fixed b (hfgf z),hz]
  · intro hle
    have h : x ∈ (adapt g f b ∘ₗ adapt f g a).fixedSubmodule := by
      let y := a x - f (g (a x))
      have gy : g y = 0 := by simp [y,hgfg]
      have ay : adapt f g a x = y := by simp [adapt_apply,fx,y]
      change adapt g f b (adapt f g a x) = x
      rw [ay,adapt_apply,gy,map_zero,sub_zero,zero_add]
      exact he
    have bad : g (f x) = x := hle h
    rw [fx,map_zero] at bad
    exact hx bad.symm

end Local

section Regularization

/-- A power of z acts invertibly on its eventual image. The multiplier is
taken in the algebra generated by z, allowing simultaneous application elsewhere. -/
theorem idempotent_multiple {R : Type*} [CommRing R] [IsArtinianRing R] (z : R) :
    ∃ (a : R) (n : ℕ), a*z*(a*z) = a*z ∧ a*z*z^n = z^n := by
  obtain ⟨n,b,h⟩ := IsArtinian.exists_pow_succ_smul_dvd z (1 : R)
  have he : z*b*z^n = z^n := by
    change z ^ (n+1) * b = z^n * 1 at h
    rw [pow_succ, mul_one] at h
    exact (show z*b*z^n = z^n*z*b by ac_rfl).trans h
  have hpow (m : ℕ) : (z*b)^m * z^n = z^n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,mul_assoc,he,ih]
  let a := b * (z*b)^n
  have ha : a*z*z^n = z^n := by
    rw [show a*z = (z*b)^(n+1) by rw [pow_succ]; unfold a; ac_rfl, hpow]
  refine ⟨a,n,?_,ha⟩
  have hd : a*z = z^n * (b * b^n * z) := by unfold a; rw [mul_pow]; ac_rfl
  calc
    a*z*(a*z) = a*z*(z^n * (b*b^n*z)) := congrArg (a*z*·) hd
    _ = a*z := by rw [← mul_assoc,ha,← hd]

variable {k : Type u} [Field k] {X : Type v} [AddCommGroup X] [Module k X]

open scoped IsMulCommutative in
/-- The extra scalar coordinate forces the polynomial to take value one at one. -/
theorem regularizer [FiniteDimensional k X] (z : Module.End k X) :
    ∃ a : Module.End k X, (a,(1:k)) ∈ Algebra.adjoin k {(z,(1:k))} ∧
      a*z*(a*z) = a*z ∧ ∀ x, z x = x → a (z x) = x := by
  let A := Algebra.adjoin k {(z,(1:k))}
  let u : A := ⟨(z,1), Algebra.self_mem_adjoin_singleton _ _⟩
  letI : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨b,n,hb,he⟩ := idempotent_multiple u
  have h1 := congrArg (fun c : A => c.val.2) he
  have h2 := congrArg (fun c : A => c.val.1) he
  have h3 := congrArg (fun c : A => c.val.1) hb
  have hval : b.val.2 = 1 := by simpa [u] using h1
  refine ⟨b.val.1,?_,?_,?_⟩
  · rw [show (b.val.1,(1:k)) = b.val from Prod.ext rfl hval.symm]
    exact b.property
  · simpa [u] using h3
  · intro x hx
    have hn : (z^n) x = x := by
      clear he h1 h2
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ,Module.End.mul_apply,hx,ih]
    have hz : b.val.1*z*z^n = z^n := by simpa [u] using h2
    simpa only [Module.End.mul_apply,hn] using LinearMap.congr_fun hz x

end Regularization

/-- A pair of inverse components. -/
def Inverse {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] Y) (g : Y →ₗ[k] X) :=
  (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y

section Families
variable {ι : Type t} {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
  {X : ι → Type v} {Y : ι → Type r}
  [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]

/-- Families induced by actual morphisms, closed under alternating compositions. -/
structure System (k : Type u) [Field k] (X : ι → Type v) (Y : ι → Type r)
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)] where
  H : Submodule k (∀ i, X i →ₗ[k] Y i)
  J : Submodule k (∀ i, Y i →ₗ[k] X i)
  hjh : ∀ {a b c}, a ∈ H → b ∈ J → c ∈ H → (fun i => a i ∘ₗ b i ∘ₗ c i) ∈ H
  jhj : ∀ {a b c}, a ∈ J → b ∈ H → c ∈ J → (fun i => a i ∘ₗ b i ∘ₗ c i) ∈ J

namespace System
variable (D : System k X Y)
abbrev atH (i : ι) := D.H.map (LinearMap.proj i)
abbrev atJ (i : ι) := D.J.map (LinearMap.proj i)

theorem closed (i : ι) : Closed (D.atH i) (D.atJ i) where
  hjh := by
    rintro _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    exact ⟨_,D.hjh ha hb hc,rfl⟩
  jhj := by
    rintro _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    exact ⟨_,D.jhj ha hb hc,rfl⟩

variable {D} {f : ∀ i, X i →ₗ[k] Y i} {g : ∀ i, Y i →ₗ[k] X i}

theorem lift_multiplier (i : ι) (hf : f ∈ D.H) (hg : g ∈ D.J)
    {p : Module.End k (X i) × k}
    (hp : p ∈ Algebra.adjoin k {(g i ∘ₗ f i,(1:k))}) :
    ∀ b ∈ D.J, ∃ c ∈ D.J, c i = p.1 ∘ₗ b i ∧
      ∀ j, Inverse (f j) (g j) → c j = p.2 • b j := by
  induction hp using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    intro b hb
    refine ⟨_,D.jhj hg hf hb,rfl,?_⟩
    intro j hj
    rw [one_smul]
    exact LinearMap.ext fun x => hj.1 (b j x)
  | algebraMap c =>
    intro b hb
    exact ⟨_,D.J.smul_mem c hb,rfl,fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    intro b hb
    obtain ⟨u,hu,hui,huj⟩ := hx b hb
    obtain ⟨v,hv,hvi,hvj⟩ := hy b hb
    refine ⟨_,D.J.add_mem hu hv,?_,?_⟩
    · rw [Pi.add_apply,hui,hvi]; rfl
    · intro j hj
      rw [Pi.add_apply,huj _ hj,hvj _ hj,Prod.snd_add,add_smul]
  | mul x y _ _ hx hy =>
    intro b hb
    obtain ⟨v,hv,hvi,hvj⟩ := hy b hb
    obtain ⟨u,hu,hui,huj⟩ := hx v hv
    refine ⟨_,hu,?_,?_⟩
    · rw [hui,hvi]; rfl
    · intro j hj
      rw [huj _ hj,hvj _ hj,Prod.snd_mul,mul_smul]

theorem partial_inverse (i : ι) [FiniteDimensional k (X i)]
    (hf : f ∈ D.H) (hg : g ∈ D.J) :
    ∃ u ∈ D.H, ∃ v ∈ D.J,
      (∀ j, Inverse (f j) (g j) → u j = f j ∧ v j = g j) ∧
      (g i ∘ₗ f i).fixedSubmodule ≤ (v i ∘ₗ u i).fixedSubmodule ∧
      (∀ x, u i (v i (u i x)) = u i x) ∧ (∀ y, v i (u i (v i y)) = v i y) := by
  obtain ⟨a,ha,hq,hfix⟩ := regularizer (g i ∘ₗ f i)
  obtain ⟨b,hb,hbi,hbj⟩ := lift_multiplier i hf hg ha g hg
  let q : Module.End k (X i) := b i ∘ₗ f i
  have qq (x : X i) : q (q x) = q x := by
    unfold q
    rw [hbi]
    exact LinearMap.congr_fun hq x
  let u := fun j => f j ∘ₗ b j ∘ₗ f j
  let v := fun j => b j ∘ₗ f j ∘ₗ b j
  have vu (x : X i) : v i (u i x) = q x := by
    change q (q (q x)) = q x
    rw [qq,qq]
  refine ⟨u,D.hjh hf hb hf,v,D.jhj hb hf hb,?_,?_,?_,?_⟩
  · intro j hj
    have h : b j = g j := (hbj j hj).trans (one_smul k _)
    dsimp only [u,v]
    rw [h]
    exact ⟨LinearMap.ext fun x => hj.2 (f j x),LinearMap.ext fun y => hj.1 (g j y)⟩
  · intro x hx
    change v i (u i x) = x
    rw [vu]
    unfold q
    rw [hbi]
    exact hfix x hx
  · intro x
    rw [vu]
    exact congrArg (f i) (qq x)
  · intro y
    rw [vu]
    exact qq (b i y)

theorem adapt_mem (hf : f ∈ D.H) (hg : g ∈ D.J)
    {a : ∀ i, X i →ₗ[k] Y i} (ha : a ∈ D.H) : (fun i => adapt (f i) (g i) (a i)) ∈ D.H := by
  let b := fun i => a i - a i ∘ₗ g i ∘ₗ f i
  have hb : b ∈ D.H := D.H.sub_mem ha (D.hjh ha hg hf)
  have h : (fun i => adapt (f i) (g i) (a i)) = f + (b - fun i => f i ∘ₗ g i ∘ₗ b i) := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [adapt_apply,b,Pi.add_apply,Pi.sub_apply,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
  rw [h]
  exact D.H.add_mem hf (D.H.sub_mem hb (D.hjh hf hg hb))

def swap (D : System k X Y) : System k Y X := ⟨D.J,D.H,D.jhj,D.hjh⟩

end System
end Families

/-! ## Simultaneous selection -/

section Selection
variable {ι : Type t} {k : Type u} [Field k] {M : Type s} [AddCommGroup M] [Module k M]
    {Z : ι → Type v} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]

def vanishing (p : ∀ i, M →ₗ[k] Z i) (s : Set (Σ i, Z i)) : Submodule k M where
  carrier := {m | ∀ a ∈ s, p a.1 m = 0}
  zero_mem' := by intro a _; exact map_zero _
  add_mem' := by
    intro m n hm hn a ha
    rw [map_add,hm a ha,hn a ha,add_zero]
  smul_mem' := by
    intro c m hm a ha
    rw [map_smul,hm a ha,smul_zero]

/-- A maximal assignment is chosen only after taking finite restrictions.
The maps themselves can live in an infinite-dimensional space M. -/
theorem select [∀ i, FiniteDimensional k (Z i)] (p : ∀ i, M →ₗ[k] Z i)
    (good : ∀ i, Z i → Prop)
    (repair : ∀ i m, ∃ n, good i (p i n) ∧ ∀ j, good j (p j m) → p j n = p j m) :
    ∃ z : ∀ i, Z i, (∀ i, good i (z i)) ∧
      ∀ s : Set ι, s.Finite → ∃ m, ∀ i ∈ s, p i m = z i := by
  classical
  let fit (m : M) (a : Σ i, Z i) := p a.1 m = a.2 ∧ good a.1 a.2
  let F : Set (Set (Σ i, Z i)) :=
    {S | ∀ s ⊆ S, s.Finite → ∃ m, ∀ a ∈ s, fit m a}
  have fc : Order.IsOfFiniteCharacter F := by
    intro S
    constructor
    · exact fun h _ hs _ _ ht => h _ (ht.trans hs)
    · exact fun h s hs hfin => h s hs hfin s (Set.Subset.refl _) hfin
  have h0 : ∅ ∈ F := by
    intro s hs _
    exact ⟨0,fun _ ha => (hs ha).elim⟩
  obtain ⟨S,_,hS,hmax⟩ := fc.exists_maximal h0
  have all (i : ι) : ∃ z : Z i, (⟨i,z⟩ : Σ i, Z i) ∈ S ∧ good i z := by
    let dir (s : Set (Σ i, Z i)) := (vanishing p s).map (p i)
    obtain ⟨s,⟨hs,hsf⟩,hmin⟩ := exists_minimalFor_of_wellFoundedLT
      (fun s : Set (Σ i, Z i) => s ⊆ S ∧ s.Finite) dir
      ⟨∅,Set.empty_subset _,Set.finite_empty⟩
    obtain ⟨m,hm⟩ := hS s hs hsf
    obtain ⟨n,hn,hnm⟩ := repair i m
    have hn' : ∀ a ∈ s, fit n a := by
      intro a ha
      obtain ⟨h,g⟩ := hm a ha
      exact ⟨(hnm a.1 (h.symm ▸ g)).trans h,g⟩
    let a : Σ i, Z i := ⟨i,p i n⟩
    suffices h : insert a S ∈ F from
      ⟨p i n, hmax h (Set.subset_insert _ _) (Set.mem_insert _ _),hn⟩
    intro t ht htf
    let u := s ∪ (t ∩ S)
    have hu : u ⊆ S := Set.union_subset hs Set.inter_subset_right
    have huf : u.Finite := hsf.union (htf.inter_of_left S)
    have hsu : s ⊆ u := Set.subset_union_left
    have hle : dir s ≤ dir u := hmin ⟨hu,huf⟩ (Submodule.map_mono
      (show vanishing p u ≤ vanishing p s from fun _ h b hb => h b (hsu hb)))
    obtain ⟨w,hw⟩ := hS u hu huf
    have hd : n - w ∈ vanishing p s := by
      intro b hb
      rw [map_sub,(hn' b hb).1,(hw b (hsu hb)).1,sub_self]
    obtain ⟨v,hv,hvi⟩ := hle (show p i (n-w) ∈ dir s from ⟨_,hd,rfl⟩)
    refine ⟨v+w,?_⟩
    intro b hb
    rcases ht hb with rfl | h
    · exact ⟨by
        change p i (v+w) = p i n
        rw [map_add,hvi,map_sub,sub_add_cancel],hn⟩
    · have hbu : b ∈ u := Or.inr ⟨hb,h⟩
      exact ⟨by rw [map_add,hv b hbu,zero_add]; exact (hw b hbu).1, (hw b hbu).2⟩
  choose z hz hg using all
  refine ⟨z,hg,?_⟩
  intro s hs
  let a (i : ι) : Σ i, Z i := ⟨i,z i⟩
  obtain ⟨m,hm⟩ := hS (a '' s) (Set.image_subset_iff.mpr fun i _ => hz i) (hs.image a)
  exact ⟨m,fun i hi => (hm _ ⟨i,hi,rfl⟩).1⟩

end Selection

namespace System
variable {ι : Type t} {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
  {X : ι → Type v} {Y : ι → Type r}
  [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
  (D : System k X Y)

/-- At one more observation, get inverse maps while keeping every component
where the given pair is already inverse, even if there are infinitely many. -/
theorem repair (i : ι) [FiniteDimensional k (X i)] [FiniteDimensional k (Y i)]
    (W : Witness (D.atH i) (D.atJ i) K) (m : D.H × D.J) :
    ∃ n : D.H × D.J, Inverse (n.1.val i) (n.2.val i) ∧
      ∀ j, Inverse (m.1.val j) (m.2.val j) →
        (n.1.val j,n.2.val j) = (m.1.val j,m.2.val j) := by
  let P (n : D.H × D.J) := ∀ j, Inverse (m.1.val j) (m.2.val j) →
      (n.1.val j,n.2.val j) = (m.1.val j,m.2.val j)
  let L (n : D.H × D.J) := (n.2.val i ∘ₗ n.1.val i).fixedSubmodule
  obtain ⟨n,hn,hmax⟩ := exists_maximalFor_of_wellFoundedGT P L ⟨m,fun _ _ => rfl⟩
  obtain ⟨f,hf,g,hg,hkeep,hinc,hfgf,hgfg⟩ :=
    partial_inverse i n.1.property n.2.property
  have h0 : P (⟨f,hf⟩,⟨g,hg⟩) := by
    intro j hj
    have h := hn j hj
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have he := hkeep j (by rw [h1,h2]; exact hj)
    exact (Prod.ext he.1 he.2).trans h
  have hgf : ∀ x, g i (f i x) = x := by
    by_contra! miss
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,hlt⟩ := improve (D.closed i) W
      (f := f i) (g := g i) ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩ hfgf hgfg miss
    let o : D.H × D.J := (⟨_,adapt_mem hf hg ha⟩,⟨_,adapt_mem (D := D.swap) hg hf hb⟩)
    have ho : P o := by
      intro j hj
      have h := h0 j hj
      change (f j,g j) = _ at h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      have h' : Inverse (f j) (g j) := by rw [h1,h2]; exact hj
      refine Eq.trans ?_ h
      exact Prod.ext (LinearMap.ext fun x => adapt_fixed (a j) (h'.1 x))
        (LinearMap.ext fun y => adapt_fixed (b j) (h'.2 y))
    exact hlt.not_ge ((hmax ho (hinc.trans hlt.le)).trans hinc)
  have dim : finrank k (X i) = finrank k (Y i) := by
    simpa only [Module.finrank_baseChange] using W.iso.finrank_eq
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := f i)).mp
    (show Function.LeftInverse (g i) (f i) from hgf).injective
  refine ⟨(⟨f,hf⟩,⟨g,hg⟩),⟨hgf,?_⟩,h0⟩
  intro y
  obtain ⟨x,rfl⟩ := sur y
  exact hfgf x

def observe (i : ι) : (D.H × D.J) →ₗ[k] ((X i →ₗ[k] Y i) × (Y i →ₗ[k] X i)) where
  toFun m := (m.1.val i,m.2.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [∀ i, FiniteDimensional k (X i)] [∀ i, FiniteDimensional k (Y i)]

/-- Simultaneous finite realizability of the two inverse tuples. -/
theorem glue (W : ∀ i, Witness (D.atH i) (D.atJ i) K) :
    ∃ (f : ∀ i, X i →ₗ[k] Y i) (g : ∀ i, Y i →ₗ[k] X i),
      (∀ i, Inverse (f i) (g i)) ∧
      ∀ s : Set ι, s.Finite → ∃ a ∈ D.H, ∃ b ∈ D.J,
        ∀ i ∈ s, a i = f i ∧ b i = g i := by
  obtain ⟨z,hz,hs⟩ := select D.observe (fun _ p => Inverse p.1 p.2)
    (fun i => D.repair i (W i))
  refine ⟨fun i => (z i).1, fun i => (z i).2, hz, ?_⟩
  intro s h
  obtain ⟨m,hm⟩ := hs s h
  exact ⟨_,m.1.property,_,m.2.property,fun i hi =>
    ⟨congrArg Prod.fst (hm i hi), congrArg Prod.snd (hm i hi)⟩⟩

/-- When there are finitely many observations the solution comes from actual maps. -/
theorem finite_descent [Finite ι] (W : ∀ i, Witness (D.atH i) (D.atJ i) K) :
    ∃ f ∈ D.H, ∃ g ∈ D.J, ∀ i, Inverse (f i) (g i) := by
  obtain ⟨_,_,hi,h⟩ := D.glue W
  obtain ⟨a,ha,b,hb,hab⟩ := h Set.univ (Set.finite_univ)
  refine ⟨a,ha,b,hb,fun i => ?_⟩
  obtain ⟨h1,h2⟩ := hab i (Set.mem_univ _)
  rw [h1,h2]
  exact hi i

end System

/-! ## Quivers and persistence diagrams -/

namespace Diagram
variable {ι : Type t} {A : Type s} {src dst : A → ι}
  {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
  {X : ι → Type v} {Y : ι → Type r}
  [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
  {P : ∀ a : A, X (src a) →ₗ[k] X (dst a)}
  {Q : ∀ a : A, Y (src a) →ₗ[k] Y (dst a)}

variable (P Q) in
/-- Naturality on every labelled arrow. Relations between paths are allowed. -/
def Hom : Submodule k (∀ i, X i →ₗ[k] Y i) where
  carrier := {f | ∀ a x, f (dst a) (P a x) = Q a (f (src a) x)}
  zero_mem' := by intro a x; simp
  add_mem' := by
    intro f g hf hg a x
    simp only [Pi.add_apply,LinearMap.add_apply,map_add,hf a x,hg a x]
  smul_mem' := by
    intro c f hf a x
    simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul,hf a x]

theorem triple {a c : ∀ i, X i →ₗ[k] Y i} {b : ∀ i, Y i →ₗ[k] X i}
    (ha : a ∈ Hom P Q) (hb : b ∈ Hom Q P) (hc : c ∈ Hom P Q) :
    (fun i => a i ∘ₗ b i ∘ₗ c i) ∈ Hom P Q := by
  intro e x
  simp only [LinearMap.comp_apply,hc e,hb e,ha e]

variable (P Q) in
def vertices : System k X Y where
  H := Hom P Q
  J := Hom Q P
  hjh := triple
  jhj := triple

variable (P Q) in
/-- Naturality on the genuine tensor extensions of the arrow maps. -/
def ExtendedIso (F : ∀ i, (K ⊗[k] X i) ≃ₗ[K] (K ⊗[k] Y i)) : Prop :=
  ∀ a z, F (dst a) ((P a).baseChange K z) = (Q a).baseChange K (F (src a) z)

variable {F : ∀ i, (K ⊗[k] X i) ≃ₗ[K] (K ⊗[k] Y i)}

theorem ExtendedIso.symm (h : ExtendedIso P Q F) :
    ExtendedIso Q P (fun i => (F i).symm) := by
  intro a z
  apply (F (dst a)).injective
  rw [LinearEquiv.apply_symm_apply,h a,LinearEquiv.apply_symm_apply]

theorem ExtendedIso.coefficients (h : ExtendedIso P Q F) (ℓ : K →ₗ[k] k) :
    (fun i => contract (F i).toLinearMap ℓ) ∈ Hom P Q := by
  intro a x
  change coeff ℓ (F (dst a) (1 ⊗ₜ[k] P a x)) =
    Q a (coeff ℓ (F (src a) (1 ⊗ₜ[k] x)))
  rw [← LinearMap.baseChange_tmul,h a,coeff_baseChange]

def ExtendedIso.witness (h : ExtendedIso P Q F) (i : ι) :
    Witness ((vertices P Q).atH i) ((vertices P Q).atJ i) K where
  iso := F i
  toH ℓ := ⟨_,h.coefficients ℓ,rfl⟩
  toJ ℓ := ⟨_,h.symm.coefficients ℓ,rfl⟩

variable [∀ i, FiniteDimensional k (X i)] [∀ i, FiniteDimensional k (Y i)]

/-- Reflection on an arbitrary small quiver with pointwise finite dimensions.
No bound on the dimensions, number of vertices or arrows is imposed. -/
theorem reflect (h : ExtendedIso P Q F) :
    ∃ f : ∀ i, X i ≃ₗ[k] Y i, ∀ a x, f (dst a) (P a x) = Q a (f (src a) x) := by
  obtain ⟨u,v,hi,hr⟩ := (vertices P Q).glue h.witness
  refine ⟨fun i => LinearEquiv.ofLinear (u i) (v i)
    (LinearMap.ext (hi i).2) (LinearMap.ext (hi i).1),?_⟩
  intro a x
  obtain ⟨f,hf,_,_,he⟩ := hr {src a,dst a} (by simp)
  change u (dst a) (P a x) = Q a (u (src a) x)
  rw [← (he (dst a) (by simp)).1,← (he (src a) (by simp)).1]
  exact hf a x

end Diagram

/-- The reflection lemma common to Universality and Windows.
The argument does not require the functor laws, hence covers all diagrams satisfying them. -/
theorem poset_reflection {ι : Type t} [Preorder ι]
    {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
    {X : ι → Type v} {Y : ι → Type r}
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [∀ i, FiniteDimensional k (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)] [∀ i, FiniteDimensional k (Y i)]
    (P : ∀ i j, i ≤ j → X i →ₗ[k] X j) (Q : ∀ i j, i ≤ j → Y i →ₗ[k] Y j)
    (F : ∀ i, (K ⊗[k] X i) ≃ₗ[K] (K ⊗[k] Y i))
    (h : ∀ i j (a : i ≤ j) z, F j ((P i j a).baseChange K z) =
      (Q i j a).baseChange K (F i z)) :
    ∃ f : ∀ i, X i ≃ₗ[k] Y i, ∀ i j (a : i ≤ j) x, f j (P i j a x) = Q i j a (f i x) := by
  let A := {p : ι × ι // p.1 ≤ p.2}
  let src (a : A) := a.val.1
  let dst (a : A) := a.val.2
  have H : Diagram.ExtendedIso (src := src) (dst := dst) (X := X) (Y := Y)
      (fun a => P _ _ a.property) (fun a => Q _ _ a.property) F := fun a => h _ _ a.property
  obtain ⟨f,hf⟩ := Diagram.reflect H
  exact ⟨f,fun i j a => hf ⟨(i,j),a⟩⟩

/-! ## From finite realizability to the double dual -/

section Bidual
variable {ι : Type t} {k : Type u} [Field k] {M : Type s} [AddCommGroup M] [Module k M]
    {Z : ι → Type v} [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]

/-- Finite realizability makes evaluation well defined on the subspace of
functionals whose value is forced by finitely many observations. -/
theorem realize_bidual (p : ∀ i, M →ₗ[k] Z i) (z : ∀ i, Z i)
    (h : ∀ s : Set ι, s.Finite → ∃ m, ∀ i ∈ s, p i m = z i) :
    ∃ φ : Module.Dual k (Module.Dual k M),
      ∀ i, (p i).dualMap.dualMap φ = Module.Dual.eval k (Z i) (z i) := by
  let forces (ℓ : Module.Dual k M) (a : k) :=
    ∃ s : Set ι, s.Finite ∧ ∀ m, (∀ i ∈ s, p i m = z i) → ℓ m = a
  have unique {ℓ a b} (ha : forces ℓ a) (hb : forces ℓ b) : a = b := by
    obtain ⟨s,hs,hs'⟩ := ha
    obtain ⟨t,ht,ht'⟩ := hb
    obtain ⟨m,hm⟩ := h (s ∪ t) (hs.union ht)
    exact (hs' m (fun _ hi => hm _ (.inl hi))).symm.trans (ht' m (fun _ hi => hm _ (.inr hi)))
  have add {ℓ f a b} (ha : forces ℓ a) (hb : forces f b) : forces (ℓ+f) (a+b) := by
    obtain ⟨s,hs,hs'⟩ := ha
    obtain ⟨t,ht,ht'⟩ := hb
    exact ⟨s ∪ t,hs.union ht,fun m hm =>
      congrArg₂ (·+·) (hs' m (fun _ hi => hm _ (.inl hi))) (ht' m (fun _ hi => hm _ (.inr hi)))⟩
  have scale (c : k) {ℓ a} (ha : forces ℓ a) : forces (c • ℓ) (c • a) := by
    obtain ⟨s,hs,hs'⟩ := ha
    exact ⟨s,hs,fun m hm => congrArg (c • ·) (hs' m hm)⟩
  let L : Submodule k (Module.Dual k M) :=
    { carrier := {ℓ | ∃ a, forces ℓ a}
      zero_mem' := ⟨0,∅,Set.finite_empty,fun _ _ => rfl⟩
      add_mem' := by
        rintro ℓ f ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨_,add ha hb⟩
      smul_mem' := by
        rintro c ℓ ⟨a,ha⟩
        exact ⟨_,scale c ha⟩ }
  have forced (ℓ : L) : ∃ a, forces ℓ.val a := ℓ.property
  choose val hv using forced
  let d : L →ₗ[k] k :=
    { toFun := val
      map_add' := fun x y => unique (hv (x+y)) (add (hv x) (hv y))
      map_smul' := fun c x => unique (hv (c • x)) (scale c (hv x)) }
  obtain ⟨φ,hφ⟩ := d.exists_extend
  refine ⟨φ,fun i => LinearMap.ext fun r => ?_⟩
  have hr : forces ((p i).dualMap r) (r (z i)) :=
    ⟨{i},Set.finite_singleton _,fun m hm => congrArg r (hm _ (Set.mem_singleton _))⟩
  let ℓ : L := ⟨_,⟨_,hr⟩⟩
  exact (LinearMap.congr_fun hφ ℓ).trans (unique (hv ℓ) hr)

end Bidual

/-! ## Observations of finite-rank arrows, with unrestricted vertex spaces -/

namespace Diagram
variable {ι : Type t} {A : Type s} {src dst : A → ι}
  {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
  {X : ι → Type v} {Y : ι → Type r}
  [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
  {P : ∀ a : A, X (src a) →ₗ[k] X (dst a)}
  {Q : ∀ a : A, Y (src a) →ₗ[k] Y (dst a)}

variable (P Q) in
/-- The map of arrow images supplied by an actual morphism of diagrams. -/
def imageMap (a : A) : Hom P Q →ₗ[k] (LinearMap.range (P a) →ₗ[k] LinearMap.range (Q a)) where
  toFun f := ((f.val (dst a)).comp (LinearMap.range (P a)).subtype).codRestrict
    (LinearMap.range (Q a)) (by
      rintro ⟨_,x,rfl⟩
      exact ⟨f.val (src a) x, (f.property a x).symm⟩)
  map_add' _ _ := by exact LinearMap.ext fun _ => Subtype.ext rfl
  map_smul' _ _ := by exact LinearMap.ext fun _ => Subtype.ext rfl

@[simp] theorem imageMap_apply (a : A) (f : Hom P Q) (x : LinearMap.range (P a)) :
    (imageMap P Q a f x).val = f.val (dst a) x.val := rfl

variable (P Q) in
def images {B : Type*} (j : B → A) :
    Hom P Q →ₗ[k] (∀ i, LinearMap.range (P (j i)) →ₗ[k] LinearMap.range (Q (j i))) :=
  LinearMap.pi fun i => imageMap P Q (j i)

theorem images_triple {B : Type*} {j : B → A}
    {a c : ∀ i, LinearMap.range (P (j i)) →ₗ[k] LinearMap.range (Q (j i))}
    {b : ∀ i, LinearMap.range (Q (j i)) →ₗ[k] LinearMap.range (P (j i))}
    (ha : a ∈ LinearMap.range (images P Q j)) (hb : b ∈ LinearMap.range (images Q P j))
    (hc : c ∈ LinearMap.range (images P Q j)) :
    (fun i => a i ∘ₗ b i ∘ₗ c i) ∈ LinearMap.range (images P Q j) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  exact ⟨⟨_,triple a.property b.property c.property⟩,funext fun i => LinearMap.ext fun _ =>
    Subtype.ext rfl⟩

variable (P Q) in
def observations {B : Type*} (j : B → A) :
    System k (fun i => LinearMap.range (P (j i))) (fun i => LinearMap.range (Q (j i))) where
  H := LinearMap.range (images P Q j)
  J := LinearMap.range (images Q P j)
  hjh := images_triple
  jhj := images_triple

end Diagram

section ImageExtension
variable {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
  {X : Type v} [AddCommGroup X] [Module k X]
  {Y : Type r} [AddCommGroup Y] [Module k Y]

variable (K) in
def embed (S : Submodule k Y) := S.subtype.baseChange K

variable (K) in
def project (S : Submodule k Y) := S.subtype.leftInverse.baseChange K

theorem retract (S : Submodule k Y) (z : K ⊗[k] S) :
    project K S (embed K S z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    simp only [project, embed, LinearMap.baseChange_tmul,
      LinearMap.leftInverse_apply_of_inj S.ker_subtype]
  | add _ _ h h' => simp only [map_add,h,h']

theorem project_image (p : X →ₗ[k] Y) (z : K ⊗[k] X) :
    embed K (LinearMap.range p) (project K (LinearMap.range p) (p.baseChange K z)) =
      p.baseChange K z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    let y : LinearMap.range p := ⟨p x,x,rfl⟩
    have h : p.baseChange K (a ⊗ₜ[k] x) = embed K (LinearMap.range p) (a ⊗ₜ[k] y) := by
      simp only [embed,LinearMap.baseChange_tmul]
      rfl
    rw [h,retract]
  | add _ _ h h' => simp only [map_add,h,h']

theorem embed_injective (K : Type w) [Field K] [Algebra k K] (S : Submodule k Y) :
    Function.Injective (embed K S) :=
  (show Function.LeftInverse (project K S) (embed K S) from retract S).injective

end ImageExtension

namespace Diagram
variable {ι : Type t} {A : Type s} {src dst : A → ι}
  {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
  {X : ι → Type v} {Y : ι → Type r}
  [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
  {P : ∀ a : A, X (src a) →ₗ[k] X (dst a)}
  {Q : ∀ a : A, Y (src a) →ₗ[k] Y (dst a)}
variable {F : ∀ i, (K ⊗[k] X i) ≃ₗ[K] (K ⊗[k] Y i)}

variable (P Q F) in
def onImage (a : A) :
    (K ⊗[k] LinearMap.range (P a)) →ₗ[K] (K ⊗[k] LinearMap.range (Q a)) :=
  project K (LinearMap.range (Q a)) ∘ₗ (F (dst a)).toLinearMap ∘ₗ
    embed K (LinearMap.range (P a))

theorem ExtendedIso.embed_onImage (h : ExtendedIso P Q F) (a : A)
    (z : K ⊗[k] LinearMap.range (P a)) :
    embed K (LinearMap.range (Q a)) (onImage P Q F a z) =
      F (dst a) (embed K (LinearMap.range (P a)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x =>
    obtain ⟨v,hv⟩ := x.property
    have e : embed K (LinearMap.range (P a)) (c ⊗ₜ[k] x) =
        (P a).baseChange K (c ⊗ₜ[k] v) := by
      simp only [embed,LinearMap.baseChange_tmul,Submodule.subtype_apply,hv]
    simp only [onImage, LinearMap.comp_apply, LinearEquiv.coe_coe,e,h a,project_image]
  | add _ _ h h' => simp only [map_add,h,h']

theorem ExtendedIso.undo (h : ExtendedIso P Q F) (a : A) :
    (onImage Q P (fun i => (F i).symm) a) ∘ₗ (onImage P Q F a) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply embed_injective K (LinearMap.range (P a))
  rw [LinearMap.comp_apply,h.symm.embed_onImage,h.embed_onImage,
    LinearEquiv.symm_apply_apply, LinearMap.id_apply]

def ExtendedIso.arrowIso (h : ExtendedIso P Q F) (a : A) :
    (K ⊗[k] LinearMap.range (P a)) ≃ₗ[K] (K ⊗[k] LinearMap.range (Q a)) :=
  LinearEquiv.ofLinear (onImage P Q F a) (onImage Q P (fun i => (F i).symm) a)
    (h.symm.undo a) (h.undo a)

theorem ExtendedIso.contract_image (h : ExtendedIso P Q F) (a : A) (ℓ : K →ₗ[k] k) :
    imageMap P Q a ⟨_,h.coefficients ℓ⟩ = contract (onImage P Q F a) ℓ := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change coeff ℓ (F (dst a) (1 ⊗ₜ[k] x.val)) = (LinearMap.range (Q a)).subtype
    (coeff ℓ (onImage P Q F a (1 ⊗ₜ[k] x)))
  rw [← coeff_baseChange]
  change _ = coeff ℓ (embed K _ _)
  rw [h.embed_onImage]
  simp only [embed, LinearMap.baseChange_tmul, Submodule.subtype_apply]

def ExtendedIso.observationWitness (h : ExtendedIso P Q F) {B : Type*} (j : B → A) (i : B) :
    Witness ((observations P Q j).atH i) ((observations P Q j).atJ i) K where
  iso := h.arrowIso (j i)
  toH ℓ := ⟨_,⟨⟨_, h.coefficients ℓ⟩,rfl⟩,h.contract_image (j i) ℓ⟩
  toJ ℓ := ⟨_,⟨⟨_, h.symm.coefficients ℓ⟩,rfl⟩,h.symm.contract_image (j i) ℓ⟩

/-- Simultaneous inverse maps on all selected images. Each finite specification
is realized together by a single pair of natural maps on the original diagrams. -/
theorem finite_rank_gluing (h : ExtendedIso P Q F) {B : Type*} (j : B → A)
    [∀ i, FiniteDimensional k (LinearMap.range (P (j i)))]
    [∀ i, FiniteDimensional k (LinearMap.range (Q (j i)))] :
    ∃ (f : ∀ i, LinearMap.range (P (j i)) →ₗ[k] LinearMap.range (Q (j i)))
      (g : ∀ i, LinearMap.range (Q (j i)) →ₗ[k] LinearMap.range (P (j i))),
      (∀ i, Inverse (f i) (g i)) ∧
      ∀ s : Set B, s.Finite → ∃ a : Hom P Q, ∃ b : Hom Q P,
        ∀ i ∈ s, imageMap P Q (j i) a = f i ∧ imageMap Q P (j i) b = g i := by
  obtain ⟨f,g,hi,tr⟩ := (observations P Q j).glue (h.observationWitness j)
  refine ⟨f,g,hi,fun s hs => ?_⟩
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩ := tr s hs
  exact ⟨a,b,e⟩

/-- The finite observations lemma for a switch, including the double-dual
conclusion. This is valid over every field for arbitrary vertex dimensions. -/
theorem observed_switch (h : ExtendedIso P Q F) {B : Type*} (j : B → A)
    [∀ i, FiniteDimensional k (LinearMap.range (P (j i)))]
    [∀ i, FiniteDimensional k (LinearMap.range (Q (j i)))] :
    ∃ (φ : Module.Dual k (Module.Dual k (Hom P Q)))
      (ψ : Module.Dual k (Module.Dual k (Hom Q P))),
      ∀ i, ∃ f g, Inverse f g ∧
        (imageMap P Q (j i)).dualMap.dualMap φ = Module.Dual.eval k _ f ∧
        (imageMap Q P (j i)).dualMap.dualMap ψ = Module.Dual.eval k _ g := by
  obtain ⟨f,g,hi,tr⟩ := finite_rank_gluing h j
  obtain ⟨φ,hφ⟩ := realize_bidual (fun i => imageMap P Q (j i)) f (by
    intro s hs
    obtain ⟨a,_,e⟩ := tr s hs
    exact ⟨a,fun i hi => (e i hi).1⟩)
  obtain ⟨ψ,hψ⟩ := realize_bidual (fun i => imageMap Q P (j i)) g (by
    intro s hs
    obtain ⟨_,b,e⟩ := tr s hs
    exact ⟨b,fun i hi => (e i hi).2⟩)
  exact ⟨φ,ψ,fun i => ⟨f i,g i,hi i,hφ i,hψ i⟩⟩

end Diagram

/-! ## Coherence on arbitrary families of finite-rank intervals -/

theorem reflect_finiteness {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
    {X : Type v} [AddCommGroup X] [Module k X] {Y : Type r} [AddCommGroup Y] [Module k Y]
    (e : (K ⊗[k] X) ≃ₗ[K] (K ⊗[k] Y)) [FiniteDimensional k X] : FiniteDimensional k Y := by
  letI : FiniteDimensional K (K ⊗[k] X) := Module.Finite.of_basis ((finBasis k X).baseChange K)
  letI : FiniteDimensional K (K ⊗[k] Y) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let b := Module.Free.chooseBasis k Y
  letI := Module.Finite.finite_basis (b.baseChange K)
  exact Module.Finite.of_basis b

namespace Persistence
variable {ι : Type t} [Preorder ι]
    {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]
    {X : ι → Type v} {Y : ι → Type r}
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
    {P : ∀ i j, i ≤ j → X i →ₗ[k] X j} {Q : ∀ i j, i ≤ j → Y i →ₗ[k] Y j}
    {R : ι → ι → Prop}

variable (P) in
def Composes : Prop :=
  ∀ i j l (h : i ≤ j) (g : j ≤ l) x, P j l g (P i j h x) = P i l (h.trans g) x

variable (P Q R) in
/-- All chosen finite-rank intervals share a single coherent family of maps. -/
structure Coherent where
  f : ∀ i j, i ≤ j → R i j → X i →ₗ[k] Y j
  g : ∀ i j, i ≤ j → R i j → Y i →ₗ[k] X j
  sqF : ∀ i j l m (a : i ≤ j) (b : l ≤ m) (r : R i j) (s : R l m)
    (u : i ≤ l) (v : j ≤ m) x, f l m b s (P i l u x) = Q j m v (f i j a r x)
  sqG : ∀ i j l m (a : i ≤ j) (b : l ≤ m) (r : R i j) (s : R l m)
    (u : i ≤ l) (v : j ≤ m) y, g l m b s (Q i l u y) = P j m v (g i j a r y)
  gf : ∀ i j l (a : i ≤ j) (b : j ≤ l) (r : R i j) (s : R j l) x,
    g j l b s (f i j a r x) = P i l (a.trans b) x
  fg : ∀ i j l (a : i ≤ j) (b : j ≤ l) (r : R i j) (s : R j l) y,
    f j l b s (g i j a r y) = Q i l (a.trans b) y

/-- A switch descends coherently on all selected finite-rank intervals. It is enough
to test finite rank on the source, since the arrow images become isomorphic over K. -/
theorem coherent_switch (hp : Composes P) (hq : Composes Q)
    (F : ∀ i, (K ⊗[k] X i) ≃ₗ[K] (K ⊗[k] Y i))
    (h : ∀ i j (a : i ≤ j) z, F j ((P i j a).baseChange K z) =
      (Q i j a).baseChange K (F i z))
    (hr : ∀ i j (a : i ≤ j), R i j → FiniteDimensional k (LinearMap.range (P i j a))) :
    Nonempty (Coherent P Q R) := by
  let A := {p : ι × ι // p.1 ≤ p.2}
  let src (a : A) := a.val.1
  let dst (a : A) := a.val.2
  let B := {a : A // R (src a) (dst a)}
  let pick (i j : ι) (a : i ≤ j) (r : R i j) : B := ⟨⟨(i,j),a⟩,r⟩
  let S (a : A) := P (src a) (dst a) a.property
  let T (a : A) := Q (src a) (dst a) a.property
  have H : Diagram.ExtendedIso (src := src) (dst := dst) (X := X) (Y := Y) S T F :=
    fun a => h _ _ a.property
  letI : ∀ b : B, FiniteDimensional k (LinearMap.range (S b.val)) :=
    fun b => hr _ _ b.val.property b.property
  letI : ∀ b : B, FiniteDimensional k (LinearMap.range (T b.val)) :=
    fun b => reflect_finiteness (H.arrowIso b.val)
  obtain ⟨u,v,huv,finite⟩ := Diagram.finite_rank_gluing H (fun b : B => b.val)
  let f (i j : ι) (a : i ≤ j) (r : R i j) : X i →ₗ[k] Y j :=
    (LinearMap.range (Q i j a)).subtype ∘ₗ u (pick i j a r) ∘ₗ (P i j a).rangeRestrict
  let g (i j : ι) (a : i ≤ j) (r : R i j) : Y i →ₗ[k] X j :=
    (LinearMap.range (P i j a)).subtype ∘ₗ v (pick i j a r) ∘ₗ (Q i j a).rangeRestrict
  have pair (b c : B) : ∃ (p : Diagram.Hom S T) (q : Diagram.Hom T S),
      ∀ d : B, d = b ∨ d = c →
        Diagram.imageMap S T d.val p = u d ∧ Diagram.imageMap T S d.val q = v d := by
    obtain ⟨p,q,he⟩ := finite {b,c} (by simp)
    exact ⟨p,q,fun d hd => he d (by simpa using hd)⟩
  have hf {p : Diagram.Hom S T} {i j : ι} {a : i ≤ j} {r : R i j}
      (he : Diagram.imageMap S T (pick i j a r).val p = u (pick i j a r)) (x) :
      f i j a r x = p.val j (P i j a x) := by
    unfold f
    rw [← he]
    rfl
  have hg {q : Diagram.Hom T S} {i j : ι} {a : i ≤ j} {r : R i j}
      (he : Diagram.imageMap T S (pick i j a r).val q = v (pick i j a r)) (y) :
      g i j a r y = q.val j (Q i j a y) := by
    unfold g
    rw [← he]
    rfl
  have np (p : Diagram.Hom S T) (i j : ι) (a : i ≤ j) (x) :
      p.val j (P i j a x) = Q i j a (p.val i x) := p.property ⟨(i,j),a⟩ x
  have nq (q : Diagram.Hom T S) (i j : ι) (a : i ≤ j) (y) :
      q.val j (Q i j a y) = P i j a (q.val i y) := q.property ⟨(i,j),a⟩ y
  refine ⟨⟨f,g,?_,?_,?_,?_⟩⟩
  · intro i j l m a b r s e d x
    obtain ⟨p,q,w⟩ := pair (pick i j a r) (pick l m b s)
    rw [hf (w _ (.inr rfl)).1,hf (w _ (.inl rfl)).1,← np p,hp,hp]
  · intro i j l m a b r s e d y
    obtain ⟨p,q,w⟩ := pair (pick i j a r) (pick l m b s)
    rw [hg (w _ (.inr rfl)).2,hg (w _ (.inl rfl)).2,← nq q,hq,hq]
  · intro i j l a b r s x
    obtain ⟨p,q,w⟩ := pair (pick i j a r) (pick j l b s)
    have hqf : q.val j (f i j a r x) = P i j a x := by
      have h' := (huv (pick i j a r)).1 ((P i j a).rangeRestrict x)
      rw [← (w _ (.inl rfl)).2] at h'
      exact congrArg Subtype.val h'
    rw [hg (w _ (.inr rfl)).2,nq q,hqf,hp]
  · intro i j l a b r s y
    obtain ⟨p,q,w⟩ := pair (pick i j a r) (pick j l b s)
    have hpg : p.val j (g i j a r y) = Q i j a y := by
      have h' := (huv (pick i j a r)).2 ((Q i j a).rangeRestrict y)
      rw [← (w _ (.inl rfl)).1] at h'
      exact congrArg Subtype.val h'
    rw [hf (w _ (.inr rfl)).1,np p,hpg,hq]

end Persistence

end TensorTDA.R3.FieldReflection
end

/-! ## Eliminating finite paths of switches and ordinary interleavings

The comparison variables in opposite directions will be specialized independently.
The mixed return for one finite-rank arrow is preserved by concatenation. A linear
functional extending eventual scalar values then closes the two endpoint maps.
-/

noncomputable section
namespace TensorTDA.R3.FieldReflection.Paths
open TensorProduct Module
universe u v w t
abbrev Grade (ι : Type t) := ι → ℝ

variable {ι : Type t} {k : Type u} [Field k] {K : Type w} [Field K] [Algebra k K]

def shift (d : ℝ) (p : Grade ι) : Grade ι := fun i => p i + d

def Gap (d : ℝ) (p q : Grade ι) : Prop := shift d p ≤ q

variable {p q r s : Grade ι} {d e c : ℝ}

theorem shift_mono (d : ℝ) (h : p ≤ q) : shift d p ≤ shift d q :=
  fun i => add_le_add_left (h i) _

theorem shift_le (h : 0 ≤ d) (p : Grade ι) : p ≤ shift d p :=
  fun _ => le_add_of_nonneg_right h

theorem gap_self (d : ℝ) (p : Grade ι) : Gap d p (shift d p) := le_rfl
theorem Gap.le (a : Gap d p q) (hd : 0 ≤ d) : p ≤ q := (shift_le hd p).trans a
theorem Gap.pre (a : Gap d q r) (h : p ≤ q) : Gap d p r := (shift_mono d h).trans a
theorem Gap.post (a : Gap d p q) (h : q ≤ r) : Gap d p r := le_trans a h
theorem Gap.weaken (a : Gap d p q) (h : e ≤ d) : Gap e p q :=
  fun i => le_trans (add_le_add_right h (p i)) (a i)
theorem Gap.split (a : Gap c p q) (h : d+e=c) : Gap e (shift d p) q := by
  intro i
  change p i + d + e ≤ q i
  rw [add_assoc,h]
  exact a i

structure Object (k : Type u) [Field k] (ι : Type t) where
  V : Grade ι → Type v
  [group : ∀ p, AddCommGroup (V p)]
  [moduleV : ∀ p, Module k (V p)]
  map : ∀ p q, p ≤ q → V p →ₗ[k] V q
  refl : ∀ p x, map p p le_rfl x = x
  comp : ∀ p q r (a : p ≤ q) (b : q ≤ r) x, map q r b (map p q a x) = map p r (a.trans b) x

attribute [instance] Object.group Object.moduleV

variable {X Y Z : Object.{u,v,t} k ι}

def Pfd (X : Object k ι) : Prop := ∀ p, FiniteDimensional k (X.V p)
def QTame (X : Object k ι) : Prop :=
  ∀ p q (h : p ≤ q), (∀ i, p i < q i) → FiniteDimensional k (LinearMap.range (X.map p q h))

/-- Comparisons evaluated at any sufficiently late target. -/
structure Move (X Y : Object.{u,v,t} k ι) (d : ℝ) where
  app : ∀ p q, Gap d p q → X.V p →ₗ[k] Y.V q
  pre : ∀ p q r (a : p ≤ q) (b : Gap d q r) x,
    app q r b (X.map p q a x) = app p r (b.pre a) x
  post : ∀ p q r (a : Gap d p q) (b : q ≤ r) x,
    Y.map q r b (app p q a x) = app p r (a.post b) x

/-- The intermediate grade is fixed at the earliest allowed value. -/
def Move.thenAt (f : Move X Y d) (g : Move Y Z e) (h : d+e=c) : Move X Z c where
  app p q a := g.app (shift d p) q (a.split h) ∘ₗ f.app p _ (gap_self d p)
  pre p q r a b x := by
    simp only [LinearMap.comp_apply]
    rw [f.pre]
    have he := f.post p _ _ (gap_self d p) (shift_mono d a) x
    rw [← he,g.pre]
  post p q r a b x := by
    simp only [LinearMap.comp_apply,g.post]

/-- A standard comparison at the exact shift. -/
structure Comparison (X Y : Object.{u,v,t} k ι) (d : ℝ) where
  app : ∀ p, X.V p →ₗ[k] Y.V (shift d p)
  natural : ∀ p q (a : p ≤ q) x,
    app q (X.map p q a x) = Y.map _ _ (shift_mono d a) (app p x)

def Comparison.long (f : Comparison X Y d) : Move X Y d where
  app p q a := Y.map _ q a ∘ₗ f.app p
  pre p q r a b x := by simp only [LinearMap.comp_apply,f.natural,Y.comp]
  post p q r a b x := by simp only [LinearMap.comp_apply,Y.comp]

def Move.short (f : Move X Y d) : Comparison X Y d where
  app p := f.app _ _ (gap_self d p)
  natural p q a x := by rw [f.pre,f.post]

def Returns (hd : 0 ≤ d) (f : Comparison X Y d) (g : Comparison Y X d) : Prop :=
  ∀ p x, g.app (shift d p) (f.app p x) =
    X.map _ _ ((shift_le hd p).trans (shift_le hd _)) x

structure Interleaving (X Y : Object.{u,v,t} k ι) (d : ℝ) where
  nonneg : 0 ≤ d
  f : Comparison X Y d
  g : Comparison Y X d
  gf : Returns nonneg f g
  fg : Returns nonneg g f

theorem Returns.long {hd : 0 ≤ d} {f : Comparison X Y d} {g : Comparison Y X d}
    (h : Returns hd f g) (a : Gap d p q) (b : q ≤ r) (z : Gap d r s) (x : X.V p) :
    g.long.app r s z (Y.map q r b (f.long.app p q a x)) =
      X.map p s (((a.le hd).trans b).trans (z.le hd)) x := by
  simp only [Comparison.long,LinearMap.comp_apply,Y.comp,g.natural,h p,X.comp]

abbrev Arrow (ι : Type t) := {a : Grade ι × Grade ι // a.1 ≤ a.2}
abbrev Index (ι : Type t) := Finset (Arrow ι)

/-- For an arbitrary finite-rank intervening arrow, the two maps can come from
independently chosen sufficiently late indices. The common tail matters. -/
def Mixed (hd : 0 ≤ d) (f : Index ι → Move X Y d) (g : Index ι → Move Y X d) : Prop :=
  ∀ p q r s (a : Gap d p q) (b : q ≤ r) (z : Gap d r s),
    FiniteDimensional k (LinearMap.range (Y.map q r b)) →
    ∃ u : Index ι, ∀ i, u ⊆ i → ∀ j, u ⊆ j → ∀ x,
      (g i).app r s z (Y.map q r b ((f j).app p q a x)) =
        X.map p s (((a.le hd).trans b).trans (z.le hd)) x

structure Approx (X Y : Object.{u,v,t} k ι) (d : ℝ) where
  nonneg : 0 ≤ d
  f : Index ι → Move X Y d
  g : Index ι → Move Y X d
  gf : Mixed nonneg f g
  fg : Mixed nonneg g f

def Interleaving.approx (w : Interleaving X Y d) : Approx X Y d where
  nonneg := w.nonneg
  f _ := w.f.long
  g _ := w.g.long
  gf _ _ _ _ a b z _ := ⟨∅,fun _ _ _ _ => w.gf.long a b z⟩
  fg _ _ _ _ a b z _ := ⟨∅,fun _ _ _ _ => w.fg.long a b z⟩

/-- Finite rank is transported through the middle return, with no hypothesis
on the dimensions of any intervening vertex. -/
theorem Mixed.rank {hd : 0 ≤ d} {f : Index ι → Move X Y d} {g : Index ι → Move Y X d}
    (h : Mixed hd f g) (a : Gap d p q) (b : q ≤ r) (z : Gap d r s)
    (hy : FiniteDimensional k (LinearMap.range (Y.map q r b))) :
    FiniteDimensional k (LinearMap.range (X.map p s (((a.le hd).trans b).trans (z.le hd)))) := by
  obtain ⟨u,hu⟩ := h p q r s a b z hy
  letI := hy
  apply Submodule.finiteDimensional_of_le
    (S₂ := (LinearMap.range (Y.map q r b)).map ((g u).app r s z))
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨(f u).app p q a x,rfl⟩,hu u (Finset.Subset.refl _) u (Finset.Subset.refl _) x⟩

theorem Mixed.thenAt {hd : 0 ≤ d} {he : 0 ≤ e}
    {f : Index ι → Move X Y d} {g : Index ι → Move Y X d}
    {l : Index ι → Move Y Z e} {m : Index ι → Move Z Y e}
    (h : Mixed hd f g) (h' : Mixed he l m) (hc : 0 ≤ c) (de : d+e=c) (ed : e+d=c) :
    Mixed hc (fun i => (f i).thenAt (l i) de) (fun i => (m i).thenAt (g i) ed) := by
  classical
  intro p q r s a b z hy
  let b' := (((a.split de).le he).trans b).trans (shift_le he r)
  have hr : FiniteDimensional k (LinearMap.range (Y.map _ _ b')) :=
    h'.rank (a.split de) b (gap_self e r) hy
  obtain ⟨u,hu⟩ := h' _ _ _ _ (a.split de) b (gap_self e r) hy
  obtain ⟨v,hv⟩ := h _ _ _ _ (gap_self d p) b' (z.split ed) hr
  refine ⟨u ∪ v,?_⟩
  intro i hi j hj x
  have h1 := hu i (Finset.Subset.trans Finset.subset_union_left hi)
    j (Finset.Subset.trans Finset.subset_union_left hj)
  have h2 := hv i (Finset.Subset.trans Finset.subset_union_right hi)
    j (Finset.Subset.trans Finset.subset_union_right hj)
  simp only [Move.thenAt,LinearMap.comp_apply]
  rw [h1]
  exact h2 x

def Approx.trans (a : Approx X Y d) (b : Approx Y Z e) : Approx X Z (d+e) where
  nonneg := add_nonneg a.nonneg b.nonneg
  f i := (a.f i).thenAt (b.f i) rfl
  g i := (b.g i).thenAt (a.g i) (add_comm e d)
  gf := a.gf.thenAt b.gf _ rfl (add_comm e d)
  fg := b.fg.thenAt a.fg _ (add_comm e d) rfl

def src (a : Arrow ι) := a.val.1
def dst (a : Arrow ι) := a.val.2
def arrows (X : Object.{u,v,t} k ι) (a : Arrow ι) : X.V (src a) →ₗ[k] X.V (dst a) :=
  X.map _ _ a.property

abbrev Natural (X Y : Object.{u,v,t} k ι) := Diagram.Hom (arrows X) (arrows Y)

theorem square (f : Natural X Y) (b : q ≤ r) (x : X.V q) :
    f.val r (X.map q r b x) = Y.map q r b (f.val q x) := f.property ⟨(q,r),b⟩ x

def zeroMove (f : Natural X Y) : Move X Y 0 where
  app p q a := f.val q ∘ₗ X.map p q (a.le le_rfl)
  pre p q r a b x := by simp only [LinearMap.comp_apply,X.comp]
  post p q r a b x := by
    simp only [LinearMap.comp_apply,← square f,X.comp]

theorem mixed_zero (f : Index ι → Natural X Y) (g : Index ι → Natural Y X)
    (cross : ∀ a : Arrow ι, FiniteDimensional k (LinearMap.range (arrows Y a)) →
      ∀ i : Index ι, a ∈ i → ∀ j : Index ι, a ∈ j → ∀ x,
        Diagram.imageMap (arrows Y) (arrows X) a (g i)
          (Diagram.imageMap (arrows X) (arrows Y) a (f j) x) = x) :
    Mixed le_rfl (fun i => zeroMove (f i)) (fun i => zeroMove (g i)) := by
  intro p q r s a b z hy
  let t : Arrow ι := ⟨(q,r),b⟩
  refine ⟨{t},?_⟩
  intro i hi j hj x
  have he (w : X.V q) : (g i).val r ((f j).val r (X.map q r b w)) = X.map q r b w :=
    congrArg Subtype.val (cross t hy i (hi (Finset.mem_singleton_self _))
      j (hj (Finset.mem_singleton_self _)) ((arrows X t).rangeRestrict w))
  simp only [zeroMove,LinearMap.comp_apply]
  rw [square (g i),← square (f j),he,X.comp,X.comp]

/-- A free jump in the quotient metric, defined by an actual natural isomorphism
after extension. -/
def Switch (K : Type w) [Field K] [Algebra k K] (X Y : Object.{u,v,t} k ι) : Prop :=
  ∃ F : ∀ p, (K ⊗[k] X.V p) ≃ₗ[K] (K ⊗[k] Y.V p),
    ∀ p q (a : p ≤ q) z, F q ((X.map p q a).baseChange K z) =
      (Y.map p q a).baseChange K (F p z)

theorem Switch.approx (h : Switch K X Y) : Nonempty (Approx X Y 0) := by
  classical
  obtain ⟨F,hF⟩ := h
  have h : Diagram.ExtendedIso (arrows X) (arrows Y) F := fun a => hF _ _ a.property
  let B := {a : Arrow ι // FiniteDimensional k (LinearMap.range (arrows X a))}
  letI : ∀ b : B, FiniteDimensional k (LinearMap.range (arrows X b.val)) := fun b => b.property
  letI : ∀ b : B, FiniteDimensional k (LinearMap.range (arrows Y b.val)) :=
    fun b => reflect_finiteness (h.arrowIso b.val)
  obtain ⟨u,v,huv,hr⟩ := Diagram.finite_rank_gluing h (fun b : B => b.val)
  have sel (s : Index ι) := hr ((fun b : B => b.val) ⁻¹' (s : Set (Arrow ι)))
    (s.finite_toSet.preimage Subtype.val_injective.injOn)
  choose f g he using sel
  refine ⟨⟨le_rfl,fun i => zeroMove (f i),fun i => zeroMove (g i),
    mixed_zero f g ?_,mixed_zero g f ?_⟩⟩
  · intro a ha i hi j hj x
    let b : B := ⟨a,reflect_finiteness (h.arrowIso a).symm⟩
    have e := (huv b).1 x
    rw [← (he i b hi).2,← (he j b hj).1] at e
    exact e
  · intro a ha i hi j hj x
    let b : B := ⟨a,ha⟩
    have e := (huv b).2 x
    rw [← (he i b hi).1,← (he j b hj).2] at e
    exact e

/-- Finite paths, with the delay of every ordinary edge specified and attained. -/
inductive Path (K : Type w) [Field K] [Algebra k K] :
    Object.{u,v,t} k ι → Object.{u,v,t} k ι → ℝ → Prop
  | paid {X Y : Object.{u,v,t} k ι} {d : ℝ} (i : Interleaving X Y d) : Path K X Y d
  | free {X Y : Object.{u,v,t} k ι} (s : Switch K X Y) : Path K X Y 0
  | join {X Y Z : Object.{u,v,t} k ι} {d e : ℝ} (a : Path K X Y d) (b : Path K Y Z e) : Path K X Z (d+e)

theorem Path.approx (h : Path K X Y d) : Nonempty (Approx X Y d) := by
  induction h with
  | paid i => exact ⟨i.approx⟩
  | free s => exact s.approx
  | join _ _ a b =>
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    exact ⟨a.trans b⟩

section Limit
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The only scalar limit law used is agreement with constants on tails. -/
def Tail (L : (Index ι → k) →ₗ[k] k) : Prop :=
  ∀ (z : Index ι → k) (c : k) (s : Index ι), (∀ i, s ⊆ i → z i = c) → L z = c

theorem tail_exists (k : Type u) [Field k] (ι : Type t) :
    ∃ L : (Index ι → k) →ₗ[k] k, Tail L := by
  classical
  let N : Submodule k (Index ι → k) :=
    { carrier := {z | ∃ s : Index ι, ∀ i, s ⊆ i → z i = 0}
      zero_mem' := ⟨∅,fun _ _ => rfl⟩
      add_mem' := by
        rintro z w ⟨s,h⟩ ⟨t,g⟩
        refine ⟨s ∪ t,fun i hi => ?_⟩
        rw [Pi.add_apply,h i (Finset.Subset.trans Finset.subset_union_left hi),
          g i (Finset.Subset.trans Finset.subset_union_right hi),zero_add]
      smul_mem' := by
        rintro c z ⟨s,h⟩
        exact ⟨s,fun i hi => by rw [Pi.smul_apply,h i hi,smul_zero]⟩ }
  have h1 : (1 : Index ι → k) ∉ N := by
    rintro ⟨s,h⟩
    exact one_ne_zero (h s (Finset.Subset.refl s))
  obtain ⟨L,hL,hL1⟩ := LinearMap.exists_extend_of_notMem (0 : N →ₗ[k] k) h1 1
  refine ⟨L,fun z c s h => ?_⟩
  have hn : z - c • (1 : Index ι → k) ∈ N :=
    ⟨s,fun i hi => by simp [h i hi]⟩
  have eq : L (z - c • (1 : Index ι → k)) = 0 := LinearMap.congr_fun hL ⟨_,hn⟩
  rwa [map_sub,map_smul,hL1,smul_eq_mul,mul_one,sub_eq_zero] at eq

def Represents (L : (Index ι → k) →ₗ[k] k) (z : Index ι → V) (x : V) : Prop :=
  ∀ ℓ : Module.Dual k V, ℓ x = L (fun i => ℓ (z i))

theorem sep {x y : V} (h : ∀ ℓ : Module.Dual k V, ℓ x = ℓ y) : x = y :=
  Module.eval_apply_injective k (LinearMap.ext h)

theorem finite_limit (L : (Index ι → k) →ₗ[k] k) [FiniteDimensional k V]
    (z : Index ι → V) : ∃ x, Represents L z x := by
  let H : Module.Dual k (Module.Dual k V) :=
    { toFun := fun ℓ => L (fun i => ℓ (z i))
      map_add' := fun f g => map_add L (fun i => f (z i)) (fun i => g (z i))
      map_smul' := fun c f => map_smul L c (fun i => f (z i)) }
  exact ⟨(Module.evalEquiv k V).symm H,fun ℓ => Module.apply_evalEquiv_symm_apply k V ℓ H⟩

theorem subspace_limit (L : (Index ι → k) →ₗ[k] k)
    (N : Submodule k V) [FiniteDimensional k N]
    (z : Index ι → V) (h : ∀ i, z i ∈ N) : ∃ x, Represents L z x := by
  obtain ⟨x,hx⟩ := finite_limit L (fun i => (⟨z i,h i⟩ : N))
  exact ⟨x.val,fun ℓ => hx (ℓ.comp N.subtype)⟩

theorem map_limit {U : Type*} [AddCommGroup U] [Module k U]
    (L : (Index ι → k) →ₗ[k] k) (N : Submodule k V) [FiniteDimensional k N]
    (f : Index ι → U →ₗ[k] V) (h : ∀ i x, f i x ∈ N) :
    ∃ g : U →ₗ[k] V, ∀ x, Represents L (fun i => f i x) (g x) := by
  choose g hg using (fun x => subspace_limit L N (fun i => f i x) (fun i => h i x))
  have add (x y : U) : g (x+y) = g x + g y := by
    apply sep (k := k)
    intro ℓ
    rw [hg, map_add,hg,hg,← map_add]
    congr 1
    funext i
    simp
  have scale (c : k) (x : U) : g (c • x) = c • g x := by
    apply sep (k := k)
    intro ℓ
    rw [hg,map_smul,hg,← map_smul]
    congr 1
    funext i
    simp
  exact ⟨⟨⟨g,add⟩,scale⟩,hg⟩

end Limit

theorem shift_mono_time (h : d ≤ e) (p : Grade ι) : shift d p ≤ shift e p :=
  fun i => add_le_add_right h (p i)

/-- Only these images need be finite dimensional at the two endpoints. -/
def FiniteWindow (X : Object.{u,v,t} k ι) (h : d ≤ e) : Prop :=
  ∀ p, FiniteDimensional k (LinearMap.range (X.map _ _ (shift_mono_time h p)))

theorem QTame.window (h : QTame X) (hde : d < e) : FiniteWindow X hde.le :=
  fun p => h _ _ _ (fun i => add_lt_add_right hde (p i))

theorem Pfd.window (h : Pfd X) (hde : d ≤ e) : FiniteWindow X hde := by
  intro p
  letI := h (shift d p)
  infer_instance

/-- A pointwise limit comparison at the enlarged delay. -/
def AtLimit (L : (Index ι → k) →ₗ[k] k) (hde : d ≤ e)
    (f : Index ι → Move X Y d) (F : Comparison X Y e) : Prop :=
  ∀ p x, Represents L (fun i => (f i).app p _ (shift_mono_time hde p) x) (F.app p x)

theorem limit_comparison (L : (Index ι → k) →ₗ[k] k) {hde : d ≤ e}
    (hy : FiniteWindow Y hde) (f : Index ι → Move X Y d) :
    ∃ F : Comparison X Y e, AtLimit L hde f F := by
  have ex (p : Grade ι) : ∃ g : X.V p →ₗ[k] Y.V (shift e p),
      ∀ x, Represents L (fun i => (f i).app p _ (shift_mono_time hde p) x) (g x) := by
    letI := hy p
    exact map_limit L (LinearMap.range (Y.map _ _ (shift_mono_time hde p)))
      (fun i => (f i).app p _ (shift_mono_time hde p))
      (fun i x => ⟨_,(f i).post p _ _ (gap_self d p) (shift_mono_time hde p) x⟩)
  choose g hg using ex
  refine ⟨⟨g,?_⟩,hg⟩
  intro p q a x
  apply sep (k := k)
  intro ℓ
  rw [hg]
  exact Eq.trans (congrArg L (funext fun i => by
    change ℓ ((f i).app q _ _ (X.map p q a x)) =
      ℓ (Y.map _ _ (shift_mono e a) ((f i).app p _ (shift_mono_time hde p) x))
    rw [(f i).pre,(f i).post])) (hg p x (ℓ.comp (Y.map _ _ (shift_mono e a)))).symm

/-- Take the two limits separately. The first calculation keeps a late reverse
index fixed, and the resulting constant tail is then evaluated in that index. -/
theorem Mixed.limit {hd : 0 ≤ d} {hde : d ≤ e}
    {f : Index ι → Move X Y d} {g : Index ι → Move Y X d}
    {F : Comparison X Y e} {G : Comparison Y X e}
    {L : (Index ι → k) →ₗ[k] k} (h : Mixed hd f g)
    (hl : Tail L) (hy : FiniteWindow Y hde) (hf : AtLimit L hde f F) (hg : AtLimit L hde g G) :
    Returns (hd.trans hde) F G := by
  intro p x
  let a := shift_mono_time hde p
  let b := shift_mono_time hde (shift e p)
  let c := shift_le (hd.trans hde) p
  let z := X.map _ _ (c.trans (shift_le (hd.trans hde) _)) x
  obtain ⟨u,hu⟩ := h _ _ _ _ (gap_self d p) a (show Gap d (shift e p) _ from b) (hy p)
  have h1 (i : Index ι) (hi : u ⊆ i) :
      (g i).app (shift e p) _ b (F.app p x) = z := by
    apply sep (k := k)
    intro ℓ
    refine (hf p x (ℓ.comp ((g i).app _ _ b))).trans (hl _ _ u ?_)
    intro j hj
    apply congrArg ℓ
    change (g i).app _ _ b ((f j).app _ _ a x) = z
    rw [← (f j).post _ _ _ (gap_self d p) a]
    exact hu _ hi _ hj x
  apply sep (k := k)
  intro ℓ
  refine (hg _ _ ℓ).trans (hl _ _ u ?_)
  intro i hi
  exact congrArg ℓ (h1 i hi)

theorem Approx.close (w : Approx X Y d) {hde : d ≤ e}
    (hx : FiniteWindow X hde) (hy : FiniteWindow Y hde) :
    Nonempty (Interleaving X Y e) := by
  obtain ⟨L,hl⟩ := tail_exists k ι
  obtain ⟨F,hF⟩ := limit_comparison L hy w.f
  obtain ⟨G,hG⟩ := limit_comparison L hx w.g
  exact ⟨⟨w.nonneg.trans hde,F,G,w.gf.limit hl hy hF hG,w.fg.limit hl hx hG hF⟩⟩

/-- Exact elimination of switches between pointwise finite-dimensional endpoints.
No restrictions are imposed on any intermediate object. -/
theorem Path.eliminate (h : Path K X Y d) (hx : Pfd X) (hy : Pfd Y) :
    Nonempty (Interleaving X Y d) := by
  obtain ⟨w⟩ := h.approx
  exact w.close (hx.window le_rfl) (hy.window le_rfl)

/-- A q-tame endpoint pair admits every strictly larger delay over the base field. -/
theorem Path.eliminate_qtame (h : Path K X Y d) (hx : QTame X) (hy : QTame Y) (hde : d < e) :
    Nonempty (Interleaving X Y e) := by
  obtain ⟨w⟩ := h.approx
  exact w.close (hx.window hde) (hy.window hde)

/-! ## Infima, including infinite distances and nonattainment -/

open scoped ENNReal

def distance (X Y : Object.{u,v,t} k ι) : ℝ≥0∞ :=
  ⨅ (d : ℝ) (_ : Interleaving X Y d), ENNReal.ofReal d

def feasibleCost (K : Type w) [Field K] [Algebra k K] (X Y : Object.{u,v,t} k ι) : ℝ≥0∞ :=
  ⨅ (d : ℝ) (_ : Path K X Y d), ENNReal.ofReal d

/-- The paid edges of a walk cost the actual infimum, which need not be feasible. -/
inductive Walk (K : Type w) [Field K] [Algebra k K] :
    Object.{u,v,t} k ι → Object.{u,v,t} k ι → ℝ≥0∞ → Prop
  | paid (X Y : Object.{u,v,t} k ι) : Walk K X Y (distance X Y)
  | free {X Y : Object.{u,v,t} k ι} (h : Switch K X Y) : Walk K X Y 0
  | join {X Y Z : Object.{u,v,t} k ι} {a b : ℝ≥0∞}
      (h : Walk K X Y a) (g : Walk K Y Z b) : Walk K X Z (a+b)

def quotientCost (K : Type w) [Field K] [Algebra k K] (X Y : Object.{u,v,t} k ι) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0∞) (_ : Walk K X Y c), c

theorem Interleaving.bound (i : Interleaving X Y d) : distance X Y ≤ ENNReal.ofReal d :=
  iInf₂_le d i

theorem Path.nonneg (h : Path K X Y d) : 0 ≤ d := h.approx.some.nonneg
theorem Path.bound (h : Path K X Y d) : feasibleCost K X Y ≤ ENNReal.ofReal d := iInf₂_le d h

theorem Walk.bound {a : ℝ≥0∞} (h : Walk K X Y a) : quotientCost K X Y ≤ a := iInf₂_le a h

theorem feasible_triangle (K : Type w) [Field K] [Algebra k K] (X Y Z : Object.{u,v,t} k ι) :
    feasibleCost K X Z ≤ feasibleCost K X Y + feasibleCost K Y Z := by
  apply ENNReal.le_iInf₂_add_iInf₂
  intro d h e g
  exact (h.join g).bound.trans ENNReal.ofReal_add_le

theorem quotient_triangle (K : Type w) [Field K] [Algebra k K] (X Y Z : Object.{u,v,t} k ι) :
    quotientCost K X Z ≤ quotientCost K X Y + quotientCost K Y Z := by
  apply ENNReal.le_iInf₂_add_iInf₂
  intro d h e g
  exact (h.join g).bound

theorem feasible_le (K : Type w) [Field K] [Algebra k K] (X Y : Object.{u,v,t} k ι) :
    feasibleCost K X Y ≤ distance X Y :=
  le_iInf₂ fun _ i => (Path.paid (K := K) i).bound

theorem quotient_le (K : Type w) [Field K] [Algebra k K] (X Y : Object.{u,v,t} k ι) :
    quotientCost K X Y ≤ distance X Y := (Walk.paid X Y).bound

theorem Switch.free (h : Switch K X Y) : quotientCost K X Y = 0 :=
  le_antisymm (Walk.free h).bound bot_le

theorem Walk.feasible {a : ℝ≥0∞} (h : Walk K X Y a) : feasibleCost K X Y ≤ a := by
  induction h with
  | paid X Y => exact feasible_le _ X Y
  | free h => simpa using (Path.free h).bound
  | join _ _ ih jh => exact (feasible_triangle _ _ _ _).trans (add_le_add ih jh)

theorem Path.cost (h : Path K X Y d) : quotientCost K X Y ≤ ENNReal.ofReal d := by
  induction h with
  | paid i => exact (quotient_le K _ _).trans i.bound
  | free h => simp [h.free]
  | join a b ih jh =>
    rw [ENNReal.ofReal_add a.nonneg b.nonneg]
    exact (quotient_triangle _ _ _ _).trans (add_le_add ih jh)

theorem quotient_eq_feasible (K : Type w) [Field K] [Algebra k K] (X Y : Object.{u,v,t} k ι) :
    quotientCost K X Y = feasibleCost K X Y :=
  le_antisymm (le_iInf₂ fun _ h => h.cost) (le_iInf₂ fun _ h => h.feasible)

/-- Exact equality on q-tame endpoints for the quotient by all switches, even when
the infima are infinite. The walk can run through arbitrary objects. -/
theorem qtame_quotient (K : Type w) [Field K] [Algebra k K] (hx : QTame X) (hy : QTame Y) :
    quotientCost K X Y = distance X Y := by
  refine le_antisymm (quotient_le K X Y) ?_
  rw [quotient_eq_feasible]
  apply le_iInf₂
  intro d h
  by_contra! hlt
  obtain ⟨a,ha,hb⟩ := exists_between hlt
  have hd := (ENNReal.ofReal_lt_iff_lt_toReal h.nonneg hb.ne_top).mp ha
  obtain ⟨i⟩ := h.eliminate_qtame hx hy hd
  exact hb.not_ge (i.bound.trans ENNReal.ofReal_toReal_le)

theorem Pfd.qtame (h : Pfd X) : QTame X := by
  intro p q a _
  letI := h p
  infer_instance

theorem pfd_quotient (K : Type w) [Field K] [Algebra k K] (hx : Pfd X) (hy : Pfd Y) :
    quotientCost K X Y = distance X Y := qtame_quotient K hx.qtame hy.qtame

/-! ## The quotient as an extremal stable pseudometric -/

def Isomorphic (X Y : Object.{u,v,t} k ι) : Prop :=
  ∃ F : ∀ p, X.V p ≃ₗ[k] Y.V p,
    ∀ p q (a : p ≤ q) x, F q (X.map p q a x) = Y.map p q a (F p x)

def isoSetoid (k : Type u) [Field k] (ι : Type t) : Setoid (Object.{u,v,t} k ι) where
  r := Isomorphic
  iseqv := by
    refine ⟨fun _ => ⟨fun _ => LinearEquiv.refl _ _,fun _ _ _ _ => rfl⟩,?_,?_⟩
    · rintro X Y ⟨F,h⟩
      refine ⟨fun p => (F p).symm,fun p q a x => ?_⟩
      apply (F q).injective
      rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]
    · rintro X Y Z ⟨F,h⟩ ⟨G,g⟩
      exact ⟨fun p => (F p).trans (G p),fun p q a x => by
        simp only [LinearEquiv.trans_apply,h,g]⟩

/-- Tensor extension, as an actual persistence module. -/
def extend (K : Type w) [Field K] [Algebra k K] (X : Object.{u,v,t} k ι) :
    Object.{w,max w v,t} K ι where
  V p := K ⊗[k] X.V p
  map p q h := (X.map p q h).baseChange K
  refl p x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a y => simp [X.refl]
    | add _ _ u v => simp only [map_add,u,v]
  comp p q r a b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c y => simp [X.comp]
    | add _ _ u v => simp only [map_add,u,v]

/-- The codomain includes every isomorphism class in the specified universe. -/
def label (K : Type w) [Field K] [Algebra k K] (X : Object.{u,v,t} k ι) :
    Quotient (isoSetoid.{w,max w v,t} K ι) := Quotient.mk _ (extend K X)

theorem label_eq_iff : label K X = label K Y ↔ Switch K X Y := Quotient.eq

theorem Switch.symm (h : Switch K X Y) : Switch K Y X :=
  label_eq_iff.mp (label_eq_iff.mpr h).symm

theorem Walk.symm {a : ℝ≥0∞} (h : Walk K X Y a) : Walk K Y X a := by
  have hs (X Y : Object.{u,v,t} k ι) : distance X Y ≤ distance Y X := by
    apply le_iInf₂
    intro d i
    exact Interleaving.bound ⟨i.nonneg,i.g,i.f,i.fg,i.gf⟩
  induction h with
  | paid X Y =>
    rw [le_antisymm (hs X Y) (hs Y X)]
    exact .paid _ _
  | free h => exact .free h.symm
  | join _ _ ih jh =>
    rw [add_comm]
    exact .join jh ih

theorem quotient_symm (K : Type w) [Field K] [Algebra k K] (X Y : Object.{u,v,t} k ι) :
    quotientCost K X Y = quotientCost K Y X :=
  le_antisymm (le_iInf₂ fun _ h => h.symm.bound) (le_iInf₂ fun _ h => h.symm.bound)

theorem quotient_self (K : Type w) [Field K] [Algebra k K] (X : Object.{u,v,t} k ι) :
    quotientCost K X X = 0 :=
  (label_eq_iff.mp (show label K X = label K X from rfl)).free

theorem change_left (h : Switch K X Y) (Z : Object.{u,v,t} k ι) :
    quotientCost K X Z = quotientCost K Y Z := by
  apply le_antisymm
  · simpa [h.free] using quotient_triangle K X Y Z
  · simpa [h.symm.free] using quotient_triangle K Y X Z

theorem change_forms {U V : Object.{u,v,t} k ι} (hx : Switch K X U) (hy : Switch K Y V) :
    quotientCost K X Y = quotientCost K U V := by
  rw [change_left hx,quotient_symm K U Y,change_left hy,quotient_symm K V U]

theorem qtame_forms {U V : Object.{u,v,t} k ι} (hx : Switch K X U) (hy : Switch K Y V)
    (hX : QTame X) (hY : QTame Y) (hU : QTame U) (hV : QTame V) :
    distance X Y = distance U V := by
  rw [← qtame_quotient K hX hY,← qtame_quotient K hU hV,change_forms hx hy]

section Envelope

variable {B : Type*}

/-- A test consists of two classes and an allowed upper bound for their distance.
One may take all sublevel-function tests in a single degree, or in all degrees. -/
abbrev Tests (B : Type*) := B → B → ℝ≥0∞ → Prop

structure Stable (T : Tests B) (D : B → B → ℝ≥0∞) : Prop where
  self : ∀ b, D b b = 0
  symm : ∀ a b, D a b = D b a
  triangle : ∀ a b c, D a c ≤ D a b + D b c
  bound : ∀ a b c, T a b c → D a b ≤ c

def envelope (T : Tests B) (a b : B) : ℝ≥0∞ :=
  ⨆ (D : B → B → ℝ≥0∞) (_ : Stable T D), D a b

/-- First external input in the geometric application. Every test is represented
by base-field forms within its cost. -/
def Represented (E : Object.{u,v,t} k ι → B) (T : Tests B) : Prop :=
  ∀ a b c, T a b c → ∃ U V, E U = a ∧ E V = b ∧ distance U V ≤ c

/-- Second external input in the geometric application. Each actual interleaving
lifts to a test between the two specified classes at no greater cost. -/
def Lifts (E : Object.{u,v,t} k ι → B) (T : Tests B) : Prop :=
  ∀ U V d, Interleaving U V d → ∃ c, T (E U) (E V) c ∧ c ≤ ENNReal.ofReal d

variable {E : Object.{u,v,t} k ι → B} {T : Tests B}

theorem Stable.upper {D : B → B → ℝ≥0∞} (hD : Stable T D)
    (classifies : ∀ U V, E U = E V ↔ Switch K U V) (lift : Lifts E T)
    (X Y : Object.{u,v,t} k ι) : D (E X) (E Y) ≤ quotientCost K X Y := by
  apply le_iInf₂
  intro c w
  induction w with
  | paid U V =>
    apply le_iInf₂
    intro d i
    obtain ⟨a,ha,hle⟩ := lift U V d i
    exact (hD.bound _ _ _ ha).trans hle
  | free h => simp [(classifies _ _).mpr h,hD.self]
  | join _ _ ih jh => exact (hD.triangle _ _ _).trans (add_le_add ih jh)

/-- A single pseudometric on the whole class space realizes the lower bound.
For points outside the image, any chosen default form suffices. -/
theorem represented_competitor (classifies : ∀ U V, E U = E V ↔ Switch K U V)
    (rep : Represented E T) (base : Object.{u,v,t} k ι) :
    ∃ D, Stable T D ∧ ∀ U V, D (E U) (E V) = quotientCost K U V := by
  classical
  letI : Nonempty (Object.{u,v,t} k ι) := ⟨base⟩
  let choose := Function.invFun E
  let D (a b : B) := quotientCost K (choose a) (choose b)
  have switchTo (U) : Switch K (choose (E U)) U :=
    (classifies _ _).mp (Function.invFun_eq ⟨U,rfl⟩)
  have eq (U V) : D (E U) (E V) = quotientCost K U V :=
    change_forms (switchTo U) (switchTo V)
  refine ⟨D,⟨fun _ => quotient_self K _,fun _ _ => quotient_symm K _ _,
    fun _ _ _ => quotient_triangle K _ _ _,?_⟩,eq⟩
  intro a b c h
  obtain ⟨U,V,rfl,rfl,hc⟩ := rep a b c h
  rw [eq]
  exact (quotient_le K _ _).trans hc

theorem envelope_eq_quotient (classifies : ∀ U V, E U = E V ↔ Switch K U V)
    (rep : Represented E T) (lift : Lifts E T) (X Y : Object.{u,v,t} k ι) :
    envelope T (E X) (E Y) = quotientCost K X Y := by
  refine le_antisymm (iSup₂_le fun _ h => h.upper classifies lift X Y) ?_
  obtain ⟨D,hD,eq⟩ := represented_competitor classifies rep X
  rw [← eq]
  exact le_iSup₂_of_le D hD le_rfl

/-- The comparison remains valid when competitors are required on all K-diagrams.
For a geometric instantiation the two test hypotheses must be supplied separately. -/
theorem qtame_envelope (K : Type w) [Field K] [Algebra k K]
    (T : Tests (Quotient (isoSetoid.{w,max w v,t} K ι)))
    (rep : Represented (label K : Object.{u,v,t} k ι → _) T)
    (lift : Lifts (label K : Object.{u,v,t} k ι → _) T)
    (hx : QTame X) (hy : QTame Y) :
    envelope T (label K X) (label K Y) = distance X Y :=
  (envelope_eq_quotient (K := K) (fun _ _ => label_eq_iff) rep lift X Y).trans
    (qtame_quotient K hx hy)

/-- The purely algebraic test relation, with no geometric assumptions. -/
def algebraicTests (E : Object.{u,v,t} k ι → B) : Tests B :=
  fun a b c => ∃ U V d, E U = a ∧ E V = b ∧ Nonempty (Interleaving U V d) ∧
    c = ENNReal.ofReal d

theorem algebraic_envelope (K : Type w) [Field K] [Algebra k K]
    (hx : QTame X) (hy : QTame Y) :
    envelope (algebraicTests (label K : Object.{u,v,t} k ι → _)) (label K X) (label K Y) =
      distance X Y := by
  refine qtame_envelope K _ ?_ ?_ hx hy
  · rintro _ _ _ ⟨U,V,d,rfl,rfl,⟨i⟩,rfl⟩
    exact ⟨U,V,rfl,rfl,i.bound⟩
  · intro U V d i
    exact ⟨_,⟨U,V,d,rfl,rfl,⟨i⟩,rfl⟩,le_rfl⟩

end Envelope

theorem Switch.pfd (h : Switch K X Y) (hx : Pfd X) : Pfd Y := by
  obtain ⟨F,_⟩ := h
  intro p
  letI := hx p
  exact reflect_finiteness (F p)

theorem Switch.reflect (h : Switch K X Y) (hx : Pfd X) : Isomorphic X Y := by
  letI : ∀ p, FiniteDimensional k (X.V p) := hx
  letI : ∀ p, FiniteDimensional k (Y.V p) := h.pfd hx
  obtain ⟨F,hF⟩ := h
  exact poset_reflection X.map Y.map F hF

theorem Switch.qtame (s : Switch K X Y) (hx : QTame X) : QTame Y := by
  obtain ⟨F,hF⟩ := s
  have h : Diagram.ExtendedIso (arrows X) (arrows Y) F := fun a => hF _ _ a.property
  intro p q a ha
  let t : Arrow ι := ⟨(p,q),a⟩
  letI : FiniteDimensional k (LinearMap.range (arrows X t)) := hx p q a ha
  exact reflect_finiteness (h.arrowIso t)

theorem Switch.qtame_zero (h : Switch K X Y) (hx : QTame X) : distance X Y = 0 :=
  (qtame_quotient K hx (h.qtame hx)).symm.trans h.free

theorem qtame_form_independence {U V : Object.{u,v,t} k ι}
    (hx : Switch K X U) (hy : Switch K Y V) (hX : QTame X) (hY : QTame Y) :
    distance X Y = distance U V :=
  qtame_forms hx hy hX hY (hx.qtame hX) (hy.qtame hY)

/-! ## Uniform sublevel tests

The data below allow arbitrary functions on a common space. Specializing the
inclusion functors to singular homology and supplying geometric lifts is external.
-/

universe s

structure InclusionFunctor (k : Type u) [Field k] (W : Type s) where
  V : Set W → Type v
  [group : ∀ S, AddCommGroup (V S)]
  [moduleV : ∀ S, Module k (V S)]
  map : ∀ S T, S ⊆ T → V S →ₗ[k] V T
  refl : ∀ S x, map S S (Set.Subset.refl _) x = x
  comp : ∀ S T U (a : S ⊆ T) (b : T ⊆ U) x, map T U b (map S T a x) = map S U (a.trans b) x

attribute [instance] InclusionFunctor.group InclusionFunctor.moduleV

variable {W : Type s} {a b : W → Grade ι}

def sublevel (a : W → Grade ι) (p : Grade ι) : Set W := {w | a w ≤ p}

theorem sublevel_mono (a : W → Grade ι) (h : p ≤ q) : sublevel a p ⊆ sublevel a q :=
  fun _ hw => le_trans hw h

def filtration (H : InclusionFunctor.{u,v,s} k W) (a : W → Grade ι) :
    Object.{u,v,t} k ι where
  V p := H.V (sublevel a p)
  map _ _ h := H.map _ _ (sublevel_mono a h)
  refl _ := H.refl _
  comp _ _ _ h g := H.comp _ _ _ (sublevel_mono a h) (sublevel_mono a g)

def uniformCost (a b : W → Grade ι) : ℝ≥0∞ :=
  ⨆ w, ⨆ i, ENNReal.ofReal |a w i - b w i|

theorem sublevel_subset (h : ∀ w i, b w i - a w i ≤ d) (p : Grade ι) :
    sublevel a p ⊆ sublevel b (shift d p) := by
  intro w hw i
  exact (sub_le_iff_le_add'.mp (h w i)).trans (add_le_add_left (hw i) d)

def fromSubset (H : InclusionFunctor.{u,v,s} k W) (h : ∀ w i, b w i - a w i ≤ d) :
    Comparison (filtration H a) (filtration H b) d where
  app p := H.map _ _ (sublevel_subset h p)
  natural p q h' x := by
    change H.map _ _ _ (H.map _ _ _ x) = H.map _ _ _ (H.map _ _ _ x)
    rw [H.comp,H.comp]

theorem sublevel_stability (H : InclusionFunctor.{u,v,s} k W) (a b : W → Grade ι) :
    distance (filtration H a) (filtration H b) ≤ uniformCost a b := by
  by_cases hinf : uniformCost a b = ∞
  · rw [hinf]; exact le_top
  let d := (uniformCost a b).toReal
  have h (w : W) (i : ι) : |a w i - b w i| ≤ d :=
    (ENNReal.ofReal_le_iff_le_toReal hinf).mp (le_iSup₂_of_le w i le_rfl)
  let f := fromSubset H (a := a) (b := b) (d := d) (fun w i => by
    rw [← neg_sub]; exact (neg_le_abs _).trans (h w i))
  let g := fromSubset H (a := b) (b := a) (d := d) (fun w i => (le_abs_self _).trans (h w i))
  have I : Interleaving (filtration H a) (filtration H b) d := by
    refine ⟨ENNReal.toReal_nonneg,f,g,?_,?_⟩
    · intro p x
      exact H.comp _ _ _ (sublevel_subset (a := a) (b := b) (d := d)
        (fun w i => by rw [← neg_sub]; exact (neg_le_abs _).trans (h w i)) p)
        (sublevel_subset (a := b) (b := a) (d := d)
          (fun w i => (le_abs_self _).trans (h w i)) (shift d p)) x
    · intro p x
      exact H.comp _ _ _ (sublevel_subset (a := b) (b := a) (d := d)
        (fun w i => (le_abs_self _).trans (h w i)) p)
        (sublevel_subset (a := a) (b := b) (d := d)
          (fun w i => by rw [← neg_sub]; exact (neg_le_abs _).trans (h w i)) (shift d p)) x
  exact I.bound.trans ENNReal.ofReal_toReal_le

/-- One pair of functions on a common space, with inclusion functors and the
natural base-change identification required in the geometric application. -/
structure Sample (k : Type u) [Field k] (K : Type w) [Field K] [Algebra k K] (ι : Type t) (W : Type s) where
  a : W → Grade ι
  b : W → Grade ι
  H : InclusionFunctor.{u,v,s} k W
  L : InclusionFunctor.{w,max w v,s} K W
  base : ∀ S, (K ⊗[k] H.V S) ≃ₗ[K] L.V S
  natural : ∀ S T (h : S ⊆ T) z,
    base T ((H.map S T h).baseChange K z) = L.map S T h (base S z)

variable {J : Type*} {space : J → Type s} (S : ∀ j, Sample.{u,v,w,t,s} k K ι (space j))

def classOfDiagram (X : Object.{u,v,t} k ι) : Quotient (isoSetoid.{u,v,t} k ι) :=
  Quotient.mk _ X

theorem Sample.natural_class (c : Sample.{u,v,w,t,s} k K ι W) (a : W → Grade ι) :
    label K (filtration c.H a) = classOfDiagram (filtration c.L a) :=
  Quotient.sound (show Isomorphic (extend K (filtration c.H a)) (filtration c.L a) from
    ⟨fun p => c.base (sublevel a p),fun _ _ h => c.natural _ _ (sublevel_mono a h)⟩)

def sublevelTests : Tests (Quotient (isoSetoid.{w,max w v,t} K ι)) :=
  fun x y t => ∃ j, classOfDiagram (filtration (S j).L (S j).a) = x ∧
    classOfDiagram (filtration (S j).L (S j).b) = y ∧ uniformCost (S j).a (S j).b = t

theorem sublevel_represented : Represented (label K : Object.{u,v,t} k ι → _) (sublevelTests S) := by
  rintro _ _ _ ⟨j,rfl,rfl,rfl⟩
  exact ⟨_,_,(S j).natural_class (S j).a,(S j).natural_class (S j).b,
    sublevel_stability (S j).H (S j).a (S j).b⟩

/-- Explicit geometric dependency. The realization only has to represent the
classes at the two endpoints, without recovering the given comparison maps. -/
def GeometricLift : Prop :=
  ∀ (U V : Object.{u,v,t} k ι) d, Interleaving U V d →
    ∃ j, Isomorphic (extend K U) (filtration (S j).L (S j).a) ∧
      Isomorphic (extend K V) (filtration (S j).L (S j).b) ∧
      uniformCost (S j).a (S j).b ≤ ENNReal.ofReal d

theorem sublevel_lifts (lift : GeometricLift S) :
    Lifts (label K : Object.{u,v,t} k ι → _) (sublevelTests S) := by
  intro U V d i
  obtain ⟨j,hu,hv,hle⟩ := lift U V d i
  exact ⟨_,⟨j,(Quotient.sound hu).symm,(Quotient.sound hv).symm,rfl⟩,hle⟩

/-- Conditional on the geometric lift for the supplied sample family. Competitors
are defined on all extension-field classes, including classes with no base form. -/
theorem sublevel_envelope (lift : GeometricLift S) (hx : QTame X) (hy : QTame Y) :
    envelope (sublevelTests S) (label K X) (label K Y) = distance X Y :=
  qtame_envelope K _ (sublevel_represented S) (sublevel_lifts S lift) hx hy

end TensorTDA.R3.FieldReflection.Paths
end

#print axioms TensorTDA.R3.FieldReflection.detect
#print axioms TensorTDA.R3.FieldReflection.move
#print axioms TensorTDA.R3.FieldReflection.improve
#print axioms TensorTDA.R3.FieldReflection.regularizer
#print axioms TensorTDA.R3.FieldReflection.System.partial_inverse
#print axioms TensorTDA.R3.FieldReflection.System.repair
#print axioms TensorTDA.R3.FieldReflection.select
#print axioms TensorTDA.R3.FieldReflection.Diagram.ExtendedIso.arrowIso
#print axioms TensorTDA.R3.FieldReflection.reflect_finiteness
#print axioms TensorTDA.R3.FieldReflection.Paths.Switch.approx
#print axioms TensorTDA.R3.FieldReflection.Paths.Mixed.thenAt
#print axioms TensorTDA.R3.FieldReflection.Paths.tail_exists
#print axioms TensorTDA.R3.FieldReflection.Paths.limit_comparison
#print axioms TensorTDA.R3.FieldReflection.Paths.change_forms
#print axioms TensorTDA.R3.FieldReflection.System.finite_descent
#print axioms TensorTDA.R3.FieldReflection.System.glue
#print axioms TensorTDA.R3.FieldReflection.Diagram.reflect
#print axioms TensorTDA.R3.FieldReflection.poset_reflection
#print axioms TensorTDA.R3.FieldReflection.Diagram.finite_rank_gluing
#print axioms TensorTDA.R3.FieldReflection.realize_bidual
#print axioms TensorTDA.R3.FieldReflection.Diagram.observed_switch
#print axioms TensorTDA.R3.FieldReflection.Persistence.coherent_switch
#print axioms TensorTDA.R3.FieldReflection.Paths.Path.approx
#print axioms TensorTDA.R3.FieldReflection.Paths.Mixed.limit
#print axioms TensorTDA.R3.FieldReflection.Paths.Approx.close
#print axioms TensorTDA.R3.FieldReflection.Paths.Path.eliminate
#print axioms TensorTDA.R3.FieldReflection.Paths.Path.eliminate_qtame
#print axioms TensorTDA.R3.FieldReflection.Paths.quotient_eq_feasible
#print axioms TensorTDA.R3.FieldReflection.Paths.qtame_quotient
#print axioms TensorTDA.R3.FieldReflection.Paths.pfd_quotient
#print axioms TensorTDA.R3.FieldReflection.Paths.label_eq_iff
#print axioms TensorTDA.R3.FieldReflection.Paths.qtame_forms
#print axioms TensorTDA.R3.FieldReflection.Paths.represented_competitor
#print axioms TensorTDA.R3.FieldReflection.Paths.envelope_eq_quotient
#print axioms TensorTDA.R3.FieldReflection.Paths.qtame_envelope
#print axioms TensorTDA.R3.FieldReflection.Paths.algebraic_envelope
#print axioms TensorTDA.R3.FieldReflection.Paths.Switch.reflect
#print axioms TensorTDA.R3.FieldReflection.Paths.Switch.qtame_zero
#print axioms TensorTDA.R3.FieldReflection.Paths.qtame_form_independence
#print axioms TensorTDA.R3.FieldReflection.Paths.sublevel_stability
#print axioms TensorTDA.R3.FieldReflection.Paths.Sample.natural_class
#print axioms TensorTDA.R3.FieldReflection.Paths.sublevel_represented
#print axioms TensorTDA.R3.FieldReflection.Paths.sublevel_lifts
#print axioms TensorTDA.R3.FieldReflection.Paths.sublevel_envelope
