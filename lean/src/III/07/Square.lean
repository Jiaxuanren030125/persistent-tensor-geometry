import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
The binary construction in ordinary tensor products. The tensor square is
linear after passing to swap coinvariants over F₂. The splitting of the
inclusion is used only in a proof, never in the linear system.
-/

noncomputable section

open scoped TensorProduct

namespace PTG.Square

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The operator whose image imposes swaps. -/
def diff (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    V ⊗[K] V →ₗ[K] V ⊗[K] V :=
  LinearMap.id - (TensorProduct.comm K V V).toLinearMap

theorem diff_tmul (x y : V) :
    diff K V (x ⊗ₜ[K] y) = x ⊗ₜ[K] y - y ⊗ₜ[K] x := rfl

theorem range_diff :
    LinearMap.range (diff K V) = Submodule.span K
      (Set.range fun p : V × V => p.1 ⊗ₜ[K] p.2 - p.2 ⊗ₜ[K] p.1) := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact Submodule.subset_span ⟨(x,y), rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩, rfl⟩
    exact ⟨x ⊗ₜ[K] y, rfl⟩

theorem map_diff (j : V →ₗ[K] W) (z : V ⊗[K] V) :
    TensorProduct.map j j (diff K V z) = diff K W (TensorProduct.map j j z) := by
  simp only [diff, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    map_sub, TensorProduct.map_comm]

/-- Reflection of the swap relation, including in characteristic two. -/
theorem reflect (j : V →ₗ[K] W) (hj : Function.Injective j) (z : V ⊗[K] V) :
    TensorProduct.map j j z ∈ LinearMap.range (diff K W) ↔
    z ∈ LinearMap.range (diff K V) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
    refine ⟨TensorProduct.map r r u, ?_⟩
    rw [← map_diff, hu, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hr,
      TensorProduct.map_id, LinearMap.id_apply]
  · rintro ⟨u, rfl⟩
    exact ⟨TensorProduct.map j j u, (map_diff j u).symm⟩

/-- A basis-coordinate lift. Only a basis of the ambient space is used. -/
def diagonal {ι : Type*} (b : Module.Basis ι K W) : W →ₗ[K] W ⊗[K] W :=
  b.constr K (fun i => b i ⊗ₜ[K] b i)

theorem diagonal_apply {ι : Type*} (b : Module.Basis ι K W) (x : W) :
    diagonal b x = (b.repr x).sum fun i a => a • (b i ⊗ₜ[K] b i) :=
  b.constr_apply K _ x

section Binary

local notation "𝔽" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module 𝔽 U]

/-- The square in the quotient, defined independently of any basis. -/
def square (U : Type*) [AddCommGroup U] [Module 𝔽 U] :
    U →ₗ[𝔽] (U ⊗[𝔽] U) ⧸ LinearMap.range (diff 𝔽 U) where
  toFun x := (LinearMap.range (diff 𝔽 U)).mkQ (x ⊗ₜ[𝔽] x)
  map_add' x y := by
    rw [← map_add]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨x ⊗ₜ[𝔽] y, ?_⟩
    have hn : -(y ⊗ₜ[𝔽] x) = y ⊗ₜ[𝔽] x := by
      rw [← neg_one_smul 𝔽, CharTwo.neg_eq, one_smul]
    rw [diff_tmul, sub_eq_add_neg, hn, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  map_smul' a x := by
    have ha : a * a = a := by simpa only [pow_two] using ZMod.pow_card a
    rw [TensorProduct.smul_tmul_smul, ha, map_smul]
    rfl

/-- The coordinate lift agrees pointwise with the pure square modulo swaps. -/
theorem diagonal_eq_square {ι : Type*} (b : Module.Basis ι 𝔽 U) (x : U) :
    (LinearMap.range (diff 𝔽 U)).mkQ (diagonal b x) =
    (LinearMap.range (diff 𝔽 U)).mkQ (x ⊗ₜ[𝔽] x) := by
  have h : (LinearMap.range (diff 𝔽 U)).mkQ.comp (diagonal b) = square U := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, diagonal, Module.Basis.constr_basis]
    rfl
  exact LinearMap.congr_fun h x

variable {ι E : Type*} [AddCommGroup E] [Module 𝔽 E]

/-- The ambient linear constraint on a tensor over the smaller space. -/
def IsLift (b : Module.Basis ι 𝔽 U) (j : E →ₗ[𝔽] U) (x : E) (t : E ⊗[𝔽] E) : Prop :=
  TensorProduct.map j j t - diagonal b (j x) ∈ LinearMap.range (diff 𝔽 U)

theorem isLift_iff (b : Module.Basis ι 𝔽 U) (j : E →ₗ[𝔽] U)
    (hj : Function.Injective j) (x : E) (t : E ⊗[𝔽] E) :
    IsLift b j x t ↔ t - x ⊗ₜ[𝔽] x ∈ LinearMap.range (diff 𝔽 E) := by
  change _ - _ ∈ LinearMap.range (diff 𝔽 U) ↔ _
  rw [← reflect j hj, map_sub, TensorProduct.map_tmul, ← Submodule.Quotient.eq,
    ← Submodule.Quotient.eq]
  simpa only [Submodule.mkQ_apply] using
    congrArg (fun v => (LinearMap.range (diff 𝔽 U)).mkQ (TensorProduct.map j j t) = v)
      (diagonal_eq_square b (j x)) |>.to_iff

/-- In particular this holds for every subspace, with no algebra structure. -/
theorem subspace_lifts (b : Module.Basis ι 𝔽 U) (P : Submodule 𝔽 U) (x : P) :
    IsLift b P.subtype x (x ⊗ₜ[𝔽] x) ∧
      ∀ t u, IsLift b P.subtype x t → IsLift b P.subtype x u →
        t - u ∈ LinearMap.range (diff 𝔽 P) := by
  simp only [isLift_iff b P.subtype P.subtype_injective]
  refine ⟨by rw [sub_self]; exact Submodule.zero_mem _, ?_⟩
  intro t u ht hu
  simpa only [sub_sub_sub_cancel_right] using (LinearMap.range (diff 𝔽 P)).sub_mem ht hu

end Binary

section Products

variable {A : Type*} [NonUnitalNonAssocRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A]

/-- Multiplication carries all possible differences onto the full commutator span. -/
theorem image_diff :
    (LinearMap.range (diff K A)).map (LinearMap.mul' K A) =
    Submodule.span K (Set.range fun p : A × A => p.1 * p.2 - p.2 * p.1) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [diff_tmul, map_sub, LinearMap.mul'_apply, LinearMap.mul'_apply]
      exact Submodule.subset_span ⟨(a,b), rfl⟩
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩, rfl⟩
    refine ⟨_, ⟨a ⊗ₜ[K] b, rfl⟩, ?_⟩
    rw [diff_tmul, map_sub, LinearMap.mul'_apply, LinearMap.mul'_apply]

end Products

local notation "𝔽" => ZMod 2
variable {ι U A : Type*} [AddCommGroup U] [Module 𝔽 U]
  [NonUnitalNonAssocRing A] [Module 𝔽 A] [SMulCommClass 𝔽 A A] [IsScalarTower 𝔽 A A]

/-- Exact projection of the linear system onto its input and output. -/
theorem product_iff (b : Module.Basis ι 𝔽 U) (j : A →ₗ[𝔽] U)
    (hj : Function.Injective j) (x y : A) :
    (∃ t, IsLift b j x t ∧ LinearMap.mul' 𝔽 A t = y) ↔
      y - x * x ∈ Submodule.span 𝔽 (Set.range fun p : A × A => p.1 * p.2 - p.2 * p.1) := by
  simp only [isLift_iff b j hj, ← image_diff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht, by rw [map_sub, LinearMap.mul'_apply]⟩
  · rintro ⟨u, hu, he⟩
    refine ⟨u + x ⊗ₜ[𝔽] x, by simpa only [add_sub_cancel_right], ?_⟩
    rw [map_add, LinearMap.mul'_apply, he, sub_add_cancel]

theorem product_ambiguity (b : Module.Basis ι 𝔽 U) (j : A →ₗ[𝔽] U)
    (hj : Function.Injective j) {x : A} {s t : A ⊗[𝔽] A}
    (hs : IsLift b j x s) (ht : IsLift b j x t) :
    LinearMap.mul' 𝔽 A s - LinearMap.mul' 𝔽 A t ∈
      Submodule.span 𝔽 (Set.range fun p : A × A => p.1 * p.2 - p.2 * p.1) := by
  rw [← image_diff]
  rw [isLift_iff b j hj] at hs ht
  refine ⟨s-t, ?_, map_sub _ _ _⟩
  change s - t ∈ LinearMap.range (diff 𝔽 A)
  simpa only [sub_sub_sub_cancel_right] using (LinearMap.range (diff 𝔽 A)).sub_mem hs ht

#print axioms range_diff
#print axioms diagonal_eq_square
#print axioms reflect
#print axioms subspace_lifts
#print axioms product_iff
#print axioms product_ambiguity

end PTG.Square
