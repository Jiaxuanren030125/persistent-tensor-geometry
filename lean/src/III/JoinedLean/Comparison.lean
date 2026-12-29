import RankSystem

/-!
# Two ranks and the weighted copy discrepancy

Both systems have the same source and target. Their only difference is
the assignment of the four corners. The common auxiliary ranks cancel.
-/

set_option autoImplicit false
noncomputable section
open Module PTG08 PTG.Cyclic
open LinearMap (ker range)

namespace PTG.Joined

variable {K A R U Z M : Type*} [Field K] [Ring A] [Algebra K A] [Ring R] [Algebra K R]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z] [AddCommGroup M] [Module K M]

/-- Assign p and q to the D systems and interchange them for the L systems. -/
def side (L : R →ₗ[K] U) (D : R × Z →ₗ[K] M) (e f p q : R) :
    ((R × Z) × (R × Z)) × R × R →ₗ[K] (M × M) × U × U :=
  ((cutD D e p).prodMap (cutD D f q)).prodMap ((cutL L e q).prodMap (cutL L f p))

/-- The assembly is linear in its two input maps. -/
def sideCoeffs (e f p q : R) :
    ((R →ₗ[K] U) × (R × Z →ₗ[K] M)) →ₗ[K]
      ((R × Z) × (R × Z)) × R × R →ₗ[K] (M × M) × U × U where
  toFun w := side w.1 w.2 e f p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def score (L : R →ₗ[K] U) (D : R × Z →ₗ[K] M) (e f : R) : ℤ :=
  (rk (side L D e f e f) : ℤ) - rk (side L D e f f e)

theorem side_rank [FiniteDimensional K R] [FiniteDimensional K Z]
    (L : R →ₗ[K] U) (D : R × Z →ₗ[K] M) (e f p q : R) :
    rk (side L D e f p q) =
      rk (cutD D e p) + rk (cutD D f q) + (rk (cutL L e q) + rk (cutL L f p)) := by
  rw [side, rk_prodMap, rk_prodMap, rk_prodMap]

/-- Symmetry after reduction holds even for unrelated idempotents. -/
theorem measured_symm [Fintype K] [FiniteDimensional K A]
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    measured K e f = measured K f e := by
  obtain ⟨n,D,d,hfield,halg,hfin,hd,⟨φ⟩⟩ := exists_blocks K A
  let g := PTG08.factors φ
  rw [measured_eq, measured_eq, corner_dim_equiv φ, corner_dim_equiv φ]
  change (finrank K (corner K (g e) (g f)) : ℤ) = finrank K (corner K (g f) (g e))
  rw [corner_dim_blocks K (D := D) (d := d) (he.map g) (hf.map g),
    corner_dim_blocks K (D := D) (d := d) (hf.map g) (he.map g)]
  simp only [mul_comm]

section General
variable [Fintype K] [FiniteDimensional K A] [FiniteDimensional K R] [FiniteDimensional K Z]
  (L : R →ₗ[K] U) (D : R × Z →ₗ[K] M)
  (j : A →ₐ[K] R) (hj : Function.Injective j)
  (hL : range j.toLinearMap = ker L) (hD : projected D = (rad K A).map j.toLinearMap)

include hj hL hD

/-- Both off-diagonal terms enter, so only ranks of the same two systems
are needed after taking direct sums. -/
theorem score_eq {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    score L D (j e) (j f) =
      measured K e e + measured K f f - 2 * measured K e f := by
  have h₁ := corner_rank L D j hj hL hD he he
  have h₂ := corner_rank L D j hj hL hD hf hf
  have h₃ := corner_rank L D j hj hL hD he hf
  have h₄ := corner_rank L D j hj hL hD hf he
  rw [measured_symm (K := K) hf he] at h₄
  rw [score, side_rank, side_rank]
  omega

theorem rank_iff_matched {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    rk (side L D (j e) (j f) (j e) (j f)) =
      rk (side L D (j e) (j f) (j f) (j e)) ↔ Matched e f := by
  rw [← comparison K he hf, ← score_eq L D j hj hL hD he hf, score, sub_eq_zero,
    Nat.cast_inj]

/-- The exact integer comparison in arbitrary Wedderburn coordinates. -/
theorem score_blocks {I : Type*} [Fintype I] {F : I → Type*} {d : I → ℕ}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, FiniteDimensional K (F i)]
    (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks F d)
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    score L D (j e) (j f) =
      ∑ i, (finrank K (F i) : ℤ) *
        (((PTG08.factors φ e i).rank : ℤ) - (PTG08.factors φ f i).rank)^2 := by
  rw [score_eq L D j hj hL hD he hf, measured_eq, measured_eq, measured_eq]
  change delta K (red K A e) (red K A f) = _
  rw [delta_equiv φ]
  exact delta_blocks K (D := F) (d := d) (he.map (PTG08.factors φ))
    (hf.map (PTG08.factors φ))

/-- Primitive summands can be counted in either input in any splitting. -/
theorem score_copies {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    {F : I → Type*} {d : I → ℕ}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, FiniteDimensional K (F i)]
    (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks F d)
    {u : J → A} {v : N → A}
    (hu : OrthogonalIdempotents u) (pu : ∀ i, Primitive (u i))
    (hv : OrthogonalIdempotents v) (pv : ∀ i, Primitive (v i)) :
    score L D (j (∑ i, u i)) (j (∑ i, v i)) =
      ∑ i, (finrank K (F i) : ℤ) *
        ((copies (PTG08.factors φ) u i : ℤ) - copies (PTG08.factors φ) v i)^2 := by
  rw [score_blocks L D j hj hL hD φ hu.isIdempotentElem_sum hv.isIdempotentElem_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rank_counts _ (factors_onto φ) (factors_nil φ) hu pu,
    rank_counts _ (factors_onto φ) (factors_nil φ) hv pv]

end General

section Concrete

set_option maxHeartbeats 1200000

variable [Fintype K] {ι : Type*}

abbrev HRows (K R U : Type*) [Field K] [Fintype K] [Ring R] [Algebra K R]
    [AddCommGroup U] [Module K U] :=
  U × (Fin (Fintype.card K) → TensorPower K (Fintype.card K) (R × U)) ×
    TensorPower K (Fintype.card K) R × R

abbrev Aux (K R U : Type*) [Field K] [Fintype K] [Ring R] [Algebra K R]
    [AddCommGroup U] [Module K U] :=
  (R →ₗ[K] R × TensorPower K (Fintype.card K) R × TensorPower K (Fintype.card K) R) ×
    (U →ₗ[K] HRows K R U)

abbrev Rows (K R U : Type*) [Field K] [Fintype K] [Ring R] [Algebra K R]
    [AddCommGroup U] [Module K U] :=
  U × (R →ₗ[K] HRows K R U)

/-- The entire operator for one rank. The ambient basis b, four markings
and the arrow operator L are all its inputs. -/
def test (b : Basis ι K R) (L : R →ₗ[K] U) (e f p q : R) :
    ((R × Aux K R U) × (R × Aux K R U)) × R × R →ₗ[K]
      (Rows K R U × Rows K R U) × U × U :=
  side L (multiplierMap L (hMap b L)) e f p q

/-- With the four markings fixed, every coefficient is affine in L. -/
theorem test_affine (b : Basis ι K R) (e f p q : R) :
    ∃ C : (R →ₗ[K] U) →ₗ[K]
      ((R × Aux K R U) × (R × Aux K R U)) × R × R →ₗ[K]
        (Rows K R U × Rows K R U) × U × U,
      ∀ L, test b L e f p q = test b (0 : R →ₗ[K] U) e f p q + C L := by
  obtain ⟨C,hC⟩ := multiplier_H_affine (U := U) b
  let P := sideCoeffs (K := K) (U := U) (Z := Aux K R U) (M := Rows K R U) e f p q
  refine ⟨P.comp (LinearMap.id.prod C), fun L ↦ ?_⟩
  have h : (L, multiplierMap L (hMap b L)) =
      ((0 : R →ₗ[K] U), multiplierMap (0 : R →ₗ[K] U) (hMap b 0)) + (L,C L) := by
    rw [Prod.mk_add_mk, zero_add, hC L]
  exact (congrArg P h).trans (map_add P _ _)

variable [FiniteDimensional K A] (b : Basis ι K R) (L : R →ₗ[K] U)
  (j : A →ₐ[K] R) (hj : Function.Injective j) (hL : range j.toLinearMap = ker L)

include hj hL

theorem projected_system :
    projected (multiplierMap L (hMap b L)) = (rad K A).map j.toLinearMap := by
  ext x
  rw [mem_projected, multiplier_radical b L j hj hL, Submodule.mem_map]
  simp only [mem_rad, AlgHom.toLinearMap_apply, and_comm]

variable [FiniteDimensional K R] [FiniteDimensional K U]

theorem test_corner {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    let D : R × Aux K R U →ₗ[K] Rows K R U := multiplierMap L (hMap b L)
    (finrank K (corner K (red K A e) (red K A f)) : ℤ) =
      (rk (cutD (K := K) (Z := Aux K R U) (M := Rows K R U) D (j e) (j f)) : ℤ) -
        rk (D.comp (LinearMap.inr K R (Aux K R U))) -
        rk (cutL L (j e) (j f)) := by
  dsimp only
  rw [← measured_eq]
  exact corner_rank L _ j hj hL (projected_system b L j hj hL) he hf

theorem test_iff_matched {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    rk (test b L (j e) (j f) (j e) (j f)) =
      rk (test b L (j e) (j f) (j f) (j e)) ↔ Matched e f :=
  rank_iff_matched L _ j hj hL (projected_system b L j hj hL) he hf

theorem test_copies {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    {F : I → Type*} {d : I → ℕ}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, FiniteDimensional K (F i)]
    (φ : (A ⧸ Ring.jacobson A) ≃ₐ[K] Blocks F d)
    {u : J → A} {v : N → A}
    (hu : OrthogonalIdempotents u) (pu : ∀ i, Primitive (u i))
    (hv : OrthogonalIdempotents v) (pv : ∀ i, Primitive (v i)) :
    let e := j (∑ i, u i)
    let f := j (∑ i, v i)
    (rk (test b L e f e f) : ℤ) - rk (test b L e f f e) =
      ∑ i, (finrank K (F i) : ℤ) *
        ((copies (PTG08.factors φ) u i : ℤ) - copies (PTG08.factors φ) v i)^2 :=
  score_copies L _ j hj hL (projected_system b L j hj hL) φ hu pu hv pv

end Concrete

#print axioms measured_symm
#print axioms score_eq
#print axioms rank_iff_matched
#print axioms score_copies
#print axioms test_affine
#print axioms test_corner
#print axioms test_iff_matched
#print axioms test_copies

end PTG.Joined
