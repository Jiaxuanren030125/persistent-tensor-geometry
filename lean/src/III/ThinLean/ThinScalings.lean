import ThinSeparation

/-!
# Diagonal changes of basis

The scaling relation is an equivalence. It preserves the integer rank
function of every probe. Later we use this to group repeated summands.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical

variable {R C E K : Type*} [Field K]

def diagonal (u : R → K) : (R → K) →ₗ[K] (R → K) :=
  LinearMap.pi fun i => u i • (LinearMap.proj i : (R → K) →ₗ[K] K)

theorem diagonal_apply (u y : R → K) (i : R) : diagonal u y i = u i * y i := rfl

theorem diagonal_injective (u : R → K) (hu : ∀ i, u i ≠ 0) :
    Function.Injective (diagonal u) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (hu i) (congrFun h i)

theorem diagonal_surjective (u : R → K) (hu : ∀ i, u i ≠ 0) :
    Function.Surjective (diagonal u) := by
  intro y
  refine ⟨fun i => y i / u i, ?_⟩
  funext i
  exact mul_div_cancel₀ _ (hu i)

namespace Pattern

variable (G : Pattern R C E) {a b d : E → K}

theorem scales_refl (a : E → K) : G.Scales a a := by
  exact ⟨fun _ => 1, fun _ => 1, fun _ => one_ne_zero, fun _ => one_ne_zero, by simp⟩

theorem scales_symm (hab : G.Scales a b) : G.Scales b a := by
  obtain ⟨u, x, hu, hx, he⟩ := hab
  refine ⟨fun i => (u i)⁻¹, fun j => (x j)⁻¹, fun i => inv_ne_zero (hu i),
    fun j => inv_ne_zero (hx j), ?_⟩
  intro e
  rw [he, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hu _), one_mul,
    mul_assoc, mul_inv_cancel₀ (hx _), mul_one]

theorem scales_trans (hab : G.Scales a b) (hbd : G.Scales b d) : G.Scales a d := by
  obtain ⟨u, x, hu, hx, he⟩ := hab
  obtain ⟨v, y, hv, hy, hf⟩ := hbd
  refine ⟨fun i => v i * u i, fun j => x j * y j, fun i => mul_ne_zero (hv i) (hu i),
    fun j => mul_ne_zero (hx j) (hy j), ?_⟩
  intro e
  rw [hf, he]
  simp only [mul_assoc]

variable [Fintype E]

theorem test_scaled (u : R → K) (x : C → K)
    (he : ∀ e, b e = u (G.row e) * a e * x (G.col e)) (Y : E → K) :
    G.test b Y = (diagonal u).comp ((G.test a Y).comp (diagonal x)) := by
  apply LinearMap.ext
  intro z
  funext i
  rw [G.test_apply, LinearMap.comp_apply, diagonal_apply, LinearMap.comp_apply,
    G.test_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hi : G.row e = i
  · rw [if_pos hi, if_pos hi, he, hi, diagonal_apply]
    ac_rfl
  · rw [if_neg hi, if_neg hi, mul_zero]

theorem rank_congr (hab : G.Scales a b) (Y : E → K) : G.rank a Y = G.rank b Y := by
  obtain ⟨u, x, hu, hx, he⟩ := hab
  rw [rank, rank, G.test_scaled u x he, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (diagonal_surjective x hx)),
    ← (Submodule.equivMapOfInjective _ (diagonal_injective u hu) _).finrank_eq]

end Pattern

end

#print axioms diagonal_apply
#print axioms diagonal_injective
#print axioms diagonal_surjective
#print axioms Pattern.scales_refl
#print axioms Pattern.scales_symm
#print axioms Pattern.scales_trans
#print axioms Pattern.test_scaled
#print axioms Pattern.rank_congr

end TensorTDA.Thin

