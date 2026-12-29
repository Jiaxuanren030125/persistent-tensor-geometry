import ThinPattern
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Evaluation and its dual fibres

The tested map has entry a(e) Y(e) at the endpoints of each edge.
Parallel edges contribute additively. Holding x fixed instead gives an
edge-to-row map with disjoint row supports.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical
open Module

variable {R C E K V : Type*} [Field K]

/-- Pair coordinates without conjugation. -/
def pairing [Fintype E] (h : E → K) : (E → K) →ₗ[K] K where
  toFun Y := ∑ e, h e * Y e
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' k y := by simp [Finset.mul_sum, mul_left_comm]

theorem pairing_single [Fintype E] (h : E → K) (e : E) (t : K) :
    pairing h (Pi.single e t) = h e * t := by
  simp [pairing, Pi.single_apply]

theorem factor_through_rows [Fintype R] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] (R → K)) (H : V →ₗ[K] K) :
    LinearMap.ker B ≤ LinearMap.ker H ↔ ∃ u : R → K, H = (pairing u).comp B := by
  constructor
  · intro h
    let L : R → V →ₗ[K] K := fun i => (LinearMap.proj i).comp B
    have hl : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker H := by
      rw [← LinearMap.ker_pi]
      exact h
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (mem_span_of_iInf_ker_le_ker hl)
    refine ⟨u, ?_⟩
    rw [← hu]
    ext y
    simp [LinearMap.sum_apply, L, pairing]
  · rintro ⟨u, rfl⟩
    exact B.ker_le_ker_comp (pairing u)

namespace Pattern

variable (G : Pattern R C E) [Fintype E]

/-- The linear test with Y held fixed. -/
def test (a Y : E → K) : (C → K) →ₗ[K] (R → K) :=
  LinearMap.pi fun i =>
    ∑ e, (if G.row e = i then a e * Y e else 0) •
      (LinearMap.proj (G.col e) : (C → K) →ₗ[K] K)

theorem test_apply (a Y : E → K) (x : C → K) (i : R) :
    G.test a Y x i = ∑ e, if G.row e = i then a e * Y e * x (G.col e) else 0 := by
  simp only [test, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, ite_mul, zero_mul]

/-- The same evaluation with x held fixed. -/
def fibre (a : E → K) (x : C → K) : (E → K) →ₗ[K] (R → K) :=
  LinearMap.pi fun i =>
    pairing (fun e => if G.row e = i then a e * x (G.col e) else 0)

theorem test_fibre (a Y : E → K) (x : C → K) : G.test a Y x = G.fibre a x Y := by
  funext i
  rw [G.test_apply]
  simp only [fibre, LinearMap.pi_apply, pairing, LinearMap.coe_mk,
    AddHom.coe_mk, ite_mul, zero_mul]
  exact Finset.sum_congr rfl fun e _ => by rw [mul_right_comm (a e)]

theorem fibre_single (a : E → K) (x : C → K) (e : E) (t : K) :
    G.fibre a x (Pi.single e t) = Pi.single (G.row e) (a e * x (G.col e) * t) := by
  funext i
  rw [fibre, LinearMap.pi_apply, pairing_single, Pi.single_apply, ite_mul, zero_mul]
  simp only [eq_comm]

variable [Fintype R]

theorem kernel_iff_fits (a h : E → K) (x : C → K) :
    LinearMap.ker (G.fibre a x) ≤ LinearMap.ker (pairing h) ↔ G.Fits a h x := by
  rw [factor_through_rows]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    intro e
    have he := LinearMap.congr_fun hu (Pi.single e 1)
    simpa only [LinearMap.comp_apply, G.fibre_single, pairing_single, mul_one, mul_assoc] using he
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply LinearMap.ext
    intro Y
    have hd : ∑ e, Pi.single e (Y e) = Y := by ext; simp
    rw [← hd, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [LinearMap.comp_apply, G.fibre_single, pairing_single, pairing_single, hu e]
    simp only [mul_assoc]

/-- Nonzero edge weights on one edge incident to each row suffice for
surjectivity. A fitting vector supplies them on every edge. -/
theorem fibre_surjective {a h : E → K} {x : C → K} (hc : G.Connected)
    (hh : ∀ e, h e ≠ 0) (hx : G.Fits a h x) :
    Function.Surjective (G.fibre a x) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨_, ha, hxn⟩ := G.nonzero_factors hc hh u hu
  intro y
  have hs (i : R) : Pi.single i (y i) ∈ LinearMap.range (G.fibre a x) := by
    obtain ⟨e, rfl⟩ := G.row_onto hc i
    refine ⟨Pi.single e (y (G.row e) / (a e * x (G.col e))), ?_⟩
    rw [G.fibre_single, mul_div_cancel₀ _ (mul_ne_zero (ha _) (hxn _))]
  have hd : ∑ i, Pi.single i (y i) = y := by ext; simp
  change y ∈ LinearMap.range (G.fibre a x)
  rw [← hd]
  exact Submodule.sum_mem _ (fun i _ => hs i)

theorem fibre_nullity {a h : E → K} {x : C → K} (hc : G.Connected)
    (hh : ∀ e, h e ≠ 0) (hx : G.Fits a h x) :
    finrank K (LinearMap.ker (G.fibre a x)) = Fintype.card E - Fintype.card R := by
  have hn := (G.fibre a x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (G.fibre_surjective hc hh hx),
    finrank_top, finrank_pi, finrank_pi] at hn
  omega

end Pattern

end

#print axioms pairing_single
#print axioms factor_through_rows
#print axioms Pattern.test_apply
#print axioms Pattern.test_fibre
#print axioms Pattern.fibre_single
#print axioms Pattern.kernel_iff_fits
#print axioms Pattern.fibre_surjective
#print axioms Pattern.fibre_nullity

end TensorTDA.Thin

