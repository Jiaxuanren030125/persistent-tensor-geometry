import SelectorIterate
import ThinSupport

/-!
# Incidence test matrices as variable equations

Use the kernel of the matrix itself, so each row contributes one
variable equation. This is the transpose convention to that of Trees §5.
Each row has its own linear form on the entire edge space. Coordinates
outside that row always vanish and the induced probe is a single edge array.
-/

namespace TensorTDA.Thin.Pattern

noncomputable section

open Module TensorTDA.Selector
open scoped Classical

variable {K E R C : Type*} [Field K] (G : Pattern R C E)

/-- The target restricted to a row and padded by zero. -/
def rowDatum (h : E → K) (i : R) (e : E) : K := if G.row e = i then h e else 0

/-- The coordinate projection times the given array on the chosen row. -/
def rowImage (a : E → K) (i : R) : (C → K) →ₗ[K] (E → K) :=
  LinearMap.pi fun e => G.rowDatum a i e • (LinearMap.proj (G.col e) : (C → K) →ₗ[K] K)

theorem rowImage_apply (a : E → K) (i : R) (x : C → K) (e : E) :
    G.rowImage a i x e = (if G.row e = i then a e else 0) * x (G.col e) := rfl

theorem rowDatum_nonzero (hc : G.Connected) {h : E → K} (hh : ∀ e, h e ≠ 0) (i : R) :
    G.rowDatum h i ≠ 0 := by
  obtain ⟨e, rfl⟩ := G.row_onto hc i
  intro he
  exact hh e (by simpa [rowDatum] using congrFun he e)

theorem missing_row {a h : E → K} {e : E} (ha : a e = 0) (hh : h e ≠ 0) :
    G.rowDatum h (G.row e) ∉ LinearMap.range (G.rowImage a (G.row e)) := by
  rintro ⟨x, he⟩
  exact hh (by simpa [rowDatum, rowImage_apply, ha] using (congrFun he e).symm)

/-- A family of dual variables supplies one coefficient per edge. -/
def coefficients (y : R → Dual K (E → K)) (e : E) : K :=
  y (G.row e) (Pi.single e 1)

section Tests

variable [Fintype E]

theorem row_evaluation (a : E → K) (y : R → Dual K (E → K)) (x : C → K) (i : R) :
    y i (G.rowImage a i x) = G.test a (G.coefficients y) x i := by
  have he (z : E → K) : y i z = ∑ e, z e * y i (Pi.single e 1) := by
    have hd : ∑ e, z e • Pi.single e (1 : K) = z := by
      funext e
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = y i (∑ e, z e • Pi.single e (1 : K)) := congrArg (y i) hd.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [he, G.test_apply]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases hi : G.row e = i
  · rw [rowImage_apply, if_pos hi, if_pos hi, coefficients, hi, mul_right_comm]
  · simp [rowImage_apply, hi]

theorem equations_kernel (a : E → K) (y : R → Dual K (E → K)) {s : List R}
    (hs : ∀ i, i ∈ s) :
    equations (G.rowImage a) s y = LinearMap.ker (G.test a (G.coefficients y)) := by
  ext x
  rw [mem_equations, LinearMap.mem_ker, funext_iff]
  simp only [hs, forall_const, G.row_evaluation, Pi.zero_apply]

end Tests

section Solutions

variable {a h : E → K} {s : List R} {x : C → K}

/-- Membership in the intersection of the line preimages is a system
of homogeneous edge equations, with an auxiliary scalar for each row. -/
theorem row_solution (hs : ∀ i, i ∈ s) :
    x ∈ lines (G.rowImage a) (G.rowDatum h) s ↔
    ∃ u : R → K, ∀ e, u (G.row e) * h e = a e * x (G.col e) := by
  rw [mem_lines]
  constructor
  · intro hx
    have hu (i : R) := Submodule.mem_span_singleton.mp (hx i (hs i))
    choose u hu using hu
    refine ⟨u, fun e => ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, rowDatum, rowImage_apply, if_true] using
      congrFun (hu (G.row e)) e
  · rintro ⟨u, hu⟩ i _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨u i, ?_⟩
    funext e
    by_cases hi : G.row e = i
    · rw [← hi]
      simpa [rowDatum, rowImage_apply] using hu e
    · simp [rowDatum, rowImage_apply, hi]

/-- A single zero row scalar forces every coordinate of the solution
to vanish whenever all edge coefficients are nonzero. -/
theorem row_zero_propagates (hc : G.Connected) (ha : ∀ e, a e ≠ 0) (hh : ∀ e, h e ≠ 0)
    {u : R → K} (hu : ∀ e, u (G.row e) * h e = a e * x (G.col e))
    (i : R) (hi : u i = 0) : x = 0 := by
  let f : R ⊕ C → Prop := Sum.elim (fun r => u r = 0) (fun j => x j = 0)
  have hf (e : E) : f (.inl (G.row e)) = f (.inr (G.col e)) := by
    change (u (G.row e) = 0) = (x (G.col e) = 0)
    apply propext
    simpa [mul_eq_zero, ha e, hh e] using
      (show u (G.row e) * h e = 0 ↔ a e * x (G.col e) = 0 by rw [hu e])
  funext j
  exact Eq.mp (G.propagate hc f hf (.inl i) (.inr j)) hi

theorem zero_image (hc : G.Connected) (ha : ∀ e, a e ≠ 0) (hh : ∀ e, h e ≠ 0)
    (hs : ∀ i, i ∈ s) (hx : x ∈ lines (G.rowImage a) (G.rowDatum h) s)
    (i : R) (hi : G.rowImage a i x = 0) : x = 0 := by
  obtain ⟨u, hu⟩ := (G.row_solution hs).mp hx
  apply G.row_zero_propagates hc ha hh hu i
  obtain ⟨e, rfl⟩ := G.row_onto hc i
  apply mul_right_cancel₀ (hh e)
  rw [hu e, zero_mul]
  simpa [rowImage_apply] using congrFun hi e

theorem nonzero_fits (hc : G.Connected) (ha : ∀ e, a e ≠ 0) (hh : ∀ e, h e ≠ 0)
    (hs : ∀ i, i ∈ s) (hx : x ∈ lines (G.rowImage a) (G.rowDatum h) s)
    (hn : x ≠ 0) : G.Fits a h x := by
  obtain ⟨u, hu⟩ := (G.row_solution hs).mp hx
  have hun (i : R) : u i ≠ 0 := fun hi => hn (G.row_zero_propagates hc ha hh hu i hi)
  refine ⟨fun i => (u i)⁻¹, fun e => ?_⟩
  rw [mul_assoc, ← hu e, inv_mul_cancel_left₀ (hun _)]

theorem fits_solution (hc : G.Connected) (hh : ∀ e, h e ≠ 0)
    (hs : ∀ i, i ∈ s) (hx : G.Fits a h x) :
    x ∈ lines (G.rowImage a) (G.rowDatum h) s := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨hun, _, _⟩ := G.nonzero_factors hc hh u hu
  apply (G.row_solution hs).mpr
  refine ⟨fun i => (u i)⁻¹, fun e => ?_⟩
  rw [hu e, mul_assoc (u _), inv_mul_cancel_left₀ (hun _)]

theorem solution_dimension (hc : G.Connected) (ha : ∀ e, a e ≠ 0) (hh : ∀ e, h e ≠ 0)
    (hs : ∀ i, i ∈ s) :
    dimQ (lines (G.rowImage a) (G.rowDatum h) s) = if G.Scales a h then 1 else 0 := by
  split
  · next he =>
      obtain ⟨u, z, _, hn, hf⟩ := he
      have hz : G.Fits a h z := ⟨u, hf⟩
      have hzn : z ≠ 0 := by
        obtain ⟨e⟩ := hc.edge
        exact fun hzero => hn (G.col e) (congrFun hzero _)
      have heq : lines (G.rowImage a) (G.rowDatum h) s = K ∙ z := by
        refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem z _).mpr
          (G.fits_solution hc hh hs hz))
        intro v hv
        by_cases hn' : v = 0
        · exact hn' ▸ (Submodule.zero_mem _)
        · have hfit := G.nonzero_fits hc ha hh hs hv hn'
          obtain ⟨k, _, hk⟩ := G.fits_unique hc hh hz hfit
          exact Submodule.mem_span_singleton.mpr ⟨k, hk⟩
      rw [heq, dimQ_line hzn]
  · next he =>
      have hbot : lines (G.rowImage a) (G.rowDatum h) s = ⊥ := by
        refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
        by_contra hn
        exact he ((G.scales_iff hc hh).mpr ⟨v, G.nonzero_fits hc ha hh hs hv hn⟩)
      rw [hbot, dimQ_bot]

end Solutions

end

#print axioms rowImage_apply
#print axioms rowDatum_nonzero
#print axioms missing_row
#print axioms row_evaluation
#print axioms equations_kernel
#print axioms row_solution
#print axioms row_zero_propagates
#print axioms zero_image
#print axioms nonzero_fits
#print axioms fits_solution
#print axioms solution_dimension

end TensorTDA.Thin.Pattern
