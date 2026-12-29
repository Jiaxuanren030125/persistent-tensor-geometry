import CellSample
import CellAxes
import Mathlib.Data.Real.Basic

/-!
# Rank-exact resolutions over the plane from finite presentations

The ambient grade lattice has the single formal terminal grade. The
construction works on the product of any two nonempty linear orders.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic

variable {K G H X Y : Type*} [Field K] [Fintype G] [Fintype H]
    [LinearOrder X] [LinearOrder Y]

def finiteGrade (s : G → X × Y) (i : G) : WithTop (X × Y) := ↑(s i)

theorem grid_total [Nonempty X] [Nonempty Y] (s : G → X × Y) (t : H → X × Y) :
    ∃ (m n : ℕ) (f : Axis m ↪o X) (g : Axis n ↪o Y) (u : G → Grid m n) (v : H → Grid m n),
      m + 1 ≤ max 1 (Fintype.card G + Fintype.card H) ∧
      n + 1 ≤ max 1 (Fintype.card G + Fintype.card H) ∧
      (∀ i, embed f g ↑(u i) = ↑(s i)) ∧ (∀ j, embed f g ↑(v j) = ↑(t j)) := by
  cases isEmpty_or_nonempty (G ⊕ H) with
  | inr h =>
    obtain ⟨m,n,f,g,u,v,ha,hb,hu,hv⟩ := grid_list s t
    exact ⟨m,n,f,g,u,v,ha.trans (le_max_right _ _),hb.trans (le_max_right _ _),hu,hv⟩
  | inl h =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨m,f,_,hm,_⟩ := axis_list (fun _ : Unit => x)
    obtain ⟨n,g,_,hn,_⟩ := axis_list (fun _ : Unit => y)
    rw [Fintype.card_unit] at hm hn
    exact ⟨m,n,f,g,fun i => (h.false (.inl i)).elim,fun j => (h.false (.inr j)).elim,
      hm.trans (le_max_left _ _),hn.trans (le_max_left _ _),
      fun i => (h.false (.inl i)).elim,fun j => (h.false (.inr j)).elim⟩

theorem area_budget {m n a b : ℕ} (hm : m + 1 ≤ max 1 (a + b))
    (hn : n + 1 ≤ max 1 (a + b)) :
    (4 * ((m + 1) * (n + 1)) + 2) * a ≤ (4 * (a + b)^2 + 2) * a := by
  by_cases h : a = 0
  · simp [h]
  · rw [max_eq_right (by omega : 1 ≤ a + b)] at hm hn
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hn)) _)

theorem cubic_budget {a b B : ℕ} (h : a + b ≤ B) :
    (4 * (a + b)^2 + 2) * a ≤ 6 * B^3 := by
  by_cases h0 : B = 0
  · have ha : a = 0 := by omega
    simp [ha]
  have h₂ : 1 ≤ B^2 := Nat.one_le_pow _ _ (by omega)
  have h₁ := Nat.pow_le_pow_left h 2
  rw [show 3 = 2 + 1 from rfl, pow_succ B 2, ← mul_assoc]
  exact Nat.mul_le_mul (by omega) (by omega)

variable [Nonempty X] [Nonempty Y]
    (M : Presentation K (G → K) (WithTop (X × Y)))
    (s : G → X × Y) (t : H → X × Y) (w : H → G → K)

/-- All maps, ordinary and rank exact, are constructed on the ambient
grade lattice. The total budget counts the ordinary labels before any
diagonal cancellation. The zero presentation is included. -/
theorem plane_growth (hU : M.U = active K (finiteGrade s))
    (hD : Columns M (finiteGrade t) w) (ht : M.D ⊤ = M.U ⊤) :
    ∃ (I J L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L)
      (u v : ∀ i, Labels I J L i → WithTop (X × Y)),
      Nonempty (ProductResolution M u v) ∧ Nonempty (HookResolution M u v) ∧
      (∀ i, 3 ≤ i → IsEmpty (Labels I J L i)) ∧
      ∀ degrees : Finset ℕ,
        Hooks.size u v degrees ≤ ∑ i ∈ degrees, Fintype.card (Labels I J L i) ∧
        (∑ i ∈ degrees, Fintype.card (Labels I J L i)) ≤
          (4 * (Fintype.card G + Fintype.card H)^2 + 2) * Fintype.card G := by
  obtain ⟨m,n,f,g,a,b,hm,hn,ha,hb⟩ := grid_total s t
  let e := embed f g
  let A := finiteGrade a
  let B := finiteGrade b
  have ha' : e ∘ A = finiteGrade s := funext ha
  have hb' : e ∘ B = finiteGrade t := funext hb
  rw [← ha'] at hU
  rw [← hb'] at hD
  have hs := sample_active e M A hU
  have hfin (i : G) : A i ≤ lastGrid m n := WithTop.coe_le_coe.mpr le_top
  obtain ⟨I,J,L,iI,iJ,iL,u,v,⟨R⟩,hstop,hcost⟩ := ordinary_exists (sample M e) A hs
  let T := R.extend (FiniteSource.intersection_stable (sample M e) _ A hs hfin)
  let W := stretch (embed_floors f g)
    (sampled_extension e M A (embed_top f g) (embed_floors f g) hU B hD) T
  refine ⟨I,J,L,iI,iJ,iL,_,_,⟨W⟩,⟨W.toHooks ht⟩,hstop,fun d => ⟨Hooks.size_le _ _ d,?_⟩⟩
  exact (truncate_labels hstop d).trans
    (hcost.trans ((bound_area (sample M e)).trans (area_budget hm hn)))

/-- Real grades with one extra greatest point, arbitrary field and arbitrary
finite generator and relation lists. -/
theorem real_growth (M : Presentation K (G → K) (WithTop (ℝ × ℝ)))
    (s : G → ℝ × ℝ) (t : H → ℝ × ℝ) (w : H → G → K)
    (hU : M.U = active K (finiteGrade s)) (hD : Columns M (finiteGrade t) w)
    (ht : M.D ⊤ = M.U ⊤) {B : ℕ} (hB : Fintype.card G + Fintype.card H ≤ B) :
    ∃ (I J L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L)
      (u v : ∀ i, Labels I J L i → WithTop (ℝ × ℝ)),
      Nonempty (HookResolution M u v) ∧
      (∀ i, 3 ≤ i → IsEmpty (Labels I J L i)) ∧
      ∀ degrees : Finset ℕ, Hooks.size u v degrees ≤ 6 * B^3 := by
  obtain ⟨I,J,L,iI,iJ,iL,u,v,_,R,hs,h⟩ := plane_growth M s t w hU hD ht
  exact ⟨I,J,L,iI,iJ,iL,u,v,R,hs,fun d =>
    (h d).1.trans ((h d).2.trans (cubic_budget hB))⟩

#print axioms grid_total
#print axioms area_budget
#print axioms cubic_budget
#print axioms plane_growth
#print axioms real_growth

end TensorTDA.Cell
