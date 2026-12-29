import CellResolution

/-!
# Finite planar rank-exact growth, without a resolution hypothesis

The grids have m+1 and n+1 entries, and there is exactly one extra
terminal grade. The source is finite. At the terminal target the
presented quotient is zero.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic Module

variable {K G : Type*} [Field K] {m n : ℕ}
    (M : Presentation K (G → K) (Grade m n))

def source (_ : Unit) (p : Grid m n) : Grade m n := ↑p

def target (b : Option (Grid m n)) : Grade m n := b

theorem target_count : Fintype.card (Option (Grid m n)) = (m + 1) * (n + 1) + 1 := by
  simp [Grid, Axis]

theorem cost_eq :
    SliceCost.cost M source target (fun _ => 4) =
      4 * (finrank K (lifted M ⊤ ⊤) + finiteCost (lifted M)) := by
  unfold SliceCost.cost
  rw [Fintype.sum_prod_type, Fintype.sum_unique, ← Finset.mul_sum, Fintype.sum_option,
    Fintype.sum_prod_type]
  rfl

variable [Fintype G]

theorem bound_cost : bound M ≤ SliceCost.cost M source target (fun _ => 4) := by
  rw [cost_eq, bound]
  have h := Submodule.finrank_mono (lifted_mono M ⊤ (le_top (a := lastGrid m n)))
  omega

theorem bound_area :
    bound M ≤ (4 * ((m + 1) * (n + 1)) + 2) * Fintype.card G := by
  have h (b : Grade m n) : finrank K (lifted M ⊤ b) ≤ Fintype.card G :=
    (Submodule.finrank_le _).trans_eq (finrank_pi K)
  have ht : finiteCost (lifted M) ≤ ((m+1)*(n+1)) * Fintype.card G := by
    calc
      _ ≤ ∑ _i : Axis m, ∑ _j : Axis n, Fintype.card G :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h ↑(i,j)
      _ = _ := by simp [Axis, mul_assoc]
  rw [bound, add_mul, mul_assoc]
  have h₁ := h ⊤
  have h₂ := h (lastGrid m n)
  omega

/-- In the planar case all three ordinary inputs of
`TensorTDA.Cubic.finite_source_growth` are constructed. The same labels
work for every finite set of degrees, and vanish above degree two. -/
theorem planar_growth (s : G → Grade m n) (hU : M.U = active K s)
    (hs : ∀ i, s i ≤ lastGrid m n) (ht : M.D ⊤ = M.U ⊤)
    {N B : ℕ} (hm : m + 1 ≤ N) (hn : n + 1 ≤ N) (hG : Fintype.card G ≤ B) (hN : N ≤ B) :
    ∃ (I J H : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype H)
      (u v : ∀ i, Labels I J H i → Grade m n),
      Nonempty (FiniteSource.Resolution (lastGrid m n) M u v) ∧
      Nonempty (HookResolution M u v) ∧
      (∀ i, 3 ≤ i → IsEmpty (Labels I J H i)) ∧
      (∑ i ∈ Finset.range 3, Fintype.card (Labels I J H i)) ≤ bound M ∧
      ∀ degrees : Finset ℕ,
        Hooks.size u v degrees ≤ bound M ∧
        Hooks.size u v degrees ≤ (4 * ((m + 1) * (n + 1)) + 2) * Fintype.card G ∧
        Hooks.size u v degrees ≤ 4 * Fintype.card G * (N^2 + 1) ∧
        Hooks.size u v degrees ≤ 8 * B^3 := by
  obtain ⟨I,J,H,iI,iJ,iH,u,v,⟨R⟩,hstop,hcost⟩ := ordinary_exists M s hU
  have hY : Fintype.card (Option (Grid m n)) ≤ N^2 + 1 := by
    rw [target_count, pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul hm hn) 1
  have htgt := finite_source_growth (d := 2) (N := N) (B := B)
    s hU hs ht source (fun _ => WithTop.coe_inf) target (fun _ => 4)
    le_rfl hG hN (by omega) (by simp) hY (fun _ => le_rfl) R hstop (hcost.trans (bound_cost M))
  refine ⟨I,J,H,iI,iJ,iH,u,v,⟨R⟩,htgt.2.1,hstop,hcost,fun degrees => ?_⟩
  have h := (Hooks.size_le u v degrees).trans ((truncate_labels hstop degrees).trans hcost)
  refine ⟨h, h.trans (bound_area M), ?_, (htgt.2.2 degrees).2⟩
  simpa only [show 2 * 2 - 2 = 2 by decide, show 2 - 2 = 0 by decide, pow_zero, mul_one,
    show (2 : ℕ)^2 = 4 by decide] using (htgt.2.2 degrees).1

#print axioms target_count
#print axioms cost_eq
#print axioms bound_cost
#print axioms bound_area
#print axioms planar_growth

end TensorTDA.Cell
