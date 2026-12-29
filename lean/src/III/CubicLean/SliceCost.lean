import ProductResolution
import LocalSquares

/-!
# Weighted cost of the free slices

The estimate below keeps the input from the filtration argument explicit.
It assumes the existence of a resolution with the indicated weighted cost.
-/

namespace TensorTDA.Cubic.SliceCost

open Module

variable {K G P I J S Y : Type*} [Field K] [Fintype G] [Lattice P]
    [LinearOrder I] [LinearOrder J]
    [OrderTop I] [OrderTop J]
    (M : Presentation K (G → K) P) (f : S → I × J → P) (b : Y → P)

/-- The unquotiented intersection with two free coordinates. -/
def slice (z : S × Y) (p : I × J) : Submodule K (G → K) :=
  M.Lift (f z.1 p) (b z.2)

/-- Counting the top dimension is exact, including repeated generators. -/
theorem simultaneous [Fintype I] [Fintype J] (s : G → P) (hU : M.U = active K s)
    (hf : ∀ c p q, f c (p ⊓ q) = f c p ⊓ f c q) :
    ∃ X : ∀ z, Splitting (slice M f b z),
      ∀ z, (∑ p, finrank K ((X z).piece p)) = finrank K (slice M f b z ⊤) ∧
        finrank K (slice M f b z ⊤) ≤ Fintype.card G := by
  have he : ∀ z, Nonempty (Splitting (slice M f b z)) := by
    intro z
    unfold slice Presentation.Lift
    rw [hU]
    exact split_slice s (M.D (b z.2)) (f z.1) (hf z.1)
  let X := fun z => (he z).some
  exact ⟨X, fun z => ⟨(X z).total_count,
    (Submodule.finrank_le _).trans_eq (Module.finrank_pi K)⟩⟩

variable [Fintype S] [Fintype Y]

/-- The sum whose first factor is supplied by simple-module resolutions. -/
noncomputable def cost (c : S × Y → ℕ) : ℕ :=
  ∑ z, c z * finrank K (slice M f b z ⊤)

theorem weighted (d N : ℕ) (hS : Fintype.card S ≤ N ^ (d-2))
    (hY : Fintype.card Y ≤ N ^ d + 1) (c : S × Y → ℕ) (hc : ∀ z, c z ≤ 2 ^ (2*d-2)) :
    cost M f b c ≤ 2 ^ (2*d-2) * Fintype.card G * N ^ (d-2) * (N ^ d + 1) := by
  calc
    _ ≤ ∑ _z : S × Y, 2 ^ (2*d-2) * Fintype.card G :=
      Finset.sum_le_sum fun z _ => Nat.mul_le_mul (hc z)
        ((Submodule.finrank_le _).trans_eq (Module.finrank_pi K))
    _ = 2 ^ (2*d-2) * Fintype.card G * Fintype.card S * Fintype.card Y := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) hY

theorem power_bound {d N g B : ℕ} (hd : 2 ≤ d) (hg : g ≤ B) (hN : N ≤ B) (hB : 0 < B) :
    2 ^ (2*d-2) * g * N ^ (d-2) * (N ^ d + 1) ≤ 2 ^ (2*d-1) * B ^ (2*d-1) := by
  have h1 : 1 ≤ B ^ d := Nat.one_le_pow d B hB
  have ht : N ^ d + 1 ≤ 2 * B ^ d := by
    rw [two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left hN _) h1
  calc
    _ ≤ 2 ^ (2*d-2) * B * B ^ (d-2) * (2 * B ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg)
        (Nat.pow_le_pow_left hN _)) ht
    _ = _ := by
      have h₂ : 2 ^ (2*d-1) = 2 ^ (2*d-2) * (2 : ℕ) := by
        rw [← pow_succ, show 2*d-2+1 = 2*d-1 by omega]
      have h₃ : B ^ (2*d-1) = B * B ^ (d-2) * B ^ d := by
        rw [← pow_succ', ← pow_add, show d-2+1+d = 2*d-1 by omega]
      rw [h₂, h₃]
      ac_rfl

/-- Conditional on the ordinary resolution and its filtration cost, the
constructed hook resolution satisfies the explicit polynomial bound. -/
theorem transfer_budget [OrderTop P]
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {u v : ∀ n, A n → P}
    (R : IntersectionResolution M u v) (hM : M.D ⊤ = M.U ⊤)
    {d N B : ℕ} (hd : 2 ≤ d) (hG : Fintype.card G ≤ B) (hN : N ≤ B) (hB : 0 < B)
    (hS : Fintype.card S ≤ N ^ (d-2)) (hY : Fintype.card Y ≤ N ^ d + 1)
    (c : S × Y → ℕ) (hc : ∀ z, c z ≤ 2 ^ (2*d-2))
    (degrees : Finset ℕ) (hcost : (∑ n ∈ degrees, Fintype.card (A n)) ≤ cost M f b c) :
    Nonempty (HookResolution M u v) ∧
    Hooks.size u v degrees ≤ 2 ^ (2*d-2) * Fintype.card G * N ^ (d-2) * (N ^ d + 1) ∧
    Hooks.size u v degrees ≤ 2 ^ (2*d-1) * B ^ (2*d-1) := by
  have ht := R.transfer hM degrees _ (hcost.trans (weighted M f b d N hS hY c hc))
  exact ⟨ht.1, ht.2, ht.2.trans (power_bound hd hG hN hB)⟩

#print axioms simultaneous
#print axioms weighted
#print axioms power_bound
#print axioms transfer_budget

end TensorTDA.Cubic.SliceCost
