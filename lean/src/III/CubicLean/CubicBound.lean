import FiniteSource
import FullMinors

/-!
# Conditional finite-grid estimate

This entry point makes the missing homological input explicit. The ordinary
resolution, its length and its weighted size are hypotheses. The splitting
of every slice, the diagonal quotient, rank exactness, multiplicity counting
and the final estimates are conclusions.
-/

namespace TensorTDA.Cubic

open Module

section Truncation

/-- A bound on the support of the ordinary resolution lets us sum over
arbitrary finite degree sets without losing a term. -/
theorem truncate_labels {A : ℕ → Type*} [∀ n, Fintype (A n)] {L : ℕ}
    (hstop : ∀ n, L ≤ n → IsEmpty (A n)) (degrees : Finset ℕ) :
    (∑ n ∈ degrees, Fintype.card (A n)) ≤ ∑ n ∈ Finset.range L, Fintype.card (A n) := by
  calc
    _ ≤ ∑ n ∈ Finset.range L ∪ degrees, Fintype.card (A n) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro n _ hn
      haveI := hstop n (le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))
      exact Fintype.card_eq_zero

end Truncation

section Bound

variable {K G Q I J S Y : Type*} [Field K] [Fintype G] [Lattice Q] [OrderTop Q]
    [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J] [OrderTop I] [OrderTop J]
    [Fintype S] [Fintype Y] {m : Q} {M : Presentation K (G → K) Q}
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {u v : ∀ n, A n → Q}

/-- Each frozen index contributes at most one generator-space dimension
times its simple-resolution cost. The ordinary gluing and its budget are
assumed in `R`, `hstop` and `hcost`. The output resolution uses the very
same label types and hence also stops in degree `2*d-2`. -/
theorem finite_source_growth
    (s : G → Q) (hU : M.U = active K s) (hs : ∀ i, s i ≤ m) (ht : M.D ⊤ = M.U ⊤)
    (f : S → I × J → Q) (hf : ∀ c p q, f c (p ⊓ q) = f c p ⊓ f c q)
    (b : Y → Q) (c : S × Y → ℕ) {d N B : ℕ}
    (hd : 2 ≤ d) (hG : Fintype.card G ≤ B) (hN : N ≤ B) (hB : 0 < B)
    (hS : Fintype.card S ≤ N ^ (d-2)) (hY : Fintype.card Y ≤ N ^ d + 1)
    (hc : ∀ z, c z ≤ 2 ^ (2*d-2))
    (R : FiniteSource.Resolution m M u v) (hstop : ∀ n, 2*d-1 ≤ n → IsEmpty (A n))
    (hcost : (∑ n ∈ Finset.range (2*d-1), Fintype.card (A n)) ≤ SliceCost.cost M f b c) :
    (∃ X : ∀ z, Splitting (SliceCost.slice M f b z),
      ∀ z, (∑ p, finrank K ((X z).piece p)) = finrank K (SliceCost.slice M f b z ⊤) ∧
        finrank K (SliceCost.slice M f b z ⊤) ≤ Fintype.card G) ∧
    Nonempty (HookResolution M u v) ∧
    ∀ degrees : Finset ℕ,
      Hooks.size u v degrees ≤ 2 ^ (2*d-2) * Fintype.card G * N ^ (d-2) * (N ^ d + 1) ∧
      Hooks.size u v degrees ≤ 2 ^ (2*d-1) * B ^ (2*d-1) := by
  let T := R.extend (FiniteSource.intersection_stable M m s hU hs)
  refine ⟨SliceCost.simultaneous M f b s hU hf, ⟨T.toHooks ht⟩, fun degrees => ?_⟩
  exact (SliceCost.transfer_budget M f b T.restrict ht hd hG hN hB hS hY c hc degrees
    ((truncate_labels hstop degrees).trans hcost)).2

end Bound

#print axioms truncate_labels
#print axioms finite_source_growth

end TensorTDA.Cubic
