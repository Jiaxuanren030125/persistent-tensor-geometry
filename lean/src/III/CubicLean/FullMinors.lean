import GoodPairs

/-!
# The good-pair criterion under a full-minor hypothesis

The full-minor hypothesis is formulated as injectivity of every square
submatrix on supported vectors. Existence of such matrices is separate.
-/

namespace TensorTDA.Cubic.GoodPairs

variable {K G I C : Type*} [Field K]

def supp (x : G → K) : Set G := {i | x i ≠ 0}

/-- Every square restriction has zero kernel, stated without choosing an
ordering of either its row labels or its column labels. -/
def FullMinors (R : (G → K) →ₗ[K] (G → K)) : Prop :=
  ∀ A D : Set G, A.ncard = D.ncard →
    ∀ y : G → K, supp y ⊆ D → (∀ i ∈ A, R y i = 0) → y = 0

namespace FullMinors

variable {R : (G → K) →ₗ[K] (G → K)}

theorem injective (h : FullMinors R) : Function.Injective R := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply h Set.univ Set.univ rfl _ (Set.subset_univ _)
  intro i _
  rw [map_sub, hxy, sub_self]
  rfl

variable [Fintype G]

theorem support_sum (h : FullMinors R) {y : G → K} (hy : y ≠ 0) :
    Fintype.card G < (supp (R y)).ncard + (supp y).ncard := by
  by_contra! hsmall
  have hc := Set.ncard_add_ncard_compl (supp (R y))
  rw [Nat.card_eq_fintype_card] at hc
  have hs : (supp y).ncard ≤ (supp (R y))ᶜ.ncard := by omega
  obtain ⟨A, ha, he⟩ := Set.exists_subset_card_eq hs
  apply hy (h A (supp y) he y (fun _ hv => hv) _)
  intro i hi
  by_contra hn
  exact ha hi hn

theorem saturated (h : FullMinors R) {A D : Set G}
    (hc : A.ncard + D.ncard = Fintype.card G + 1)
    {y : G → K} (hy : R y ≠ 0) (hA : supp (R y) ⊆ A) (hD : supp y ⊆ D) :
    supp (R y) = A ∧ supp y = D := by
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ map_zero R)
  have hs := h.support_sum hy0
  have ha := Set.ncard_le_ncard hA
  have hd := Set.ncard_le_ncard hD
  exact ⟨Set.eq_of_subset_of_ncard_le hA (by omega), Set.eq_of_subset_of_ncard_le hD (by omega)⟩

end FullMinors

variable [Fintype G] [Lattice C] (s t : G → I → C)

/-- No relation is active at the source. The active counts add to the
generator count plus one, and both endpoints are attained on each axis. -/
structure Balanced (z : Window (I → C)) : Prop where
  clear : ∀ j, ¬ t j ≤ z.val.1
  counts : {g | s g ≤ z.val.1}.ncard + {j | t j ≤ z.val.2}.ncard = Fintype.card G + 1
  source : ∀ i, ∃ k, s k ≤ z.val.1 ∧ s k i = z.val.1 i
  target : ∀ i, ∃ k, t k ≤ z.val.2 ∧ t k i = z.val.2 i

variable {s t} {R : (G → K) →ₗ[K] (G → K)}

theorem FullMinors.good (h : FullMinors R) {z : Window (I → C)} (hz : Balanced s t z) :
    Good s t R z := by
  refine ⟨hz.clear, by rw [hz.counts]; exact Nat.lt_succ_self _, ?_⟩
  intro y hy hx hn
  have hA : supp (R y) ⊆ {g | s g ≤ z.val.1} :=
    fun i hi => by_contradiction (fun h' => hi (mem_active.mp hx i h'))
  have hD : supp y ⊆ {j | t j ≤ z.val.2} :=
    fun i hi => by_contradiction (fun h' => hi (mem_active.mp hy i h'))
  obtain ⟨ha, hd⟩ := h.saturated hz.counts hn hA hD
  constructor
  · intro i
    obtain ⟨k, hk, he⟩ := hz.source i
    exact ⟨k, he, ha.symm.subset hk⟩
  · intro i
    obtain ⟨k, hk, he⟩ := hz.target i
    exact ⟨k, he, hd.symm.subset hk⟩

theorem forced_balanced (hsep : ∀ g j, s g ≤ t j) (h : FullMinors R)
    {Z : Type*} [Fintype Z] (z : Z → Window (I → C))
    (hz : Function.Injective z) (hb : ∀ i, Balanced s t (z i))
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {u v : ∀ n, A n → I → C}
    (L : HookResolution (diagram s t R hsep) u v) :
    Fintype.card Z ≤ {i | ∃ p, i ∈ Hooks.live (u 0) (v 0) p}.ncard :=
  forced s t R hsep h.injective z hz (fun i => h.good (hb i)) L

#print axioms FullMinors.injective
#print axioms FullMinors.support_sum
#print axioms FullMinors.saturated
#print axioms FullMinors.good
#print axioms forced_balanced

end TensorTDA.Cubic.GoodPairs
