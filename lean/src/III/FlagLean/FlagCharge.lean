import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod

/-!
# The pair and triple count for two coordinate flags

An ordered pair of target labels selects all coordinates in its lower
rectangle. If both labels are selected, charge each selected label other
than the first to the set of up to three labels. Coordinate maxima recover
the ordered pair, and the exclusion of the first label recovers the third.
-/

namespace TensorTDA.Flag
noncomputable section
open scoped Classical

variable {I : Type*} [Fintype I]

def selected (x y : I → ℕ) (ij : I × I) : Finset I :=
  Finset.univ.filter fun k => x k ≤ x ij.1 ∧ y k ≤ y ij.2

theorem mem_selected {x y : I → ℕ} {ij : I × I} {k : I} :
    k ∈ selected x y ij ↔ x k ≤ x ij.1 ∧ y k ≤ y ij.2 := by
  simp [selected]

def claims (x y : I → ℕ) (ij : I × I) : Finset I :=
  if ij.1 ∈ selected x y ij ∧ ij.2 ∈ selected x y ij then
    (selected x y ij).erase ij.1
  else ∅

theorem mem_claims {x y : I → ℕ} {ij : I × I} {k : I} :
    k ∈ claims x y ij ↔ ij.1 ∈ selected x y ij ∧ ij.2 ∈ selected x y ij ∧
      k ≠ ij.1 ∧ k ∈ selected x y ij := by
  simp only [claims]
  split
  · rename_i h
    exact ⟨fun hk => ⟨h.1, h.2, Finset.mem_erase.mp hk⟩, fun hk =>
      Finset.mem_erase.mpr hk.2.2⟩
  rename_i h
  exact iff_of_false (Finset.notMem_empty _) fun hk => h ⟨hk.1, hk.2.1⟩

def tickets (x y : I → ℕ) : Finset (Σ _ : I × I, I) :=
  Finset.univ.sigma (claims x y)

def charge (t : Σ _ : I × I, I) : Finset I := {t.1.1, t.1.2, t.2}

theorem ticket_info {x y : I → ℕ} {t : Σ _ : I × I, I} (ht : t ∈ tickets x y) :
    t.2 ≠ t.1.1 ∧ charge t ⊆ selected x y t.1 := by
  obtain ⟨hi, hj, hk, hmem⟩ := mem_claims.mp (Finset.mem_sigma.mp ht).2
  refine ⟨hk, ?_⟩
  intro n hn
  simp only [charge, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact hi
  · exact hj
  exact hmem

theorem charge_injective (x y : I → ℕ) (hx : Function.Injective x) (hy : Function.Injective y) :
    Set.InjOn charge (tickets x y : Set (Σ _ : I × I, I)) := by
  intro s hs t ht he
  obtain ⟨hsn, hsl⟩ := ticket_info hs
  obtain ⟨htn, htl⟩ := ticket_info ht
  have h1 : s.1.1 = t.1.1 := by
    apply hx
    apply le_antisymm
    · exact (mem_selected.mp (htl (by rw [← he]; simp [charge] : s.1.1 ∈ charge t))).1
    exact (mem_selected.mp (hsl (by rw [he]; simp [charge] : t.1.1 ∈ charge s))).1
  have h2 : s.1.2 = t.1.2 := by
    apply hy
    apply le_antisymm
    · exact (mem_selected.mp (htl (by rw [← he]; simp [charge] : s.1.2 ∈ charge t))).2
    exact (mem_selected.mp (hsl (by rw [he]; simp [charge] : t.1.2 ∈ charge s))).2
  have h3 : s.2 ∈ charge t := by rw [← he]; simp [charge]
  have h4 : t.2 ∈ charge s := by rw [he]; simp [charge]
  simp only [charge, Finset.mem_insert, Finset.mem_singleton, ← h1, ← h2] at h3 h4
  rw [← h1] at htn
  have hk : s.2 = t.2 := by
    rcases h3 with h | h | h
    · exact False.elim (hsn h)
    · rcases h4 with h' | h' | h'
      · exact False.elim (htn h')
      · exact h.trans h'.symm
      exact h'.symm
    exact h
  exact Sigma.ext (Prod.ext h1 h2) (heq_of_eq hk)

theorem charge_size {x y : I → ℕ} {t : Σ _ : I × I, I} (ht : t ∈ tickets x y) :
    (charge t).card = 2 ∨ (charge t).card = 3 := by
  have hki := (ticket_info ht).1
  by_cases hij : t.1.1 = t.1.2
  · left
    simp [charge, ← hij, Ne.symm hki]
  by_cases hjk : t.1.2 = t.2
  · left
    simp [charge, hjk, Ne.symm hki]
  right
  simp [charge, hij, Ne.symm hki, hjk]

theorem charge_bound (x y : I → ℕ) (hx : Function.Injective x) (hy : Function.Injective y) :
    (∑ ij, (claims x y ij).card) ≤ (Fintype.card I + 1).choose 3 := by
  let P := Finset.powersetCard 2 (Finset.univ : Finset I)
  let T := Finset.powersetCard 3 (Finset.univ : Finset I)
  have hmap : Set.MapsTo charge (tickets x y : Set (Σ _ : I × I, I)) (↑(P ∪ T)) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_union]
    rcases charge_size ht with h | h
    · exact Or.inl (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
    exact Or.inr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
  calc
    _ = (tickets x y).card := (Finset.card_sigma _ _).symm
    _ ≤ (P ∪ T).card := Finset.card_le_card_of_injOn charge hmap (charge_injective x y hx hy)
    _ ≤ P.card + T.card := Finset.card_union_le _ _
    _ = _ := by
      unfold P T
      rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ]
      exact (Nat.choose_succ_succ _ 2).symm

#print axioms charge_injective
#print axioms charge_bound

end
end TensorTDA.Flag
