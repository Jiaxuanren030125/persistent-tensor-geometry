import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Recovering multiplicities from principal lower sets

Only the joint image of the two finite families needs to be tested.
The ambient poset need not be finite. Indices distinguish repeated values.
-/

namespace TensorTDA.Signed

noncomputable section

open Finset
open scoped Classical

variable {I J P : Type*} [Fintype I] [Fintype J]

/-- The number of occurrences with value at most the threshold. -/
def lowerCount [LE P] (A : I → P) (p : P) : ℕ :=
  (univ.filter fun i => A i ≤ p).card

/-- The number of occurrences at one value. -/
def mult (A : I → P) (p : P) : ℕ :=
  (univ.filter fun i => A i = p).card

theorem mult_eq_zero_of_outside (A : I → P) (s : Finset P)
    (hA : ∀ i, A i ∈ s) {p : P} (hp : p ∉ s) : mult A p = 0 := by
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i _ hi
  exact hp (hi ▸ hA i)

variable [PartialOrder P]

theorem lowerCount_eq_sum (A : I → P) (s : Finset P)
    (hA : ∀ i, A i ∈ s) (p : P) :
    lowerCount A p = ∑ q ∈ s.filter (· ≤ p), mult A q := by
  have hm : Set.MapsTo A (↑(univ.filter fun i => A i ≤ p) : Set I)
      (↑(s.filter (· ≤ p)) : Set P) :=
    fun i hi => mem_filter.mpr ⟨hA i, (mem_filter.mp hi).2⟩
  unfold lowerCount
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun q hq => congrArg Finset.card ?_
  have hqp := (mem_filter.mp hq).2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h.le.trans hqp, h⟩⟩

/-- At a minimal discrepancy, all strictly lower multiplicities cancel. -/
theorem mult_eq_of_lowerCount_eq (A : I → P) (B : J → P) (s : Finset P)
    (hA : ∀ i, A i ∈ s) (hB : ∀ j, B j ∈ s)
    (h : ∀ p ∈ s, lowerCount A p = lowerCount B p) (p : P) :
    mult A p = mult B p := by
  by_cases hp : p ∈ s
  · by_contra hn
    let bad := s.filter fun x => mult A x ≠ mult B x
    have hbad : bad.Nonempty := ⟨p, mem_filter.mpr ⟨hp, hn⟩⟩
    obtain ⟨q, hq, hmin⟩ := Finset.exists_minimal hbad
    obtain ⟨hqs, hne⟩ := mem_filter.mp hq
    let down := s.filter (· ≤ q)
    have hqd : q ∈ down := mem_filter.mpr ⟨hqs, le_rfl⟩
    have he : (∑ x ∈ down.erase q, mult A x) = ∑ x ∈ down.erase q, mult B x := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hxq, hxd⟩ := mem_erase.mp hx
      obtain ⟨hxs, hle⟩ := mem_filter.mp hxd
      by_contra hxne
      exact hxq (le_antisymm hle (hmin (mem_filter.mpr ⟨hxs, hxne⟩) hle))
    have hc := h q hqs
    rw [lowerCount_eq_sum A s hA, lowerCount_eq_sum B s hB,
      ← sum_erase_add down _ hqd, ← sum_erase_add down (mult B) hqd, he] at hc
    exact hne (Nat.add_left_cancel hc)
  · rw [mult_eq_zero_of_outside A s hA hp, mult_eq_zero_of_outside B s hB hp]

/-- Bijections between the finite fibres assemble to a bijection of occurrences. -/
theorem match_of_lowerCount_eq (A : I → P) (B : J → P) (s : Finset P)
    (hA : ∀ i, A i ∈ s) (hB : ∀ j, B j ∈ s)
    (h : ∀ p ∈ s, lowerCount A p = lowerCount B p) :
    ∃ σ : I ≃ J, ∀ i, A i = B (σ i) := by
  let e (p : P) : {i // A i = p} ≃ {j // B j = p} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact mult_eq_of_lowerCount_eq A B s hA hB h p)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end

#print axioms mult_eq_zero_of_outside
#print axioms lowerCount_eq_sum
#print axioms mult_eq_of_lowerCount_eq
#print axioms match_of_lowerCount_eq

end TensorTDA.Signed

