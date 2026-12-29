import ClauseMasks
import Mathlib.Data.Fintype.BigOperators

/-! # Exact index counts and decomposition of sums over the inner slots -/

namespace PTG.Clause

variable (V C : Type) [Fintype V] [Fintype C]

theorem card_slot : Fintype.card (Slot V C) = 3 * Fintype.card V + 2 * Fintype.card C + 3 := by
  let e : Unit ⊕ Unit ⊕ Unit ⊕ (V × Bool) ⊕ V ⊕ C ⊕ C ≃ Slot V C := proxy_equiv% (Slot V C)
  rw [← Fintype.card_congr e]
  simp
  omega

theorem card_row : Fintype.card (Row V C) = 2 * Fintype.card V + Fintype.card C + 2 := by
  let e : Unit ⊕ Unit ⊕ (V × Bool) ⊕ C ≃ Row V C := proxy_equiv% (Row V C)
  rw [← Fintype.card_congr e]
  simp
  omega

theorem card_extra : Fintype.card (Extra V C) = Fintype.card V + Fintype.card C + 1 := by
  simp [Extra, add_comm]

theorem card_outer : Fintype.card (Outer V C) = 3 * Fintype.card V + 2 * Fintype.card C + 3 := by
  rw [Fintype.card_sum, card_row, card_extra]
  omega

theorem square_card : Fintype.card (Slot V C) = Fintype.card (Outer V C) :=
  (card_slot V C).trans (card_outer V C).symm

variable {V C}

/-- Split each matrix entry into the seven types of inner contribution. -/
theorem sum_slot {K : Type*} [AddCommMonoid K] (g : Slot V C → K) :
    ∑ x, g x = g .e + (g .f + (g .d + ((∑ u, g (.lit u)) +
      ((∑ i, g (.mid i)) + ((∑ c, g (.pre c)) + (∑ c, g (.post c))))))) := by
  let e : Unit ⊕ Unit ⊕ Unit ⊕ (V × Bool) ⊕ V ⊕ C ⊕ C ≃ Slot V C := proxy_equiv% (Slot V C)
  rw [← e.sum_comp g]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

#print axioms card_slot
#print axioms card_row
#print axioms card_extra
#print axioms card_outer
#print axioms square_card
#print axioms sum_slot

end PTG.Clause
