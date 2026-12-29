import CellBasis

/-!
# Counting the cellular terms on a product

For every target, assume an internal splitting in the source variable.
No simultaneous choice across targets is needed. Every cell contributes
at most the dimension at the largest source and its lower target corner.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {m n : ℕ}
    {P : Type} [PartialOrder P]

theorem box_slots (L : Grid m n → Submodule K E) (a : Grid m n) (r s : ℕ) :
    box L a r s = Submodule.pi Set.univ (fun i : Axis m =>
      Submodule.pi Set.univ (fun j : Axis n =>
        slot (i.val + r ≤ a.1.val ∧ j.val + s ≤ a.2.val) (L (i,j)))) := by
  ext x
  constructor
  · intro h
    refine Submodule.mem_pi.mpr fun i _ => Submodule.mem_pi.mpr fun j _ =>
      ⟨((h i).1 j).1, fun hn => ?_⟩
    by_cases hi : i.val + r ≤ a.1.val
    · exact ((h i).1 j).2 (fun hj => hn ⟨hi,hj⟩)
    · exact congrFun ((h i).2 hi) j
  · intro h i
    have ht (j : Axis n) :=
      Submodule.mem_pi.mp (Submodule.mem_pi.mp h i (Set.mem_univ i)) j (Set.mem_univ j)
    exact ⟨fun j => ⟨(ht j).1, fun hj => (ht j).2 (fun h' => hj h'.2)⟩,
      fun hi => funext fun j => (ht j).2 (fun h' => hi h'.1)⟩

theorem slot_false {U : Submodule K E} {p : Prop} (h : ¬ p) : slot p U = ⊥ :=
  bot_unique (fun _ hx => hx.2 h)

variable [Fintype P] [OrderTop P] [FiniteDimensional K E]

theorem cell_free {W : P → Submodule K E} (S : Splitting W)
    (i : Axis m) (j : Axis n) (r s : ℕ) :
    Free (fun p (y : Grade m n) =>
      slot (i.val + r ≤ (clip y).1.val ∧ j.val + s ≤ (clip y).2.val) (W p))
        (finrank K (W ⊤)) := by
  by_cases h : i.val + r < m + 1 ∧ j.val + s < n + 1
  · let a : Grid m n := (⟨i.val + r,h.1⟩,⟨j.val + s,h.2⟩)
    have he (y : Grade m n) :
        (i.val + r ≤ (clip y).1.val ∧ j.val + s ≤ (clip y).2.val) = ((↑a : Grade m n) ≤ y) :=
      propext (coe_le_iff a y).symm
    simp only [he]
    exact Free.split _ S
  · have he (y : Grade m n) :
        ¬ (i.val + r ≤ (clip y).1.val ∧ j.val + s ≤ (clip y).2.val) :=
      fun hz => h ⟨lt_of_le_of_lt hz.1 (clip y).1.isLt, lt_of_le_of_lt hz.2 (clip y).2.isLt⟩
    simp only [slot_false (he _)]
    exact Free.zero

noncomputable def finiteCost (L : P → Grade m n → Submodule K E) : ℕ :=
  ∑ i : Axis m, ∑ j : Axis n, finrank K (L ⊤ ↑(i,j))

variable {L : P → Grade m n → Submodule K E}

theorem box_free (S : ∀ b, Splitting (fun p => L p b)) (r s : ℕ) :
    Free (fun p y => box (inside (L p)) (clip y) r s) (finiteCost L) := by
  simp only [box_slots]
  exact Free.pi (fun i : Axis m => Free.pi (fun j : Axis n => cell_free (S ↑(i,j)) i j r s))

theorem vertices_free (S : ∀ b, Splitting (fun p => L p b)) :
    Free (fun p y => C₀ (L p) y) (finiteCost L + finrank K (L ⊤ ⊤)) :=
  Free.prod (box_free S 0 0) (Free.split ⊤ (S ⊤))

theorem edges_free (S : ∀ b, Splitting (fun p => L p b)) :
    Free (fun p y => C₁ (L p) y)
      (finiteCost L + finiteCost L + finrank K (L ⊤ (lastGrid m n))) :=
  Free.prod (Free.prod (box_free S 1 0) (box_free S 0 1)) (Free.split ⊤ (S (lastGrid m n)))

theorem squares_free (S : ∀ b, Splitting (fun p => L p b)) :
    Free (fun p y => C₂ (L p) y) (finiteCost L) :=
  box_free S 1 1

#print axioms box_slots
#print axioms cell_free
#print axioms box_free
#print axioms vertices_free
#print axioms edges_free
#print axioms squares_free

end TensorTDA.Cell
