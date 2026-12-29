import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max

/-!
# Simultaneous splitting of a two-parameter intersection filtration

A complement to the sum of all strict predecessors is chosen at every grade.
For a meet-preserving bifiltration every such choice is globally independent.
The argument works in arbitrary ambient dimension. Well-foundedness is used
only for generation.
-/

namespace TensorTDA.Cubic

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

section Poset

variable {P : Type*} [PartialOrder P]

/-- Sum of all strict predecessors in the product order when `P` is a grid. -/
def before (W : P → Submodule K E) (p : P) : Submodule K E :=
  ⨆ q < p, W q

theorem before_le {W : P → Submodule K E} (hm : Monotone W) (p : P) :
    before W p ≤ W p :=
  iSup₂_le fun _ h => hm h.le

/-- Local choices with no compatibility required. -/
structure Complements (W : P → Submodule K E) where
  piece : P → Submodule K E
  disjoint : ∀ p, Disjoint (before W p) (piece p)
  join : ∀ p, before W p ⊔ piece p = W p

variable {W : P → Submodule K E}

theorem complements_exist (hm : Monotone W) : Nonempty (Complements W) := by
  choose X hd hs using fun p =>
    IsModularLattice.exists_disjoint_and_sup_eq (before_le hm p)
  exact ⟨⟨X, hd, hs⟩⟩

theorem Complements.le (C : Complements W) (p : P) : C.piece p ≤ W p :=
  le_sup_right.trans_eq (C.join p)

/-- The local choices generate every down-set fibre by well-founded induction. -/
theorem Complements.generate [WellFoundedLT P] (C : Complements W) (hm : Monotone W)
    (p : P) : (⨆ q ≤ p, C.piece q) = W p := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    apply le_antisymm (iSup₂_le fun q hq => (C.le q).trans (hm hq))
    refine (C.join p).ge.trans (sup_le ?_ (le_iSup₂_of_le p le_rfl le_rfl))
    refine iSup₂_le fun q hq => (ih q hq).ge.trans ?_
    exact iSup₂_le fun r hr => le_iSup₂_of_le r (hr.trans hq.le) le_rfl

/-- An internal direct sum with one fixed family of summands for the whole poset. -/
structure Splitting (W : P → Submodule K E) extends Complements W where
  indep : iSupIndep piece
  span : ∀ p, (⨆ q ≤ p, piece q) = W p

end Poset

section Grid

variable {I J : Type*} [LinearOrder I] [LinearOrder J]
variable {W : I × J → Submodule K E}

/-- The rows earlier than `p` include every column, even columns to its right. -/
def earlierRows (W : I × J → Submodule K E) (p : I × J) : Submodule K E :=
  ⨆ q : {q : I × J // q.1 < p.1}, W q.val

/-- The earlier rows are directed. Meeting them with the current fibre leaves
only contributions from strict predecessors in the product order. -/
theorem earlierRows_inf_le (hm : Monotone W)
    (hi : ∀ p q, W p ⊓ W q = W (p ⊓ q)) (p : I × J) :
    earlierRows W p ⊓ W p ≤ before W p := by
  unfold earlierRows
  cases isEmpty_or_nonempty {q : I × J // q.1 < p.1} with
  | inl h => rw [iSup_of_empty, bot_inf_eq]; exact bot_le
  | inr h =>
    have hd : Directed (· ≤ ·) (fun q : {q : I × J // q.1 < p.1} => W q.val) := by
      intro a b
      exact ⟨⟨a.val ⊔ b.val, max_lt a.property b.property⟩, hm le_sup_left, hm le_sup_right⟩
    intro x hx
    obtain ⟨q, hq⟩ := (Submodule.mem_iSup_of_directed _ hd).mp hx.1
    have hlt : q.val ⊓ p < p :=
      Prod.lt_iff.mpr (.inl ⟨lt_of_le_of_lt inf_le_left q.property, inf_le_right⟩)
    have hx' : x ∈ W q.val ⊓ W p := ⟨hq, hx.2⟩
    rw [hi] at hx'
    exact (show W (q.val ⊓ p) ≤ before W p from le_iSup₂_of_le _ hlt le_rfl) hx'

/-- The modular law cuts the entire lexicographic past down to predecessors. -/
theorem lex_past_le (hm : Monotone W)
    (hi : ∀ p q, W p ⊓ W q = W (p ⊓ q)) (p : I × J) :
    (before W p ⊔ earlierRows W p) ⊓ W p ≤ before W p := by
  rw [sup_inf_assoc_of_le _ (before_le hm p)]
  exact sup_le le_rfl (earlierRows_inf_le hm hi p)

/-- This is independence against the sum of *all* other summands. -/
theorem Complements.independent (C : Complements W) (hm : Monotone W)
    (hi : ∀ p q, W p ⊓ W q = W (p ⊓ q)) : iSupIndep C.piece := by
  rw [iSupIndep_iff_supIndep]
  intro t
  induction t using Finset.induction_on_max_value (toLex : I × J ≃ _) with
  | empty => exact Finset.supIndep_empty _
  | insert p t hp hlex ih =>
    have hle : t.sup C.piece ≤ before W p ⊔ earlierRows W p := by
      apply Finset.sup_le
      intro q hq
      have hlt := lt_of_le_of_ne (hlex q hq) (toLex.injective.ne (ne_of_mem_of_not_mem hq hp))
      apply (C.le q).trans
      rcases Prod.Lex.toLex_lt_toLex.mp hlt with hr | ⟨hr, hc⟩
      · exact le_sup_of_le_right (le_iSup_of_le ⟨q, hr⟩ le_rfl)
      · have hqp : q < p := Prod.lt_iff.mpr (.inr ⟨hr.le, hc⟩)
        exact le_sup_of_le_left (le_iSup₂_of_le q hqp le_rfl)
    apply ih.insert
    rw [disjoint_iff_inf_le]
    have hk : C.piece p ⊓ t.sup C.piece ≤ before W p :=
      (le_inf (inf_le_right.trans hle) (inf_le_left.trans (C.le p))).trans
        (lex_past_le hm hi p)
    exact (C.disjoint p).le_bot.trans' (le_inf hk inf_le_left)

/-- Existence of a simultaneous splitting for every well-founded product of two
chains. Finite grids satisfy the well-foundedness hypothesis automatically. -/
theorem split_grid [WellFoundedLT (I × J)] (hm : Monotone W)
    (hi : ∀ p q, W p ⊓ W q = W (p ⊓ q)) : Nonempty (Splitting W) := by
  obtain ⟨C⟩ := complements_exist hm
  exact ⟨⟨C, C.independent hm hi, C.generate hm⟩⟩

/-- In particular, two arbitrary increasing flags split simultaneously. -/
theorem split_flags [WellFoundedLT (I × J)]
    {A : I → Submodule K E} {B : J → Submodule K E} (hA : Monotone A) (hB : Monotone B) :
    Nonempty (Splitting (fun p : I × J => A p.1 ⊓ B p.2)) := by
  apply split_grid
  · exact fun _ _ h => inf_le_inf (hA h.1) (hB h.2)
  intro p q
  change (A p.1 ⊓ B p.2) ⊓ (A q.1 ⊓ B q.2) = A (p.1 ⊓ q.1) ⊓ B (p.2 ⊓ q.2)
  rw [hA.map_inf, hB.map_inf, inf_inf_inf_comm]

end Grid

#print axioms complements_exist
#print axioms Complements.generate
#print axioms earlierRows_inf_le
#print axioms lex_past_le
#print axioms Complements.independent
#print axioms split_grid
#print axioms split_flags

end TensorTDA.Cubic
