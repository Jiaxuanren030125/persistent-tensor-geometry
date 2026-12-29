import GridFree
import Mathlib.Order.Atoms

/-!
# Checking only the adjacent squares

Zero outside the lower edge is automatic since the strict-predecessor
sum of an initial vertex is zero. The hypotheses in this file need only
refer to actual cover relations inside the finite chains.
-/

namespace TensorTDA.Cubic

variable {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [LinearOrder I] [LinearOrder J] {W : I × J → Submodule K E}

def ExactSquares (W : I × J → Submodule K E) : Prop :=
  ∀ {i i' : I} {j j' : J}, i ⋖ i' → j ⋖ j' → W (i, j') ⊓ W (i', j) = W (i, j)

namespace ExactSquares

theorem strip [Finite J] (hs : ExactSquares W) (hm : Monotone W) {i i' : I} (hi : i ⋖ i')
    {j j' : J} (hj : j ≤ j') : W (i, j') ⊓ W (i', j) ≤ W (i, j) := by
  induction j' using WellFoundedLT.induction with
  | ind b ih =>
    rcases hj.eq_or_lt with rfl | hj
    · exact inf_le_left
    obtain ⟨k, hk, hkb⟩ := exists_le_covBy_of_lt hj
    have hle : W (i, b) ⊓ W (i', j) ≤ W (i, k) := by
      rw [← hs hi hkb]
      exact inf_le_inf_left _ (hm (Prod.mk_le_mk.mpr ⟨le_rfl, hk⟩))
    exact (le_inf hle inf_le_right).trans (ih k hkb.lt hk)

variable [Finite I] [Finite J]

theorem rectangle (hs : ExactSquares W) (hm : Monotone W)
    {i i' : I} (hi : i ≤ i') {j j' : J} (hj : j ≤ j') :
    W (i, j') ⊓ W (i', j) ≤ W (i, j) := by
  induction i' using WellFoundedLT.induction with
  | ind a ih =>
    rcases hi.eq_or_lt with rfl | hi
    · exact inf_le_right
    obtain ⟨k, hk, hka⟩ := exists_le_covBy_of_lt hi
    have hle : W (i, j') ⊓ W (a, j) ≤ W (k, j) :=
      (inf_le_inf_right _ (hm (Prod.mk_le_mk.mpr ⟨hk, le_rfl⟩))).trans (hs.strip hm hka hj)
    exact (le_inf inf_le_left hle).trans (ih k hka.lt hk)

theorem meet (hs : ExactSquares W) (hm : Monotone W) (p q : I × J) :
    W p ⊓ W q = W (p ⊓ q) := by
  apply le_antisymm _ (le_inf (hm inf_le_left) (hm inf_le_right))
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  change W (i, j) ⊓ W (i', j') ≤ W (i ⊓ i', j ⊓ j')
  rcases le_total i i' with hi | hi <;> rcases le_total j j' with hj | hj
  · rw [inf_eq_left.mpr hi, inf_eq_left.mpr hj]
    exact inf_le_left
  · rw [inf_eq_left.mpr hi, inf_eq_right.mpr hj]
    exact hs.rectangle hm hi hj
  · rw [inf_eq_right.mpr hi, inf_eq_left.mpr hj, inf_comm (W (i, j))]
    exact hs.rectangle hm hi hj
  · rw [inf_eq_right.mpr hi, inf_eq_right.mpr hj]
    exact inf_le_right

theorem split (hs : ExactSquares W) (hm : Monotone W) :
    Nonempty (Splitting W) :=
  split_grid hm (hs.meet hm)

end ExactSquares

/-- Local adjacent meets suffice for a simultaneous splitting with the
exact dimension count. -/
theorem two_free_coordinates [Fintype I] [Fintype J] [OrderTop I] [OrderTop J]
    [FiniteDimensional K E] (hm : Monotone W) (hs : ExactSquares W) :
    ∃ S : Splitting W, ∑ p, Module.finrank K (S.piece p) = Module.finrank K (W ⊤) := by
  obtain ⟨S⟩ := hs.split hm
  exact ⟨S, S.total_count⟩

#print axioms ExactSquares.strip
#print axioms ExactSquares.rectangle
#print axioms ExactSquares.meet
#print axioms ExactSquares.split
#print axioms two_free_coordinates

end TensorTDA.Cubic
