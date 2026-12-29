import ClauseBinary

/-!
# Sharp coefficient restrictions

Each mask forces a zero entry, so any matrix using at most two values
has at most one nonzero scalar. The two special rows rule this out on
both sides together unless one plus one vanishes.
-/

namespace PTG.Clause.Ternary

/-- Each matrix may choose its own two values. They need not differ. -/
def TwoValues {R : Type*} {X Y : Type} (A : Matrix X Y R) : Prop :=
  ∃ a b : R, ∀ x y, A x y = a ∨ A x y = b

theorem Binary.twoValues {R : Type*} [Zero R] [One R] {X Y : Type}
    {A : Matrix X Y R} (h : Binary A) : TwoValues A := ⟨0, 1, h⟩

theorem Signed.binary {R : Type*} [Ring R] {X Y : Type}
    {A : Matrix X Y R} (h : Signed A) (h₂ : (1 : R) + 1 = 0) : Binary A := by
  have hn : -(1 : R) = 1 := neg_eq_of_add_eq_zero_left h₂
  intro i j
  rcases h i j with hz | ho | hm
  · exact Or.inl hz
  · exact Or.inr ho
  · exact Or.inr (hm.trans hn)

private theorem TwoValues.single {R : Type*} [Zero R] {X Y : Type}
    {A : Matrix X Y R} (h : TwoValues A) {x : X} {y : Y} (hz : A x y = 0) :
    ∃ a : R, ∀ i j, A i j = 0 ∨ A i j = a := by
  obtain ⟨a, b, hab⟩ := h
  rcases hab x y with ha | hb
  · exact ⟨b, fun i j => (hab i j).imp_left fun h' => h'.trans (ha.symm.trans hz)⟩
  · exact ⟨a, fun i j => (hab i j).symm.imp_left fun h' => h'.trans (hb.symm.trans hz)⟩

variable {V C : Type} [DecidableEq V] [Fintype V] [LinearOrder C] [Fintype C]
  {F : C → V × Bool → Prop}

section Necessary

variable {R : Type*} [Semiring R]
  {A : Matrix (Outer V C) (Slot V C) R} {B : Matrix (Slot V C) (Outer V C) R}

/-- Restrict a product entry to any set containing all allowed terms. -/
private theorem restrict_terms (h : Solves F A B) (i j : Row V C) (s : Finset (Slot V C))
    (hs : ∀ x, forward i x → reverse F j x → x ∈ s) :
    ∑ x ∈ s, A (.inl i) x * B x (.inl j) =
      (1 : Matrix (Outer V C) (Outer V C) R) (.inl i) (.inl j) := by
  rw [← h.1, Matrix.mul_apply]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  by_contra hp
  exact hx (hs x (h.2.2.1 _ _ (left_ne_zero_of_mul hp))
    (h.2.2.2 _ _ (right_ne_zero_of_mul hp)))

/-- The complete set of terms needed for the obstruction. -/
theorem special_entries (h : Solves F A B) :
    A (.inl .zero) .e * B .e (.inl .zero) = 1 ∧
    A (.inl .star) .e * B .e (.inl .star) = 1 ∧
    A (.inl .zero) .e * B .e (.inl .star) + A (.inl .zero) .d * B .d (.inl .star) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h₀ := restrict_terms h .zero .zero {.e} (by
      intro x
      cases x <;> simp [forward, reverse])
    simpa using h₀
  · have h₁ := restrict_terms h .star .star {.e} (by
      intro x
      cases x <;> simp [forward, reverse])
    simpa using h₁
  · have h₂ := restrict_terms h .zero .star {.e, .d} (by
      intro x
      cases x <;> simp [forward, reverse])
    simpa using h₂

/-- No choice of two scalar values per matrix helps outside characteristic two.
The two sets of values may be different. -/
theorem two_values_force_two [Nontrivial R] (h : Solves F A B)
    (ha : TwoValues A) (hb : TwoValues B) : (1 : R) + 1 = 0 := by
  have haf : A (.inl .zero) .f = 0 := by
    by_contra hn
    exact h.2.2.1 _ _ hn
  have hbd : B .d (.inl .zero) = 0 := by
    by_contra hn
    exact h.2.2.2 _ _ hn
  obtain ⟨a, ha'⟩ := ha.single haf
  obtain ⟨b, hb'⟩ := hb.single hbd
  obtain ⟨h₀, h₁, h₂⟩ := special_entries h
  have ha₀ := (ha' _ _).resolve_left (left_ne_zero_of_mul_eq_one h₀)
  have hb₀ := (hb' _ _).resolve_left (right_ne_zero_of_mul_eq_one h₀)
  have hb₁ := (hb' _ _).resolve_left (right_ne_zero_of_mul_eq_one h₁)
  rw [ha₀, hb₀] at h₀
  rw [ha₀, hb₁, h₀] at h₂
  rcases ha' (.inl .zero) .d with hz | he
  · rw [hz, zero_mul, add_zero] at h₂
    exact (one_ne_zero h₂).elim
  rcases hb' .d (.inl .star) with hz | he'
  · rw [hz, mul_zero, add_zero] at h₂
    exact (one_ne_zero h₂).elim
  rwa [he, he', h₀] at h₂

end Necessary

variable (R : Type*) [CommRing R] [Nontrivial R] (F : C → V × Bool → Prop)

/-- Exact characterization with binary entries on both sides. -/
theorem binary_pair_iff :
    (∃ A : Matrix (Outer V C) (Slot V C) R, ∃ B : Matrix (Slot V C) (Outer V C) R,
      Solves F A B ∧ Binary A ∧ Binary B) ↔ Satisfiable F ∧ (1 : R) + 1 = 0 := by
  constructor
  · rintro ⟨A, B, h, ha, hb⟩
    exact ⟨(commRing_iff R F).mp ⟨A, B, h⟩, two_values_force_two h ha.twoValues hb.twoValues⟩
  · rintro ⟨hs, h₂⟩
    obtain ⟨A, B, h, ha, hb⟩ := (signed_binary_iff F R).mpr hs
    exact ⟨A, B, h, ha.binary h₂, hb⟩

/-- Arbitrary two-value sets on both sides have the same characterization. -/
theorem two_values_iff :
    (∃ A : Matrix (Outer V C) (Slot V C) R, ∃ B : Matrix (Slot V C) (Outer V C) R,
      Solves F A B ∧ TwoValues A ∧ TwoValues B) ↔ Satisfiable F ∧ (1 : R) + 1 = 0 := by
  constructor
  · rintro ⟨A, B, h, ha, hb⟩
    exact ⟨(commRing_iff R F).mp ⟨A, B, h⟩, two_values_force_two h ha hb⟩
  · intro h
    obtain ⟨A, B, sol, ha, hb⟩ := (binary_pair_iff R F).mpr h
    exact ⟨A, B, sol, ha.twoValues, hb.twoValues⟩

#print axioms Binary.twoValues
#print axioms Signed.binary
#print axioms special_entries
#print axioms two_values_force_two
#print axioms binary_pair_iff
#print axioms two_values_iff

end PTG.Clause.Ternary
