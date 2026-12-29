import ClauseForward

/-!
# Choosing the binary direction in a contiguous instance

Either of the two orientations is available over the integers for a
contiguous incidence. The two integral certificates may be different.
-/

namespace PTG.Clause.Intervals

open Ternary

variable {V C : Type} [DecidableEq V] [LinearOrder C]
  (t : V → Bool) (pick : C → V × Bool)

private def IsBit (z : ℤ) := z = 0 ∨ z = 1

private theorem old_bit (y : Row V C) (x : Slot V C) : IsBit (encodeA ℤ t y x) := by
  cases y <;> cases x <;> simp [encodeA, IsBit]
  all_goals exact (Classical.em _).symm

private theorem final_bit (x : Slot V C) : IsBit (finalRow t x) := by
  cases x <;> simp [finalRow, encodeA, IsBit]
  exact (Classical.em _).symm

omit [DecidableEq V] [LinearOrder C] in
private theorem small_final (x : Slot V C) : Ternary.Small (finalCol V C x) := by
  cases x <;> simp [finalCol, Ternary.Small]

private theorem small_varCol (i : V) (x : Slot V C) : Ternary.Small (varCol t pick i x) := by
  cases x <;> simp [varCol, col, kernelColumns, finalCol, Ternary.Small]
  all_goals split <;> simp_all

private theorem small_cut (ht : ∀ c, t (pick c).1 = (pick c).2)
    (c : C) (x : Slot V C) :
    Ternary.Small ((col t pick (.inr (.inr (.inr c))) - varCol t pick (pick c).1) x) := by
  have he : ((pick c).1, t (pick c).1) = pick c := Prod.ext rfl (ht c)
  cases x <;> simp [col, varCol, encodeB, kernelColumns, finalCol, he, Pi.single_apply, Ternary.Small]
  all_goals split_ifs <;> simp_all

variable [Fintype C]

theorem binary_forward : Binary (bitRows t pick) := by
  intro y x
  change IsBit (newRow t pick y x)
  rcases y with z | ⟨⟩ | i | c
  · exact old_bit t z x
  · rw [newRow]
    cases h : firstClause C with
    | none => exact final_bit t x
    | some j =>
      cases x <;> simp [baseRow, h, Pi.single_apply, IsBit]
      all_goals exact (Classical.em _).symm
  · rw [newRow, runRow]
    by_cases h : (hits t pick i).Nonempty
    · rw [dif_pos h]
      cases x <;> simp [Pi.single_apply, IsBit]
      all_goals exact (Classical.em _).symm
    · rw [dif_neg h]
      cases x <;> simp [Pi.single_apply, IsBit]
      all_goals exact (Classical.em _).symm
  · rw [newRow]
    cases h : nextClause c with
    | none => exact final_bit t x
    | some j =>
      cases x <;> simp [auxRow, h, Pi.single_apply, IsBit]
      all_goals exact (Classical.em _).symm

theorem signed_reverse (ht : ∀ c, t (pick c).1 = (pick c).2) :
    Signed (signedCols t pick) := by
  intro x y
  change Ternary.Small (newCol t pick y x)
  rcases y with z | ⟨⟩ | i | c
  · exact signed_right t pick x (.inl z)
  · rw [newCol]
    split
    · exact small_final x
    · cases x <;> simp [col, base, kernelColumns, finalCol, Ternary.Small]
  · exact small_varCol t pick i x
  · rw [newCol]
    cases nextClause c with
    | none => exact small_final x
    | some j =>
      by_cases he : pick c = pick j
      · simp only [he, if_true]
        exact signed_right t pick x (.inr (.inr (.inr c)))
      · simp only [he, if_false]
        exact small_cut t pick ht c x

variable [Fintype V] {F : C → V × Bool → Prop}

/-- One integral pair with a binary forward matrix, retained under every specialization. -/
theorem simultaneous_forward_iff (hf : Contiguous F) : Satisfiable F ↔
    ∃ A : Matrix (Outer V C) (Slot V C) ℤ, ∃ B : Matrix (Slot V C) (Outer V C) ℤ,
      Solves F A B ∧ Binary A ∧ Signed B ∧
      ∀ (R : Type*) [Ring R],
        Solves F (A.map (Int.castRingHom R)) (B.map (Int.castRingHom R)) ∧
        Binary (A.map (Int.castRingHom R)) ∧ Signed (B.map (Int.castRingHom R)) := by
  constructor
  · rintro ⟨a, ht⟩
    obtain ⟨p, hin, htrue, hr⟩ := select_runs hf a ht
    have h := forward_solves a p hin htrue hr
    have ha := binary_forward a p
    have hb := signed_reverse a p htrue
    exact ⟨_, _, h, ha, hb, fun R _ => ⟨h.map _, ha.map _, hb.map _⟩⟩
  · rintro ⟨A, B, h, _, _, _⟩
    exact domain_decode (R := ℤ) ⟨A, B, h⟩

/-- Complete choice of orientation over each nontrivial commutative ring. -/
theorem orientation_iff (R : Type*) [CommRing R] [Nontrivial R] (hf : Contiguous F) :
    Satisfiable F ↔
      (∃ A : Matrix (Outer V C) (Slot V C) R, ∃ B : Matrix (Slot V C) (Outer V C) R,
        Solves F A B ∧ Binary A ∧ Signed B) ∧
      (∃ A : Matrix (Outer V C) (Slot V C) R, ∃ B : Matrix (Slot V C) (Outer V C) R,
        Solves F A B ∧ Signed A ∧ Binary B) := by
  constructor
  · intro hs
    obtain ⟨A, B, _, _, _, h⟩ := (simultaneous_forward_iff hf).mp hs
    exact ⟨⟨_, _, h R⟩, (signed_binary_iff F R).mpr hs⟩
  · exact fun h => (signed_binary_iff F R).mp h.2

/-- Same equivalence phrased directly with the unrestricted field problem. -/
theorem inverse_orientation_iff (K : Type*) [Field K] (hf : Contiguous F) :
    InversePair K lower (upper F) ↔
      (∃ A : Matrix (Outer V C) (Slot V C) K, ∃ B : Matrix (Slot V C) (Outer V C) K,
        Solves F A B ∧ Binary A ∧ Signed B) ∧
      (∃ A : Matrix (Outer V C) (Slot V C) K, ∃ B : Matrix (Slot V C) (Outer V C) K,
        Solves F A B ∧ Signed A ∧ Binary B) :=
  (inversePair_iff K F).trans (orientation_iff K hf)

#print axioms binary_forward
#print axioms signed_reverse
#print axioms simultaneous_forward_iff
#print axioms orientation_iff
#print axioms inverse_orientation_iff

end PTG.Clause.Intervals
