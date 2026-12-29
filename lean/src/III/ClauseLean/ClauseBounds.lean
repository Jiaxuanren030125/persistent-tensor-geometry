import ClauseTernary

/-!
# Coefficient bounds for the common integral certificate

The unrestricted variable row contains a sum. At a pre-slot it is a
difference of two indicators. At the three special slots only the last
clause contributes. Hence even that row has entries in {0, 1, -1}.
-/

namespace PTG.Clause.Ternary

variable {V C : Type} [LinearOrder C] [DecidableEq V]

/-- Signed Boolean entries of a matrix over any ring. -/
def Signed {R : Type*} [Ring R] {X Y : Type} (A : Matrix X Y R) : Prop :=
  ∀ x y, A x y = 0 ∨ A x y = 1 ∨ A x y = -1

/-- This condition on an integer also controls every specialization. -/
def Small (z : ℤ) : Prop := z = 0 ∨ z = 1 ∨ z = -1

private theorem small_a (t : V → Bool) (y : Row V C) (x : Slot V C) :
    Small (encodeA ℤ t y x) := by
  cases y <;> cases x <;> simp [encodeA, Small]
  all_goals split <;> simp_all

private theorem small_b (t : V → Bool) (pick : C → V × Bool) (y : Row V C) (x : Slot V C) :
    Small (encodeB ℤ t pick x y) := by
  cases y <;> cases x <;> simp [encodeB, Small]
  all_goals split <;> simp_all

private theorem small_kernel (t : V → Bool) (j : Extra V C) (x : Slot V C) :
    Small (kernelColumns ℤ t x j) := by
  rcases j with ⟨⟩ | i | c <;> cases x <;> simp [kernelColumns, Small]
  all_goals split <;> simp_all

variable [Fintype C]

private theorem small_base (x : Slot V C) : Small (baseRow V C x) := by
  cases h : firstClause C <;> cases x <;> simp [baseRow, h, Pi.single_apply, Small]
  all_goals split <;> simp_all

private theorem small_aux (i : C) (x : Slot V C) : Small (auxRow V i x) := by
  cases h : nextClause i <;> cases x <;> simp [auxRow, h, Pi.single_apply, Small]
  all_goals split <;> simp_all

/-- The correction at a pre-slot telescopes even when a literal was selected repeatedly. -/
theorem difference (t : V → Bool) (c : C) (x : Slot V C) :
    (encodeA ℤ t (.clause c) - auxRow V c) x =
    match x with
    | .e | .f | .d => if nextClause c = none then 1 else 0
    | .pre i => (if c = i then 1 else 0) - (if nextClause c = some i then 1 else 0)
    | _ => 0 := by
  cases h : nextClause c <;> cases x <;> simp [encodeA, auxRow, h, Pi.single_apply, eq_comm]

theorem single_predecessor (s : Finset C) (p : Option C) :
    let z := ∑ c ∈ s, if nextClause c = p then (1 : ℤ) else 0
    z = 0 ∨ z = 1 := by
  by_cases h : ∃ c ∈ s, nextClause c = p
  · obtain ⟨c, hc, rfl⟩ := h
    right
    simp [next_injective.eq_iff, hc]
  · left
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (fun he => h ⟨i, hi, he⟩)]

theorem small_var (t : V → Bool) (pick : C → V × Bool) (i : V) (x : Slot V C) :
    Small (varRow t pick i x) := by
  let s := Finset.univ.filter (fun c => pick c = (i, t i))
  have h := single_predecessor s none
  rw [varRow, Pi.add_apply, Finset.sum_apply]
  simp only [difference]
  cases x with
  | e | f | d =>
    simp only [Pi.single_apply, reduceCtorEq, if_false, zero_add]
    exact h.imp_right Or.inl
  | mid j | post j => simp [Small]
  | lit u =>
    simp [Pi.single_apply, Small]
    split <;> simp_all
  | pre j =>
    simp only [Pi.single_apply, reduceCtorEq, if_false, zero_add, Finset.sum_sub_distrib]
    have hj := single_predecessor s (some j)
    change Small ((∑ c ∈ s, if c = j then (1 : ℤ) else 0) -
      ∑ c ∈ s, if nextClause c = some j then 1 else 0)
    rw [Finset.sum_ite_eq']
    rcases hj with hz | hz <;> rw [hz] <;> split <;> simp [Small]

omit [Fintype C] in
theorem signed_right (t : V → Bool) (pick : C → V × Bool) : Signed (right t pick) := by
  intro x y
  change Small (col t pick y x)
  rcases y with r | ⟨⟩ | i | c
  · exact small_b t pick r x
  · exact small_kernel t (.inl ()) x
  · exact small_kernel t (.inr (.inl i)) x
  · by_cases h : x = .post c
    · subst x
      simp [col, encodeB, Small]
    · simp only [col, Pi.sub_apply, Pi.single_eq_of_ne h, zero_sub]
      rcases small_b t pick (.clause c) x with he | he | he <;> rw [he] <;> simp [Small]

theorem signed_left (t : V → Bool) (pick : C → V × Bool) : Signed (left t pick) := by
  intro y x
  change Small (row t pick y x)
  rcases y with r | ⟨⟩ | i | c
  · exact small_a t r x
  · exact small_base x
  · exact small_var t pick i x
  · exact small_aux c x

theorem Signed.map {R S : Type*} [Ring R] [Ring S] {X Y : Type}
    {A : Matrix X Y R} (h : Signed A) (f : R →+* S) : Signed (A.map f) := by
  intro x y
  rcases h x y with hz | hz | hz <;> simp [hz]

variable [Fintype V] (F : C → V × Bool → Prop)

/-- Two integral inverse matrices, with ternary coefficients on both sides,
are equivalent to a satisfying assignment. -/
theorem ternary_iff : Satisfiable F ↔
    ∃ A : Matrix (Outer V C) (Slot V C) ℤ, ∃ B : Matrix (Slot V C) (Outer V C) ℤ,
      Solves F A B ∧ Signed A ∧ Signed B := by
  constructor
  · rintro ⟨t, ht⟩
    choose pick hin htrue using ht
    exact ⟨_, _, solves t pick hin htrue, signed_left t pick, signed_right t pick⟩
  · rintro ⟨A, B, h, _, _⟩
    exact domain_decode (R := ℤ) ⟨A, B, h⟩

/-- Use a single integral pair, chosen before the coefficient ring. -/
theorem simultaneous_iff : Satisfiable F ↔
    ∃ A : Matrix (Outer V C) (Slot V C) ℤ, ∃ B : Matrix (Slot V C) (Outer V C) ℤ,
      Solves F A B ∧ Signed A ∧ Signed B ∧
      ∀ (R : Type*) [Ring R],
        Solves F (A.map (Int.castRingHom R)) (B.map (Int.castRingHom R)) ∧
        Signed (A.map (Int.castRingHom R)) ∧ Signed (B.map (Int.castRingHom R)) := by
  rw [ternary_iff]
  constructor
  · rintro ⟨A, B, h, ha, hb⟩
    exact ⟨A, B, h, ha, hb, fun R _ => ⟨h.map _, ha.map _, hb.map _⟩⟩
  · rintro ⟨A, B, h, ha, hb, _⟩
    exact ⟨A, B, h, ha, hb⟩

/-- Restricting both solutions to signed entries leaves field feasibility unchanged. -/
theorem signed_inversePair_iff (K : Type*) [Field K] : InversePair K lower (upper F) ↔
    ∃ A : Matrix (Outer V C) (Slot V C) K, ∃ B : Matrix (Slot V C) (Outer V C) K,
      Solves F A B ∧ Signed A ∧ Signed B := by
  constructor
  · intro h
    obtain ⟨A, B, _, _, _, hs⟩ := (simultaneous_iff F).mp ((inversePair_iff K F).mp h)
    exact ⟨_, _, hs K⟩
  · rintro ⟨A, B, h, _, _⟩
    exact ⟨A, B, h⟩

#print axioms difference
#print axioms single_predecessor
#print axioms small_var
#print axioms signed_right
#print axioms signed_left
#print axioms Signed.map
#print axioms ternary_iff
#print axioms simultaneous_iff
#print axioms signed_inversePair_iff

end PTG.Clause.Ternary
