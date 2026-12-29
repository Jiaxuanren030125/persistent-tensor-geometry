import ClauseSelection

/-!
# A binary forward matrix for contiguous incidence

The construction changes the unrestricted rows and columns only.
Its variable row has the first pre-slot and last post-slot of a selected
run, the common slot and the true literal. For an unused variable only
the literal is needed. A run boundary is handled by differencing columns.
-/

namespace PTG.Clause.Intervals

open Ternary

variable {V C : Type} [DecidableEq V] [LinearOrder C] (t : V → Bool)
  (pick : C → V × Bool)

/-- A replacement for the final clause row, or for the base row when there are no clauses. -/
def finalRow : Slot V C → ℤ := encodeA ℤ t .zero + Pi.single .f 1

def finalCol (V C : Type) : Slot V C → ℤ
  | .d | .f => 1
  | .e | .post _ => -1
  | _ => 0

/-- The new variable column pairs its literal with each post-slot, minus d. -/
def varCol (i : V) : Slot V C → ℤ :=
  col t pick (.inr (.inr (.inl i))) - finalCol V C

variable [Fintype C]

/-- An occurring variable uses the endpoints of its selected run. -/
def runRow (i : V) : Slot V C → ℤ :=
  Pi.single (.lit (i, t i)) 1 +
    if h : (hits t pick i).Nonempty then
      Pi.single .d 1 + Pi.single (.pre ((hits t pick i).min' h)) 1 +
        Pi.single (.post ((hits t pick i).max' h)) 1
    else 0

def newRow : Outer V C → Slot V C → ℤ
  | .inl y => encodeA ℤ t y
  | .inr (.inl _) =>
      if firstClause C = none then finalRow t else -baseRow V C
  | .inr (.inr (.inl i)) => runRow t pick i
  | .inr (.inr (.inr c)) =>
      if nextClause c = none then finalRow t else auxRow V c

def newCol : Outer V C → Slot V C → ℤ
  | .inl y => col t pick (.inl y)
  | .inr (.inl _) =>
      if firstClause C = none then finalCol V C else finalCol V C - col t pick (base V C)
  | .inr (.inr (.inl i)) => varCol t pick i
  | .inr (.inr (.inr c)) =>
    match nextClause c with
    | none => finalCol V C
    | some j =>
      if pick c = pick j then col t pick (.inr (.inr (.inr c)))
      else col t pick (.inr (.inr (.inr c))) - varCol t pick (pick c).1

def bitRows : Matrix (Outer V C) (Slot V C) ℤ := Matrix.of (newRow t pick)

def signedCols : Matrix (Slot V C) (Outer V C) ℤ := Matrix.of fun x y => newCol t pick y x

variable [Fintype V]

private theorem old_final (r : Row V C) : encodeA ℤ t r ⬝ᵥ finalCol V C = 0 := by
  cases r with
  | sign u =>
    by_cases h : t u.1 = u.2 <;> simp [dotProduct, encodeA, ite_mul, pivot, h, finalCol]
  | _ => simp [dotProduct, sum_slot, encodeA, finalCol]

theorem old_new (ht : ∀ c, t (pick c).1 = (pick c).2) (r : Row V C) (y : Outer V C) :
    encodeA ℤ t r ⬝ᵥ newCol t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (.inl r) y := by
  have hv (i : V) : encodeA ℤ t r ⬝ᵥ varCol t pick i = 0 := by
    simp [varCol, old_dot t pick ht, old_final]
  rcases y with z | ⟨⟩ | i | c
  · exact old_dot t pick ht r (.inl z)
  · rw [newCol]
    split <;> simp [old_final, old_dot t pick ht, base]
  · simp [newCol, hv]
  · rw [newCol]
    cases nextClause c with
    | none => simp [old_final]
    | some j => by_cases h : pick c = pick j <;> simp [old_dot t pick ht, hv, h]

/-- This row pairs exactly with the last clause correction, or with the base
column if there is no clause. -/
theorem final_new (ht : ∀ c, t (pick c).1 = (pick c).2) (y : Outer V C) :
    finalRow t ⬝ᵥ newCol t pick y =
      match y with
      | .inr (.inl _) => if firstClause C = none then 1 else 0
      | .inr (.inr (.inr c)) => if nextClause c = none then 1 else 0
      | _ => 0 := by
  rw [finalRow, add_dotProduct, old_new t pick ht, single_dotProduct, one_mul]
  rcases y with z | ⟨⟩ | i | c
  · cases z with
    | sign u =>
      by_cases h : t u.1 = u.2 <;> simp [newCol, col, encodeB, pivot, h]
    | _ => simp [newCol, col, encodeB]
  · rw [newCol]
    split <;> simp_all [base, col, kernelColumns, finalCol]
  · simp [newCol, varCol, col, kernelColumns, finalCol]
  · rw [newCol]
    cases h : nextClause c with
    | none => simp [finalCol, h]
    | some j =>
        by_cases hh : pick c = pick j <;> simp [h, hh, col, encodeB, varCol, kernelColumns, finalCol]

theorem base_new (ht : ∀ c, t (pick c).1 = (pick c).2) (y : Outer V C) :
    newRow t pick (base V C) ⬝ᵥ newCol t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (base V C) y := by
  rw [base, newRow]
  rcases first_spec C with ⟨hn, he⟩ | ⟨j, hj, _⟩
  · rw [if_pos hn, final_new t pick ht]
    rcases y with z | ⟨⟩ | i | c
    · simp
    · simp [hn]
    · simp
    · exact (he c).elim
  · rw [if_neg (by simp [hj]), neg_dotProduct]
    have hf : baseRow V C ⬝ᵥ finalCol V C = 0 := by simp [baseRow, hj, finalCol]
    have hv (i : V) : baseRow V C ⬝ᵥ varCol t pick i = 0 := by simp [varCol, base_dot, hf]
    rcases y with z | ⟨⟩ | i | c
    · simp [newCol, base_dot]
    · simp [newCol, hj, base, base_dot, hf]
    · simp [newCol, hv]
    · rw [newCol]
      cases nextClause c with
      | none => simp [hf]
      | some k => by_cases hd : pick c = pick k <;> simp [base_dot, hv, hd]

theorem aux_new (ht : ∀ c, t (pick c).1 = (pick c).2) (i : C) (y : Outer V C) :
    newRow t pick (.inr (.inr (.inr i))) ⬝ᵥ newCol t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (.inr (.inr (.inr i))) y := by
  rw [newRow]
  cases hi : nextClause i with
  | none =>
    rw [if_pos rfl, final_new t pick ht]
    rcases y with z | ⟨⟩ | k | c
    · simp
    · obtain ⟨j, h, _⟩ := (first_spec C).resolve_left fun e => e.2 i
      simp [h]
    · simp
    · have he : nextClause c = none ↔ i = c := by
        rw [← hi, next_injective.eq_iff, eq_comm]
      simp [Matrix.one_apply, he]
  | some j =>
    rw [if_neg (by simp)]
    have hf : auxRow V i ⬝ᵥ finalCol V C = 0 := by simp [auxRow, hi, finalCol]
    have hv (k : V) : auxRow V i ⬝ᵥ varCol t pick k = 0 := by simp [varCol, aux_dot, hf]
    rcases y with z | ⟨⟩ | k | c
    · simp [newCol, aux_dot]
    · rw [newCol]
      split <;> simp [hf, aux_dot, base]
    · simp [newCol, hv]
    · rw [newCol]
      cases hc : nextClause c with
      | none =>
        have hne : i ≠ c := fun he => by subst c; simp [hi] at hc
        simp [hf, hne]
      | some k => by_cases hd : pick c = pick k <;> simp [aux_dot, hv, hd]

theorem run_eval (i : V) (w : Slot V C → ℤ) :
    runRow t pick i ⬝ᵥ w =
      w (.lit (i, t i)) +
      if h : (hits t pick i).Nonempty then
        w .d + w (.pre ((hits t pick i).min' h)) + w (.post ((hits t pick i).max' h))
      else 0 := by
  rw [runRow, add_dotProduct]
  split <;> simp

theorem run_old (hr : Runs pick) (i : V) (z : Row V C) :
    runRow t pick i ⬝ᵥ col t pick (.inl z) = 0 := by
  rw [run_eval]
  cases z with
  | zero => split <;> simp [col, encodeB]
  | star => split <;> simp [col, encodeB]
  | sign u =>
    have hn : Slot.lit (C := C) (i, t i) ≠ pivot t u := by
      by_cases hu : t u.1 = u.2
      · simp [pivot, hu]
      · simp [pivot, hu]
        intro he
        subst u
        exact hu rfl
    split <;> by_cases hu : t u.1 = u.2 <;> simp [col, encodeB, hn]
    all_goals simp [pivot, hu]
  | clause c =>
    by_cases h : (hits t pick i).Nonempty
    · rw [dif_pos h]
      have hc := selected_interval t pick hr i h c
      let a := (hits t pick i).min' h
      let b := (hits t pick i).max' h
      have hab : a ≤ b := Finset.min'_le_max' _ h
      change pick c = (i, t i) ↔ a ≤ c ∧ c ≤ b at hc
      change (if (i, t i) = pick c then (-1 : ℤ) else 0) +
        (1 + (if c < a then -1 else 0) + if b < c then -1 else 0) = 0
      rcases lt_or_ge c a with hca | hca
      · have hn : (i, t i) ≠ pick c := fun he => hca.not_ge (hc.mp he.symm).1
        simp [hca, hn, not_lt_of_ge (hca.le.trans hab)]
      rcases lt_or_ge b c with hbc | hbc
      · have hn : (i, t i) ≠ pick c := fun he => hbc.not_ge (hc.mp he.symm).2
        simp [hbc, hn, not_lt_of_ge hca]
      · have he := hc.mpr ⟨hca, hbc⟩
        simp [he, not_lt_of_ge hca, not_lt_of_ge hbc]
    · have hn : (i, t i) ≠ pick c := fun he => h ⟨c, (mem_hits t pick i c).mpr he.symm⟩
      simp [h, col, encodeB, hn]

theorem run_var (i k : V) :
    runRow t pick i ⬝ᵥ varCol t pick k = if i = k then 1 else 0 := by
  rw [run_eval]
  split <;> by_cases he : i = k <;> simp [varCol, col, kernelColumns, finalCol, he]

/-- The last selected clause is the only possible interaction with an old
free clause column. Subtracting a variable column at each boundary removes it. -/
theorem run_cut (ht : ∀ c, t (pick c).1 = (pick c).2) (hr : Runs pick) (i : V)
    {c j : C} (hn : nextClause c = some j) :
    runRow t pick i ⬝ᵥ col t pick (.inr (.inr (.inr c))) =
      if pick c = pick j then 0 else if i = (pick c).1 then 1 else 0 := by
  change runRow t pick i ⬝ᵥ (Pi.single (.post c) 1 - col t pick (.inl (.clause c))) = _
  rw [dotProduct_sub, run_old t pick hr, dotProduct_single, mul_one, sub_zero]
  have he : pick c = (i, t i) ↔ i = (pick c).1 := by
    constructor
    · intro h
      simp [h]
    · intro h
      subst i
      exact Prod.ext rfl (ht c).symm
  by_cases hs : (hits t pick i).Nonempty
  · have hx := run_boundary t pick hr i hs hn
    rw [he] at hx
    rw [runRow, dif_pos hs]
    simp only [Pi.add_apply, Pi.single_apply, reduceCtorEq, if_false, zero_add, Slot.post.injEq]
    simp only [hx]
    by_cases h : pick c = pick j <;> simp [h]
  · have hi : i ≠ (pick c).1 := fun h => hs ⟨c, (mem_hits t pick i c).mpr (he.mpr h)⟩
    simp [runRow, hs, hi]

theorem run_new (ht : ∀ c, t (pick c).1 = (pick c).2) (hr : Runs pick) (i : V)
    (y : Outer V C) :
    runRow t pick i ⬝ᵥ newCol t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (.inr (.inr (.inl i))) y := by
  have hf : runRow t pick i ⬝ᵥ finalCol V C = 0 := by
    rw [run_eval]
    split <;> simp [finalCol]
  have hb : runRow t pick i ⬝ᵥ col t pick (base V C) = 0 := by
    rw [run_eval]
    split <;> simp [col, base, kernelColumns]
  rcases y with z | ⟨⟩ | k | c
  · simp [newCol, run_old t pick hr]
  · rw [newCol]
    split <;> simp [hf, hb]
  · simp [newCol, run_var, Matrix.one_apply]
  · rw [newCol]
    cases hn : nextClause c with
    | none => simp [hf]
    | some j =>
      by_cases hd : pick c = pick j <;> simp [run_cut t pick ht hr i hn, run_var, hd]

theorem forward_mul (ht : ∀ c, t (pick c).1 = (pick c).2) (hr : Runs pick) :
    bitRows t pick * signedCols t pick = 1 := by
  ext r y
  change newRow t pick r ⬝ᵥ newCol t pick y = _
  rcases r with z | ⟨⟩ | i | c
  · exact old_new t pick ht z y
  · exact base_new t pick ht y
  · exact run_new t pick ht hr i y
  · exact aux_new t pick ht c y

theorem forward_solves {F : C → V × Bool → Prop} (hin : ∀ c, F c (pick c))
    (ht : ∀ c, t (pick c).1 = (pick c).2) (hr : Runs pick) :
    Solves F (bitRows t pick) (signedCols t pick) := by
  have hm := forward_mul t pick ht hr
  refine ⟨hm, (Matrix.mul_eq_one_comm_of_card_eq _ _ ℤ (square_card V C)).mpr hm, ?_, ?_⟩
  · rintro (z | j) x ha
    · exact encodeA_supported ℤ t z x ha
    · trivial
  · rintro (z | j) x hb
    · exact encodeB_supported ℤ t pick hin z x hb
    · trivial

#print axioms old_new
#print axioms final_new
#print axioms base_new
#print axioms aux_new
#print axioms run_eval
#print axioms run_old
#print axioms run_var
#print axioms run_cut
#print axioms run_new
#print axioms forward_mul
#print axioms forward_solves

end PTG.Clause.Intervals
