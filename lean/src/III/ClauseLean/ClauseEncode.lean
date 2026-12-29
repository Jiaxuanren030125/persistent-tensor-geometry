import ClauseCounts

/-!
# Explicit rectangular witnesses

One true literal is chosen in each clause. Every matrix entry is zero,
one or negative one. The calculation works over every ring.
-/

namespace PTG.Clause

variable {V C : Type}

/-- A true sign uses its middle slot. The opposite sign uses its literal slot. -/
def pivot (t : V → Bool) (u : V × Bool) : Slot V C :=
  if t u.1 = u.2 then .mid u.1 else .lit u

theorem pivot_injective (t : V → Bool) : Function.Injective (pivot (C := C) t) := by
  rintro ⟨i, s⟩ ⟨j, r⟩
  by_cases hs : t i = s <;> by_cases hr : t j = r <;> simp [pivot, hs, hr]
  intro hij
  subst j
  exact ⟨rfl, hs.symm.trans hr⟩

section Encoding

variable (K : Type*) [Ring K] [DecidableEq V] [LinearOrder C]

/-- The rows of the inverse problem before padding. -/
def encodeA (t : V → Bool) : Matrix (Row V C) (Slot V C) K :=
  Matrix.of fun y x => match y with
  | .zero => match x with
    | .e | .d => 1
    | .lit u => if t u.1 = u.2 then 1 else 0
    | _ => 0
  | .star => match x with
    | .e | .f => 1
    | _ => 0
  | .sign u => if x = pivot t u then 1 else 0
  | .clause c => match x with
    | .d => 1
    | .pre i | .post i => if i = c then 1 else 0
    | _ => 0

/-- The reverse columns, including both strict orders of correction. -/
def encodeB (t : V → Bool) (pick : C → V × Bool) : Matrix (Slot V C) (Row V C) K :=
  Matrix.of fun x y => match y with
  | .zero => match x with
    | .e => 1
    | .f => -1
    | _ => 0
  | .star => match x with
    | .e | .post _ => 1
    | .d => -1
    | _ => 0
  | .sign u => if x = pivot t u then 1 else 0
  | .clause c => match x with
    | .d => 1
    | .lit u => if u = pick c then -1 else 0
    | .pre i => if c < i then -1 else 0
    | .post i => if i < c then -1 else 0
    | _ => 0

theorem encodeA_supported (t : V → Bool) (y : Row V C) (x : Slot V C) :
    encodeA K t y x ≠ 0 → forward y x := by
  cases y <;> cases x <;> simp [encodeA, forward]
  all_goals exact fun h _ => h

theorem encodeB_supported (t : V → Bool) (pick : C → V × Bool)
    {F : C → V × Bool → Prop} (hin : ∀ c, F c (pick c)) (y : Row V C) (x : Slot V C) :
    encodeB K t pick x y ≠ 0 → reverse F y x := by
  cases y with
  | zero => cases x <;> simp [encodeB, reverse]
  | star => cases x <;> simp [encodeB, reverse]
  | sign u =>
    change (if x = pivot t u then (1 : K) else 0) ≠ 0 → _
    by_cases h : x = pivot t u
    · subst x
      unfold pivot
      split <;> simp [reverse]
    · simp [h]
  | clause c =>
    cases x <;> simp [encodeB, reverse]
    · rintro rfl _
      exact hin c
    all_goals exact fun h _ => h

variable [Fintype V] [Fintype C]

/-- A sign row evaluates the reverse column at its unique pivot. -/
theorem sign_row (t : V → Bool) (pick : C → V × Bool) (u : V × Bool) (y : Row V C) :
    (encodeA (C := C) K t * encodeB K t pick) (.sign u) y =
      encodeB K t pick (pivot t u) y := by
  rw [Matrix.mul_apply]
  change (∑ x, (if x = pivot t u then (1 : K) else 0) * encodeB K t pick x y) = _
  simp [ite_mul]

/-- A sign column evaluates the forward row at its unique pivot. -/
theorem sign_column (t : V → Bool) (pick : C → V × Bool) (y : Row V C) (u : V × Bool) :
    (encodeA (C := C) K t * encodeB K t pick) y (.sign u) =
      encodeA K t y (pivot t u) := by
  rw [Matrix.mul_apply]
  change (∑ x, encodeA K t y x * (if x = pivot t u then (1 : K) else 0)) = _
  simp [mul_ite]

/-- The two correction families implement the identity on the entire clause block. -/
theorem clause_block (t : V → Bool) (pick : C → V × Bool) (i c : C) :
    (encodeA (C := C) K t * encodeB K t pick) (.clause i) (.clause c) =
      if i = c then 1 else 0 := by
  rw [Matrix.mul_apply, sum_slot]
  simp only [encodeA, encodeB, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp
  rcases lt_trichotomy i c with h | h | h
  · simp [h, h.ne, not_lt_of_ge h.le]
  · subst c
    simp
  · simp [h, h.ne', not_lt_of_ge h.le]

/-- The full product, including the sign block and every off-diagonal entry. -/
theorem encode_mul (t : V → Bool) (pick : C → V × Bool)
    (ht : ∀ c, t (pick c).1 = (pick c).2) :
    encodeA (C := C) K t * encodeB K t pick = 1 := by
  ext y z
  cases y with
  | zero =>
    cases z with
    | zero => simp [Matrix.mul_apply, sum_slot, encodeA, encodeB]
    | star => simp [Matrix.mul_apply, sum_slot, encodeA, encodeB]
    | sign u =>
      rw [sign_column]
      by_cases hu : t u.1 = u.2 <;> simp [pivot, hu, encodeA]
    | clause c =>
      simp [Matrix.mul_apply, sum_slot, encodeA, encodeB, mul_ite, ht]
  | star =>
    cases z with
    | zero => simp [Matrix.mul_apply, sum_slot, encodeA, encodeB]
    | star => simp [Matrix.mul_apply, sum_slot, encodeA, encodeB]
    | sign u =>
      rw [sign_column]
      unfold pivot
      split <;> simp [encodeA]
    | clause c => simp [Matrix.mul_apply, sum_slot, encodeA, encodeB]
  | sign u =>
    rw [sign_row]
    cases z with
    | zero =>
      unfold pivot
      split <;> simp [encodeB]
    | star =>
      unfold pivot
      split <;> simp [encodeB]
    | sign v =>
      simp [encodeB, Matrix.one_apply, (pivot_injective (C := C) t).eq_iff]
    | clause c =>
      by_cases hu : t u.1 = u.2
      · simp [pivot, hu, encodeB]
      · have hne : u ≠ pick c := fun he => hu (he.symm ▸ ht c)
        simp [pivot, hu, encodeB, hne]
  | clause i =>
    cases z with
    | zero => simp [Matrix.mul_apply, sum_slot, encodeA, encodeB]
    | star => simp [Matrix.mul_apply, sum_slot, encodeA, encodeB]
    | sign u =>
      rw [sign_column]
      unfold pivot
      split <;> simp [encodeA]
    | clause c => simp [clause_block, Matrix.one_apply]

end Encoding

#print axioms pivot_injective
#print axioms encodeA_supported
#print axioms encodeB_supported
#print axioms sign_row
#print axioms sign_column
#print axioms clause_block
#print axioms encode_mul

end PTG.Clause
