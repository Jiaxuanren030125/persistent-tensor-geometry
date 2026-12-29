import ClauseBounds

/-!
# A binary reverse matrix and a signed forward matrix

Subtract the distinguished free column from each free variable column.
Replace the distinguished free row by row zero plus the unit row at f.
After a fixed change of signs on each side, the entire reverse matrix
has entries zero and one. The forward matrix still has signed entries.
-/

namespace PTG.Clause.Ternary

open Matrix

/-- A matrix with entries zero and one. -/
def Binary {R : Type*} [Zero R] [One R] {X Y : Type} (A : Matrix X Y R) : Prop :=
  ∀ x y, A x y = 0 ∨ A x y = 1

theorem Binary.map {R S : Type*} [Semiring R] [Semiring S] {X Y : Type}
    {A : Matrix X Y R} (h : Binary A) (f : R →+* S) : Binary (A.map f) := by
  intro x y
  rcases h x y with hz | hz <;> simp [hz]

variable {V C : Type}

/-- The distinguished free outer label. -/
def base (V C : Type) : Outer V C := .inr (.inl ())

/-- Invert the signs of the f and d axes. -/
def innerSign : Slot V C → ℤ
  | .f | .d => -1
  | _ => 1

/-- Invert the signs of the old clause axes and the distinguished free axis. -/
def outerSign : Outer V C → ℤ
  | .inl (.clause _) | .inr (.inl _) => -1
  | _ => 1

private theorem inner_sq (x : Slot V C) : innerSign x * innerSign x = 1 := by
  cases x <;> simp [innerSign]

private theorem outer_sq (y : Outer V C) : outerSign y * outerSign y = 1 := by
  rcases y with r | u | i | c
  · cases r <;> simp [outerSign]
  all_goals simp [outerSign]

variable [DecidableEq V] [LinearOrder C] (t : V → Bool) (pick : C → V × Bool)

def exchangeCol : Outer V C → Slot V C → ℤ
  | .inl y => col t pick (.inl y)
  | .inr (.inl u) => col t pick (.inr (.inl u))
  | .inr (.inr (.inl i)) =>
    col t pick (.inr (.inr (.inl i))) - col t pick (base V C)
  | .inr (.inr (.inr c)) => col t pick (.inr (.inr (.inr c)))

/-- The reverse matrix after the free-column change and diagonal rescaling. -/
def bitRight : Matrix (Slot V C) (Outer V C) ℤ :=
  Matrix.of fun x y => innerSign x * outerSign y * exchangeCol t pick y x

private def Bit (z : ℤ) := z = 0 ∨ z = 1

theorem binary_right : Binary (bitRight t pick) := by
  intro x y
  change Bit (innerSign x * outerSign y * exchangeCol t pick y x)
  rcases y with r | ⟨⟩ | i | c
  · cases r with
    | sign u =>
      by_cases hx : x = pivot t u
      · subst x
        by_cases h : t u.1 = u.2 <;>
          simp [exchangeCol, col, encodeB, innerSign, outerSign, pivot, h, Bit]
      · simp [exchangeCol, col, encodeB, outerSign, hx, Bit]
    | zero => cases x <;> simp [exchangeCol, col, encodeB, outerSign, innerSign, Bit]
    | star => cases x <;> simp [exchangeCol, col, encodeB, outerSign, innerSign, Bit]
    | clause c =>
      cases x <;> simp [exchangeCol, col, encodeB, outerSign, innerSign, Bit]
      all_goals first | exact (Classical.em _).symm | exact le_or_gt _ _
  · cases x <;> simp [exchangeCol, col, kernelColumns, outerSign, innerSign, Bit]
  · cases x <;> simp [exchangeCol, col, kernelColumns, base, outerSign, innerSign, Bit]
    exact (Classical.em _).symm
  · cases x <;> simp [exchangeCol, col, encodeB, outerSign, innerSign, Pi.single_apply, Bit]
    all_goals split_ifs <;> simp_all

variable [Fintype C]

def exchangeRow (y : Outer V C) : Slot V C → ℤ :=
  if y = base V C then encodeA ℤ t .zero + Pi.single .f 1 else row t pick y

/-- The forward matrix after the free-row change and diagonal rescaling. -/
def bitLeft : Matrix (Outer V C) (Slot V C) ℤ :=
  Matrix.of fun y x => outerSign y * innerSign x * exchangeRow t pick y x

private theorem small_mul {a b : ℤ} (h : Small a) (k : Small b) : Small (a * b) := by
  rcases h with h | h | h <;> rcases k with k | k | k <;> simp [Small, h, k]

theorem signed_bitLeft : Signed (bitLeft t pick) := by
  intro y x
  have hs : Small (outerSign y) := by
    rcases y with r | u | i | c
    · cases r <;> simp [Small, outerSign]
    all_goals simp [Small, outerSign]
  have ht : Small (innerSign x) := by cases x <;> simp [Small, innerSign]
  apply small_mul (small_mul hs ht)
  rw [exchangeRow]
  split
  · cases x <;> simp [encodeA, Small]
    all_goals split <;> simp_all
  · exact signed_left t pick y x

variable [Fintype V]

theorem exchange_dot (ht : ∀ c, t (pick c).1 = (pick c).2) (r y : Outer V C) :
    exchangeRow t pick r ⬝ᵥ exchangeCol t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) r y := by
  have hp (j : Outer V C) : row t pick r ⬝ᵥ col t pick j =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) r j :=
    congrArg (fun M : Matrix (Outer V C) (Outer V C) ℤ => M r j) (mul_left t pick ht)
  rw [exchangeRow]
  split
  · next h =>
      subst r
      rcases y with z | ⟨⟩ | i | c
      · rw [exchangeCol, add_dotProduct, old_dot t pick ht, single_dotProduct]
        cases z with
        | sign u =>
          by_cases hu : t u.1 = u.2 <;> simp [base, col, encodeB, pivot, hu]
        | _ => simp [base, col, encodeB]
      · rw [exchangeCol, add_dotProduct, old_dot t pick ht, single_dotProduct]
        simp [base, col, kernelColumns, Matrix.one_apply]
      · rw [exchangeCol, dotProduct_sub, add_dotProduct, add_dotProduct,
          old_dot t pick ht, old_dot t pick ht, single_dotProduct, single_dotProduct]
        simp [base, col, kernelColumns]
      · rw [exchangeCol, add_dotProduct, old_dot t pick ht, single_dotProduct]
        simp [base, col, encodeB]
  · next h =>
      rcases y with z | u | i | c
      · exact hp (.inl z)
      · exact hp (.inr (.inl u))
      · rw [exchangeCol, dotProduct_sub, hp, hp, Matrix.one_apply_ne h, sub_zero]
      · exact hp (.inr (.inr (.inr c)))

/-- The paired diagonal signs cancel in the product. -/
theorem bit_mul (ht : ∀ c, t (pick c).1 = (pick c).2) :
    bitLeft t pick * bitRight t pick = 1 := by
  ext r y
  calc
    _ = outerSign r * outerSign y *
        (exchangeRow t pick r ⬝ᵥ exchangeCol t pick y) := by
      rw [Matrix.mul_apply, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [bitLeft, bitRight, Matrix.of_apply]
      calc
        _ = innerSign x * innerSign x * (outerSign r * outerSign y *
            (exchangeRow t pick r x * exchangeCol t pick y x)) := by ac_rfl
        _ = _ := by rw [inner_sq, one_mul]
    _ = _ := by
      rw [exchange_dot t pick ht]
      by_cases h : r = y
      · subst y
        rw [outer_sq, one_mul]
      · rw [Matrix.one_apply_ne h, mul_zero]

theorem bit_solves {F : C → V × Bool → Prop} (hin : ∀ c, F c (pick c))
    (ht : ∀ c, t (pick c).1 = (pick c).2) :
    Solves F (bitLeft t pick) (bitRight t pick) := by
  have h := bit_mul t pick ht
  refine ⟨h, (Matrix.mul_eq_one_comm_of_card_eq _ _ ℤ (square_card V C)).mpr h, ?_, ?_⟩
  · rintro (y | j) x ha
    · apply encodeA_supported ℤ t y x
      intro hz
      exact ha (by simp [bitLeft, exchangeRow, row, base, hz])
    · trivial
  · rintro (y | j) x hb
    · apply encodeB_supported ℤ t pick hin y x
      intro hz
      exact hb (by simp [bitRight, exchangeCol, col, hz])
    · trivial

variable (F : C → V × Bool → Prop)

/-- One integral certificate works over every ring with a binary reverse matrix. -/
theorem simultaneous_binary_iff : Satisfiable F ↔
    ∃ A : Matrix (Outer V C) (Slot V C) ℤ, ∃ B : Matrix (Slot V C) (Outer V C) ℤ,
      Solves F A B ∧ Signed A ∧ Binary B ∧
      ∀ (R : Type*) [Ring R],
        Solves F (A.map (Int.castRingHom R)) (B.map (Int.castRingHom R)) ∧
        Signed (A.map (Int.castRingHom R)) ∧ Binary (B.map (Int.castRingHom R)) := by
  constructor
  · rintro ⟨a, ht⟩
    choose p hin htrue using ht
    have h := bit_solves a p hin htrue
    have ha := signed_bitLeft a p
    have hb := binary_right a p
    exact ⟨_, _, h, ha, hb, fun R _ => ⟨h.map _, ha.map _, hb.map _⟩⟩
  · rintro ⟨A, B, h, _, _, _⟩
    exact domain_decode (R := ℤ) ⟨A, B, h⟩

/-- The stronger restrictions are free over any nontrivial commutative ring. -/
theorem signed_binary_iff (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ A : Matrix (Outer V C) (Slot V C) R, ∃ B : Matrix (Slot V C) (Outer V C) R,
      Solves F A B ∧ Signed A ∧ Binary B) ↔ Satisfiable F := by
  constructor
  · rintro ⟨A, B, h, _, _⟩
    exact (commRing_iff R F).mp ⟨A, B, h⟩
  · intro hs
    obtain ⟨A, B, _, _, _, h⟩ := (simultaneous_binary_iff F).mp hs
    exact ⟨_, _, h R⟩

#print axioms Binary.map
#print axioms binary_right
#print axioms signed_bitLeft
#print axioms exchange_dot
#print axioms bit_mul
#print axioms bit_solves
#print axioms simultaneous_binary_iff
#print axioms signed_binary_iff

end PTG.Clause.Ternary
