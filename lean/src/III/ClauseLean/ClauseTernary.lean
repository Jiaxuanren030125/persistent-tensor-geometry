import ClauseIntegral
import Mathlib.Data.Finset.Max

/-!
# A common square certificate with entries in {0, 1, -1}

The unrestricted part of the matrix pair can be chosen much more sparsely
than a general kernel extension suggests. Write r and s for the two clause
corrections. Except at the last clause, the new clause row is sᵢ+d+rᵢ₊₁.
The corresponding column is sᵢ minus the old reverse column. Consecutive
differences ensure a uniform coefficient bound even with repeated choices.
-/

namespace PTG.Clause.Ternary

open Matrix

variable {V C : Type} [Fintype C] [LinearOrder C]

/-- First clause if there is one, so the construction includes the empty instance. -/
def firstClause (C : Type) [Fintype C] [LinearOrder C] : Option C :=
  if h : (Finset.univ : Finset C).Nonempty then some (Finset.univ.min' h) else none

/-- Immediate successor, or none at the last clause. -/
def nextClause (i : C) : Option C :=
  let s := Finset.univ.filter (fun j => i < j)
  if h : s.Nonempty then some (s.min' h) else none

theorem first_spec (C : Type) [Fintype C] [LinearOrder C] :
    (firstClause C = none ∧ ∀ _ : C, False) ∨
      ∃ j, firstClause C = some j ∧ ∀ k, j ≤ k := by
  unfold firstClause
  split
  · exact Or.inr ⟨_, rfl, fun k => Finset.min'_le _ k (Finset.mem_univ k)⟩
  · next h => exact Or.inl ⟨rfl, fun k => h ⟨k, Finset.mem_univ k⟩⟩

theorem next_spec (i k : C) :
    match nextClause i with
    | none => k ≤ i
    | some j => k < j ↔ k ≤ i := by
  let s := Finset.univ.filter (fun j => i < j)
  change match (if h : s.Nonempty then some (s.min' h) else none) with
    | none => k ≤ i
    | some j => k < j ↔ k ≤ i
  by_cases h : s.Nonempty
  · rw [dif_pos h]
    change k < s.min' h ↔ k ≤ i
    refine ⟨fun hk => le_of_not_gt (fun hi => hk.not_ge ?_), fun hk => hk.trans_lt ?_⟩
    · exact s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · exact (Finset.mem_filter.mp (s.min'_mem h)).2
  · rw [dif_neg h]
    exact le_of_not_gt fun hi => h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- At most one predecessor for each index, including the endpoint. -/
theorem next_injective : Function.Injective (nextClause (C := C)) := by
  suffices ∀ i j : C, nextClause i = nextClause j → i ≤ j from
    fun i j h => le_antisymm (this i j h) (this j i h.symm)
  intro i j h
  have hi := next_spec i i
  have hj := next_spec j i
  rw [h] at hi
  cases h' : nextClause j <;> simp [h'] at hi hj
  · exact hj
  · exact hj.mp hi

variable [DecidableEq V]

/-- Distinguished free row. In a nonempty list it is just minus the first pre-slot. -/
def baseRow (V C : Type) [DecidableEq V] [Fintype C] [LinearOrder C] : Slot V C → ℤ :=
  match firstClause C with
  | none => Pi.single .d 1 + Pi.single .e 1 + Pi.single .f 1
  | some c => -Pi.single (.pre c) 1

/-- A local difference of two consecutive tail rows. -/
def auxRow (V : Type) [DecidableEq V] (i : C) : Slot V C → ℤ :=
  match nextClause i with
  | some j => Pi.single (.post i) 1 + Pi.single .d 1 + Pi.single (.pre j) 1
  | none => Pi.single (.post i) 1 - Pi.single .e 1 - Pi.single .f 1

/-- Correct the free literal row at each occurrence selected for that variable. -/
def varRow (t : V → Bool) (pick : C → V × Bool) (i : V) : Slot V C → ℤ :=
  Pi.single (.lit (i, t i)) 1 +
    ∑ c ∈ Finset.univ.filter (fun c => pick c = (i, t i)),
      (encodeA ℤ t (.clause c) - auxRow V c)

/-- Complete family of forward rows. -/
def row (t : V → Bool) (pick : C → V × Bool) : Outer V C → Slot V C → ℤ
  | .inl y => encodeA ℤ t y
  | .inr (.inl _) => baseRow V C
  | .inr (.inr (.inl i)) => varRow t pick i
  | .inr (.inr (.inr c)) => auxRow V c

/-- Complete family of reverse columns. -/
def col (t : V → Bool) (pick : C → V × Bool) : Outer V C → Slot V C → ℤ
  | .inl y => fun x => encodeB ℤ t pick x y
  | .inr (.inl j) => fun x => kernelColumns ℤ t x (.inl j)
  | .inr (.inr (.inl i)) => fun x => kernelColumns ℤ t x (.inr (.inl i))
  | .inr (.inr (.inr c)) =>
      Pi.single (.post c) 1 - fun x => encodeB ℤ t pick x (.clause c)

/-- The integer matrix of rows. -/
def left (t : V → Bool) (pick : C → V × Bool) : Matrix (Outer V C) (Slot V C) ℤ :=
  Matrix.of (row t pick)

/-- The integer matrix of columns. -/
def right (t : V → Bool) (pick : C → V × Bool) : Matrix (Slot V C) (Outer V C) ℤ :=
  Matrix.of fun x y => col t pick y x

variable [Fintype V] (t : V → Bool) (pick : C → V × Bool)

theorem old_dot (ht : ∀ c, t (pick c).1 = (pick c).2) (r : Row V C) (y : Outer V C) :
    encodeA ℤ t r ⬝ᵥ col t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (.inl r) y := by
  have h (z : Row V C) : encodeA ℤ t r ⬝ᵥ (fun x => encodeB ℤ t pick x z) =
      (1 : Matrix (Row V C) (Row V C) ℤ) r z :=
    congrArg (fun M : Matrix (Row V C) (Row V C) ℤ => M r z) (encode_mul ℤ t pick ht)
  have k (j : Extra V C) : encodeA ℤ t r ⬝ᵥ (fun x => kernelColumns ℤ t x j) = 0 :=
    congrArg (fun M : Matrix (Row V C) (Extra V C) ℤ => M r j) (kernel_zero ℤ t)
  rcases y with z | u | i | c
  · simpa [Matrix.one_apply, col] using h z
  · simpa [col] using k (.inl u)
  · simpa [col] using k (.inr (.inl i))
  · simp only [col, dotProduct_sub, dotProduct_single, mul_one, h]
    cases r <;> simp [encodeA, Matrix.one_apply, eq_comm]
    unfold pivot
    split <;> simp

theorem base_old (r : Row V C) :
    baseRow V C ⬝ᵥ (fun x => encodeB ℤ t pick x r) = 0 := by
  rcases first_spec C with ⟨h, hempty⟩ | ⟨j, h, hj⟩
  · cases r with
    | zero => simp [baseRow, h, encodeB]
    | star => simp [baseRow, h, encodeB]
    | sign u =>
      by_cases hu : t u.1 = u.2 <;> simp [baseRow, h, encodeB, pivot, hu]
    | clause c => exact (hempty c).elim
  · cases r with
    | zero => simp [baseRow, h, encodeB]
    | star => simp [baseRow, h, encodeB]
    | sign u =>
      by_cases hu : t u.1 = u.2 <;> simp [baseRow, h, encodeB, pivot, hu]
    | clause c => simp [baseRow, h, encodeB, not_lt_of_ge (hj c)]

theorem base_dot (y : Outer V C) :
    baseRow V C ⬝ᵥ col t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (.inr (.inl ())) y := by
  rcases y with r | ⟨⟩ | i | c
  · simp [col, base_old]
  · cases h : firstClause C <;> simp [baseRow, h, col, kernelColumns]
  · cases h : firstClause C <;> simp [baseRow, h, col, kernelColumns]
  · simp only [col, dotProduct_sub, dotProduct_single, mul_one, base_old]
    cases h : firstClause C <;> simp [baseRow, h]

theorem aux_old (i : C) (r : Row V C) :
    auxRow V i ⬝ᵥ (fun x => encodeB ℤ t pick x r) = 0 := by
  cases r with
  | zero => cases h : nextClause i <;> simp [auxRow, h, encodeB]
  | star => cases h : nextClause i <;> simp [auxRow, h, encodeB]
  | sign u =>
    cases h : nextClause i <;> by_cases hu : t u.1 = u.2 <;>
      simp [auxRow, h, encodeB, pivot, hu]
  | clause c =>
    have hn := next_spec i c
    cases h : nextClause i with
    | none =>
      simp [h] at hn
      simp [auxRow, h, encodeB, not_lt_of_ge hn]
    | some j =>
      simp [h] at hn
      rcases lt_or_ge i c with hic | hic
      · simp [auxRow, h, encodeB, hn, hic, not_le_of_gt hic]
      · simp [auxRow, h, encodeB, hn, hic, not_lt_of_ge hic]

theorem aux_dot (i : C) (y : Outer V C) :
    auxRow V i ⬝ᵥ col t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (.inr (.inr (.inr i))) y := by
  rcases y with r | ⟨⟩ | k | c
  · simp [col, aux_old]
  · cases h : nextClause i <;> simp [auxRow, h, col, kernelColumns]
  · cases h : nextClause i <;> simp [auxRow, h, col, kernelColumns]
  · simp only [col, dotProduct_sub, dotProduct_single, mul_one, aux_old]
    cases h : nextClause i <;> simp [auxRow, h, Pi.single_apply, Matrix.one_apply, eq_comm]

theorem var_dot (ht : ∀ c, t (pick c).1 = (pick c).2) (i : V) (y : Outer V C) :
    varRow t pick i ⬝ᵥ col t pick y =
      (1 : Matrix (Outer V C) (Outer V C) ℤ) (.inr (.inr (.inl i))) y := by
  rw [varRow, add_dotProduct, single_dotProduct, one_mul, sum_dotProduct]
  simp only [sub_dotProduct, old_dot t pick ht, aux_dot]
  rcases y with r | ⟨⟩ | k | c
  · cases r with
    | zero => simp [col, encodeB]
    | star => simp [col, encodeB]
    | sign u =>
      have hn : Slot.lit (C := C) (i, t i) ≠ pivot t u := by
        by_cases hu : t u.1 = u.2
        · simp [pivot, hu]
        · simp [pivot, hu]
          intro he
          subst u
          exact hu rfl
      simp [col, encodeB, hn]
    | clause j =>
      simp [col, encodeB, Matrix.one_apply, eq_comm]
      split <;> simp
  · simp [col, kernelColumns]
  · by_cases h : i = k <;> simp [col, kernelColumns, Matrix.one_apply, h]
  · simp [col, encodeB, Matrix.one_apply, eq_comm]
    split <;> simp

theorem mul_left (ht : ∀ c, t (pick c).1 = (pick c).2) :
    left t pick * right t pick = 1 := by
  ext r y
  change row t pick r ⬝ᵥ col t pick y = _
  rcases r with r | ⟨⟩ | i | c
  · exact old_dot t pick ht r y
  · exact base_dot t pick y
  · exact var_dot t pick ht i y
  · exact aux_dot t pick c y

theorem solves {F : C → V × Bool → Prop} (hin : ∀ c, F c (pick c))
    (ht : ∀ c, t (pick c).1 = (pick c).2) : Solves F (left t pick) (right t pick) := by
  have hm := mul_left t pick ht
  refine ⟨hm, (Matrix.mul_eq_one_comm_of_card_eq _ _ ℤ (square_card V C)).mpr hm, ?_, ?_⟩
  · rintro (y | j) x ha
    · exact encodeA_supported ℤ t y x ha
    · trivial
  · rintro (y | j) x hb
    · exact encodeB_supported ℤ t pick hin y x hb
    · trivial

#print axioms next_injective
#print axioms old_dot
#print axioms base_dot
#print axioms aux_dot
#print axioms var_dot
#print axioms mul_left
#print axioms solves

end PTG.Clause.Ternary
