import Arrays

/-!
# Exact matrix dimensions and a polynomial upper bound

Put r and s equal to the number of joint vertex and arrow matrix units.
The dimensions below count the full padded matrices, with no removal of
redundant rows, zero columns, or repeated arrow constraints.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical

namespace PTG.Joined.Arrays

def hSize (q r s : ℕ) := s + (q * (r + s)^q + (r^q + r))
def auxSize (q r s : ℕ) := (r + (r^q + r^q)) * r + hSize q r s * s
def outSize (q r s : ℕ) := s + hSize q r s * r
def colSize (q r s : ℕ) := 2 * (r + auxSize q r s) + 2 * r
def rowSize (q r s : ℕ) := 2 * outSize q r s + 2 * s

section General
variable (q : ℕ) (I B : Type*) [Fintype I] [Fintype B]

theorem h_card :
    Fintype.card (HIndex q I B) = hSize q (Fintype.card I) (Fintype.card B) := by
  simp [HIndex, hSize, Fintype.card_sigma, Fintype.card_sum]

theorem aux_card :
    Fintype.card (AuxIndex q I B) = auxSize q (Fintype.card I) (Fintype.card B) := by
  simp [AuxIndex, HIndex, auxSize, hSize, Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]

theorem out_card :
    Fintype.card (OutputIndex q I B) = outSize q (Fintype.card I) (Fintype.card B) := by
  simp [OutputIndex, HIndex, outSize, hSize, Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]

theorem cols_card :
    Fintype.card (Cols q I B) = colSize q (Fintype.card I) (Fintype.card B) := by
  simp [Cols, AuxIndex, HIndex, colSize, auxSize, hSize, Fintype.card_sigma,
    Fintype.card_sum, Fintype.card_prod, two_mul]

theorem rows_card :
    Fintype.card (Lines q I B) = rowSize q (Fintype.card I) (Fintype.card B) := by
  simp [Lines, OutputIndex, HIndex, rowSize, outSize, hSize, Fintype.card_sigma,
    Fintype.card_sum, Fintype.card_prod, two_mul]

/-- Both ranks admit a polynomial-size description at fixed q. -/
theorem size_bound (r s : ℕ) (hq : 0 < q) :
    let b := 1 + r + s
    rowSize q r s ≤ (2*q + 10) * b^(q+1) ∧
      colSize q r s ≤ (2*q + 16) * b^(q+1) := by
  intro b
  have hr : r ≤ b := by unfold b; omega
  have hs : s ≤ b := by unfold b; omega
  have ht : r + s ≤ b := by unfold b; omega
  have hb : b ≤ b^q := Nat.le_self_pow hq.ne' b
  have hp : b ≤ b^(q+1) := Nat.le_self_pow (Nat.succ_ne_zero _) b
  have hrq := Nat.pow_le_pow_left hr q
  have hh : hSize q r s ≤ (q+3) * b^q := by
    calc
      _ ≤ b^q + (q * b^q + (b^q + b^q)) :=
        Nat.add_le_add (hs.trans hb) (Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)) (Nat.add_le_add hrq (hr.trans hb)))
      _ = _ := by ring
  have ha : auxSize q r s ≤ (q+6) * b^(q+1) := by
    calc
      _ ≤ (b^q + (b^q + b^q)) * b + (q+3) * b^q * b :=
        Nat.add_le_add (Nat.mul_le_mul
          (Nat.add_le_add (hr.trans hb) (Nat.add_le_add hrq hrq)) hr) (Nat.mul_le_mul hh hs)
      _ = _ := by rw [pow_succ]; ring
  have ho : outSize q r s ≤ (q+4) * b^(q+1) := by
    calc
      _ ≤ b^(q+1) + (q+3) * b^q * b := Nat.add_le_add (hs.trans hp) (Nat.mul_le_mul hh hr)
      _ = _ := by rw [pow_succ]; ring
  constructor
  · calc
      _ ≤ 2 * ((q+4) * b^(q+1)) + 2 * b^(q+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ho) (Nat.mul_le_mul_left _ (hs.trans hp))
      _ = _ := by ring
  · calc
      _ ≤ 2 * (b^(q+1) + (q+6) * b^(q+1)) + 2 * b^(q+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (hr.trans hp) ha))
          (Nat.mul_le_mul_left _ (hr.trans hp))
      _ = _ := by ring

end General

universe v w
variable {J : Type*} [Quiver.{w} J] [Fintype J] [∀ i j : J, Fintype (i ⟶ j)]
  (n m : J → Type v) [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]

def vertexSize :=
  ∑ i : J, (Fintype.card (n i) + Fintype.card (m i))^2

def edgeSize :=
  ∑ i : J, ∑ j : J, Fintype.card (i ⟶ j) *
    ((Fintype.card (n j) + Fintype.card (m j)) * (Fintype.card (n i) + Fintype.card (m i)))

omit [∀ i j : J, Fintype (i ⟶ j)] [Quiver J] in
theorem unit_card : Fintype.card (Units n m) = vertexSize n m := by
  simp only [Units, Joint, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum,
    vertexSize, pow_two]

theorem edge_card : Fintype.card (EdgeUnits n m) = edgeSize n m := by
  simp [EdgeUnits, Joint, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, edgeSize]

/-- The sizes in terms of vertex dimensions and labelled arrow counts. -/
theorem query_dimensions (K : Type*) [Fintype K] :
    Fintype.card (TestRows K n m) = rowSize (Fintype.card K) (vertexSize n m) (edgeSize n m) ∧
    Fintype.card (TestCols K n m) = colSize (Fintype.card K) (vertexSize n m) (edgeSize n m) := by
  have hr := rows_card (Fintype.card K) (Units n m) (EdgeUnits n m)
  have hc := cols_card (Fintype.card K) (Units n m) (EdgeUnits n m)
  rw [unit_card, edge_card] at hr hc
  exact ⟨hr,hc⟩

theorem query_bound (K : Type*) [Field K] [Fintype K] :
    let q := Fintype.card K
    let b := 1 + vertexSize n m + edgeSize n m
    Fintype.card (TestRows K n m) ≤ (2*q + 10) * b^(q+1) ∧
      Fintype.card (TestCols K n m) ≤ (2*q + 16) * b^(q+1) := by
  rw [(query_dimensions n m K).1, (query_dimensions n m K).2]
  exact size_bound _ _ _ Fintype.card_pos

#print axioms size_bound
#print axioms query_dimensions
#print axioms query_bound

end PTG.Joined.Arrays
