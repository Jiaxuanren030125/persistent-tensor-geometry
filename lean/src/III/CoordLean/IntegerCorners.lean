import FourCoordinates

/-!
# Bounded half-open rectangles and integer separation

Translations use the same sign in the lower and upper corners.  The overlap
test is strict.  It remains automatic up to and including twice R + 2.
-/

namespace PTG.Coord

open PTG.Clause

abbrev Pair := Fin 2 → ℤ

def lo (a : Point) : Pair := ![a 0, a 1]
def hi (r : ℤ) (a : Point) : Pair := ![8*r+8+a 2, 8*r+8+a 3]

def InRange (r : ℤ) (a : Point) : Prop := ∀ k, 0 ≤ a k ∧ a k ≤ 3*r

/-- Bounds for all four endpoints, including nonemptiness of each coordinate. -/
theorem corner_range {r : ℤ} {a : Point} (ha : InRange r a) (i : Fin 2) :
    0 ≤ lo a i ∧ lo a i ≤ 3*r ∧ lo a i < hi r a i ∧
      8*r + 8 ≤ hi r a i ∧ hi r a i ≤ 11*r + 8 := by
  have h₀ := ha 0
  have h₁ := ha 1
  have h₂ := ha 2
  have h₃ := ha 3
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · change 0 ≤ a 0 ∧ a 0 ≤ _ ∧ a 0 < 8*r+8+a 2 ∧ 8*r+8 ≤ 8*r+8+a 2 ∧ 8*r+8+a 2 ≤ _
    omega
  · change 0 ≤ a 1 ∧ a 1 ≤ _ ∧ a 1 < 8*r+8+a 3 ∧ 8*r+8 ≤ 8*r+8+a 3 ∧ 8*r+8+a 3 ≤ _
    omega

/-- Every translated coordinate through the entire closed double-shift range is live. -/
theorem common_square {r : ℤ} {a : Point} (ha : InRange r a) (v : Pair)
    (hv : ∀ i, 3*r ≤ v i ∧ v i ≤ 3*r + 2*(r+1)) :
    ∀ i, lo a i ≤ v i ∧ v i < hi r a i := by
  intro i
  have := corner_range ha i
  have := hv i
  omega

/-- Single-entry numerical gate in the direction from a to b. -/
def Gate (r t : ℤ) (a b : Point) : Prop :=
  ∀ i, lo b i ≤ lo a i + t ∧ lo a i + t < hi r b i ∧ hi r b i ≤ hi r a i + t

theorem gate_iff {r t : ℤ} {a b : Point} (ha : InRange r a) (hb : InRange r b)
    (ht : t ≤ 2*(r+1)) :
    Gate r t a b ↔ ∀ k, b k ≤ a k + t := by
  have hs (i : Fin 2) : lo a i + t < hi r b i := by
    have := corner_range ha i
    have := corner_range hb i
    omega
  have h₂ (f : Fin 2 → Prop) : (∀ i, f i) ↔ f 0 ∧ f 1 := by simp [Fin.forall_fin_succ]
  unfold Gate
  simp only [hs, true_and]
  rw [h₂, all4]
  change ((b 0 ≤ a 0 + t ∧ 8*r+8+b 2 ≤ 8*r+8+a 2+t) ∧
    (b 1 ≤ a 1 + t ∧ 8*r+8+b 3 ≤ 8*r+8+a 3+t)) ↔ _
  omega

variable {n m : ℕ} (F : Inc n m) [∀ c u, Decidable (F c u)]

theorem corner_masks (hf : Contiguous F) (y : Out n m) (x : Inner n m) :
    (Gate (R n m) (R n m) (inner F x) (outer y) ↔ lower y x) ∧
    (Gate (R n m) (R n m) (outer y) (inner F x) ↔ upper F y x) := by
  have ht : R n m ≤ 2*(R n m + 1) := by
    have := radius_nonneg n m
    omega
  rw [gate_iff (inner_range F x) (outer_range y) ht,
    gate_iff (outer_range y) (inner_range F x) ht]
  exact masks F hf y x

/-- Exact stability on [R,R+1) with arbitrary positive integer denominator. -/
theorem rational_test {a b r d t : ℤ} (hd : 0 < d) (h₁ : d*r ≤ t) (h₂ : t < d*(r+1)) :
    d*b ≤ d*a + t ↔ b ≤ a + r := by
  rw [mul_add, mul_one] at h₂
  constructor
  · intro h
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (show a+r+1 ≤ b by omega) hd.le
    rw [mul_add, mul_add, mul_one] at hh
    omega
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_add] at hh
    omega

theorem rational_masks (hf : Contiguous F) (y : Out n m) (x : Inner n m)
    {d t : ℤ} (hd : 0 < d) (h₁ : d*R n m ≤ t) (h₂ : t < d*(R n m + 1)) :
    ((∀ k, d * outer y k ≤ d * inner F x k + t) ↔ lower y x) ∧
    ((∀ k, d * inner F x k ≤ d * outer y k + t) ↔ upper F y x) := by
  simp only [rational_test hd h₁ h₂]
  exact masks F hf y x

/-- The number of integer entries when storing both lists and the threshold. -/
theorem data_size (n m : ℕ) :
    4 * Fintype.card (Inner n m) + 4 * Fintype.card (Out n m) + 1 =
      8 * N n m + 1 := by
  rw [card_inner, card_outer]
  omega

/-- One word length works for free points, both planar endpoints, and the threshold. -/
theorem data_bits {a : Point} (ha : InRange (R n m) a) (k : Fin 4) (i : Fin 2) :
    (a k).toNat < 2 ^ (Nat.log 2 (N n m) + 6) ∧
    (lo a i).toNat < 2 ^ (Nat.log 2 (N n m) + 6) ∧
    (hi (R n m) a i).toNat < 2 ^ (Nat.log 2 (N n m) + 6) ∧
    (R n m).toNat < 2 ^ (Nat.log 2 (N n m) + 6) := by
  have := ha k
  have := corner_range ha i
  refine ⟨fits_bits ?_ ?_, fits_bits ?_ ?_, fits_bits ?_ ?_, fits_bits ?_ ?_⟩ <;> omega

#print axioms corner_range
#print axioms common_square
#print axioms gate_iff
#print axioms corner_masks
#print axioms rational_test
#print axioms rational_masks
#print axioms data_size
#print axioms data_bits

end PTG.Coord
