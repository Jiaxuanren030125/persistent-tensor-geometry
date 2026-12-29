import ClauseMasks
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log

/-!
# Incidence, labels and sizes

The inner and outer indices and both support predicates are the ones used in
the matrix theorem.  All displayed labels start at one.  Finite indices start
at zero.  Empty sets of occurrences have their own label.
-/

namespace PTG.Coord

open PTG.Clause

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Inc (n m : ℕ) := Fin m → Lit n → Prop
abbrev Inner (n m : ℕ) := Slot (Fin n) (Fin m)
abbrev Core (n m : ℕ) := Row (Fin n) (Fin m)
abbrev Out (n m : ℕ) := Outer (Fin n) (Fin m)

def N (n m : ℕ) := 3 * n + 2 * m + 3
def R (n m : ℕ) : ℤ := (N n m : ℤ) + 2
def P (n : ℕ) : ℤ := 3 * (n : ℤ) + 2
def D (n m : ℕ) : ℤ := P n + m + 1
def H (m : ℕ) : ℤ := m + 5

variable {n m : ℕ}

theorem card_inner (n m : ℕ) : Fintype.card (Inner n m) = N n m := by
  rw [← Fintype.card_congr (Slot.proxyTypeEquiv (Fin n) (Fin m))]
  simp [N]
  omega

theorem card_core (n m : ℕ) : Fintype.card (Core n m) = 2 * n + m + 2 := by
  rw [← Fintype.card_congr (Row.proxyTypeEquiv (Fin n) (Fin m))]
  simp
  omega

theorem card_extra (n m : ℕ) : Fintype.card (Extra (Fin n) (Fin m)) = n + m + 1 := by
  simp [Extra]
  omega

theorem card_outer (n m : ℕ) : Fintype.card (Out n m) = N n m := by
  rw [Fintype.card_sum, card_core, card_extra, N]
  omega

theorem radius_nonneg (n m : ℕ) : 0 ≤ R n m := by
  unfold R
  omega

/-- One bound valid even for the larger upper endpoints of the plane boxes. -/
theorem size_budget (n m : ℕ) :
    11 * R n m + 8 ≤ 21 * (N n m : ℤ) ∧
    21 * N n m < 2 ^ (Nat.log 2 (N n m) + 6) := by
  constructor
  · unfold R N
    omega
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (N n m)
    rw [show Nat.log 2 (N n m) + 6 = (Nat.log 2 (N n m)).succ + 5 by omega, pow_add]
    omega

/-- An unsigned integer in this range fits in at most floor(log₂ N) + 6 bits. -/
theorem fits_bits {a : ℤ} (ha : 0 ≤ a) (hb : a ≤ 11 * R n m + 8) :
    a.toNat < 2 ^ (Nat.log 2 (N n m) + 6) := by
  obtain ⟨h₁, h₂⟩ := size_budget n m
  omega

/-- The number printed on a variable or a clause. -/
def num {k : ℕ} (i : Fin k) : ℤ := (i.val : ℤ) + 1

theorem num_range {k : ℕ} (i : Fin k) : 1 ≤ num i ∧ num i ≤ k := by
  unfold num
  omega

/-- Every signed literal has an order-convex set of occurrences. -/
def Contiguous (F : Inc n m) : Prop :=
  ∀ u a b c, a ≤ b → b ≤ c → F a u → F c u → F b u

variable (F : Inc n m) [∀ c u, Decidable (F c u)]

def hits (u : Lit n) : Finset (Fin m) := Finset.univ.filter fun c => F c u

@[simp] theorem mem_hits (u : Lit n) (c : Fin m) : c ∈ hits F u ↔ F c u := by
  simp [hits]

/-- Literal labels from the first and last actual occurrences, with absent signs separated. -/
def label (u : Lit n) : ℤ × ℤ :=
  let s := hits F u
  if h : s.Nonempty then
    (3 + num (s.min' h), 3 + (m : ℤ) - num (s.max' h))
  else (H m - 1, H m - 1)

theorem label_range (u : Lit n) :
    4 ≤ (label F u).1 ∧ (label F u).1 ≤ H m - 1 ∧
    3 ≤ (label F u).2 ∧ (label F u).2 ≤ H m - 1 := by
  simp only [label, H]
  split
  · rename_i h
    have := num_range ((hits F u).min' h)
    have := num_range ((hits F u).max' h)
    omega
  · omega

def labelTest (c : Fin m) (u : Lit n) : Prop :=
  (label F u).1 ≤ 3 + num c ∧ (label F u).2 ≤ 3 + (m : ℤ) - num c

/-- Without contiguity the numerical tests see the order-convex hull exactly. -/
theorem label_hull (c : Fin m) (u : Lit n) :
    labelTest F c u ↔ ∃ a b, F a u ∧ F b u ∧ a ≤ c ∧ c ≤ b := by
  by_cases h : (hits F u).Nonempty
  · let a := (hits F u).min' h
    let b := (hits F u).max' h
    have ha : F a u := (mem_hits F u a).mp (Finset.min'_mem _ _)
    have hb : F b u := (mem_hits F u b).mp (Finset.max'_mem _ _)
    have e : label F u = (3 + num a, 3 + (m : ℤ) - num b) := by simp [label, h, a, b]
    rw [labelTest, e]
    constructor
    · intro hc
      refine ⟨a, b, ha, hb, ?_⟩
      simp only [num] at hc
      omega
    · rintro ⟨i, j, hi, hj, h₁, h₂⟩
      have h₃ : a ≤ i := Finset.min'_le _ i ((mem_hits F u i).mpr hi)
      have h₄ : j ≤ b := Finset.le_max' _ j ((mem_hits F u j).mpr hj)
      simp only [num]
      omega
  · have e : label F u = (H m - 1, H m - 1) := by simp [label, h]
    rw [labelTest, e]
    constructor
    · simp only [H, num]
      omega
    · rintro ⟨a, _, ha, _⟩
      exact (h ⟨a, (mem_hits F u a).mpr ha⟩).elim

theorem label_exact (hf : Contiguous F) (c : Fin m) (u : Lit n) :
    labelTest F c u ↔ F c u := by
  rw [label_hull]
  exact ⟨fun ⟨a, b, ha, hb, h₁, h₂⟩ => hf u a c b h₁ h₂ ha hb,
    fun hc => ⟨c, c, hc, hc, le_rfl, le_rfl⟩⟩

theorem labels_iff_contiguous :
    (∀ c u, labelTest F c u ↔ F c u) ↔ Contiguous F := by
  refine ⟨?_, label_exact F⟩
  intro h u a b c h₁ h₂ ha hc
  exact (h b u).mp ((label_hull F b u).mpr ⟨a, c, ha, hc, h₁, h₂⟩)

#print axioms card_inner
#print axioms card_core
#print axioms card_extra
#print axioms card_outer
#print axioms size_budget
#print axioms fits_bits
#print axioms label_range
#print axioms label_hull
#print axioms label_exact
#print axioms labels_iff_contiguous

end PTG.Coord
