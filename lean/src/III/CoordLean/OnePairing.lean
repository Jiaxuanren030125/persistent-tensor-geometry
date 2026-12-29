import RankVariation
import RefinedDistances

/-!
# One variable pairing

All three template lists depend only on the number m of input triples
and the common scale r. One permutation on the first list of generators
changes only the assignment of upper corners. Even its support is
contained in a prescribed set of 9m labels.
-/

namespace PTG.Coord.Fixed

open PTG.Clause
open Ranked
open scoped ENNReal

variable {m n : ℕ}

/-- Total number of slots in each of the two lists. -/
def size (m : ℕ) := 62*m+3

theorem size_eq (m : ℕ) : N (nVar m) (nCla m) = size m := (layout_size m).2.2.2

theorem sizes (m : ℕ) :
    Fintype.card (X m) = size m ∧ Fintype.card (Y m) = size m ∧
    Fintype.card (Position m) = 9*m := by
  rw [card_inner, card_outer, size_eq]
  exact ⟨rfl, rfl, (layout_size m).2.2.1⟩

/-- The set of positions that can move, independent of the input. -/
def active (m : ℕ) : Finset (X m) := Finset.univ.image moving

theorem active_count (m : ℕ) : (active m).card = 9*m := by
  rw [active, Finset.card_image_of_injective _ moving_inj, Finset.card_univ]
  exact (sizes m).2.2

theorem fixed_off_active (σ : Wire m) (x : X m) (hx : x ∉ active m) :
    permutation σ x = x := by
  rcases move_cases σ x with h | ⟨z, rfl⟩
  · exact h
  · exact (hx (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)).elim

def base (m : ℕ) (r : ℤ) := a (m*3) (layout (template m)) r
def reference (m : ℕ) (r : ℤ) := b (m*3) (layout (template m)) r

def lowerList (m : ℕ) (r : ℤ) (x : X m) : Pair := lo (base m r x)
def lastList (m : ℕ) (r : ℤ) (x : X m) : Pair := ![base m r x 2, base m r x 3]
def upperList (m : ℕ) (r : ℤ) (x : X m) : Pair := fun k => 8*r + lastList m r x k

/-- Joining the first pair to the permuted last pair gives the input point. -/
def paired (σ : Wire m) (r : ℤ) (x : X m) : Point :=
  let u := lowerList m r x
  let v := lastList m r (permutation σ x)
  ![u 0, u 1, v 0, v 1]

/-- The bounded box is specified by the fixed lower and upper lists and the permutation. -/
noncomputable def rectangles (σ : Wire m) (r : ℤ) (x : X m) : RectCI.Box (Fin 2) :=
  RectCI.Box.rect (RectCI.realGrade (lowerList m r x))
    (RectCI.realGrade (upperList m r (permutation σ x)))

theorem reference_eq (σ : Wire m) (r : ℤ) :
    b (m*3) (layout σ) r = reference m r := by
  funext y k
  unfold reference b
  rcases lt_or_ge k 2 with hk | hk
  · rw [first_rank σ k hk]
  · rw [last_rank σ k hk]
    rfl

theorem paired_eq (σ : Wire m) (r : ℤ) : a (m*3) (layout σ) r = paired σ r := by
  funext x k
  have he : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · rw [a, first_rank σ 0 (by decide)]
    rfl
  · rw [a, first_rank σ 1 (by decide)]
    rfl
  · rw [a, last_rank σ 2 (by decide)]
    rfl
  · rw [a, last_rank σ 3 (by decide)]
    rfl

theorem rectangles_eq (σ : Wire m) (r : ℤ) :
    (fun x => plane8 r (paired σ r x)) = rectangles σ r := by
  funext x
  unfold plane8 boxAt RectCI.folded rectangles
  congr 1
  · funext k
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl <;> rfl
  · funext k
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl
    · change 8 * (r : ℝ) + (lastList m r (permutation σ x) 0 : ℝ) =
        ((8 * r + lastList m r (permutation σ x) 0 : ℤ) : ℝ)
      simp
    · change 8 * (r : ℝ) + (lastList m r (permutation σ x) 1 : ℝ) =
        ((8 * r + lastList m r (permutation σ x) 1 : ℤ) : ℝ)
      simp

theorem value_eq (σ : Wire m) (r : ℤ) :
    value (m*3) (layout σ) r = Sum.elim (paired σ r) (reference m r) := by
  funext e
  rw [value, paired_eq, reference_eq]

theorem residues (σ : Wire m) (k : Fin 4) :
    let r := 2*(size m : ℤ)
    let v := Sum.elim (paired σ r) (reference m r)
    Function.Injective (fun e => v e k % r) ∧
    (∀ j : ℤ, (∃ e, v e k % r = j) ↔ 0 ≤ j ∧ j < r) ∧
    (∀ e, 0 ≤ v e k ∧ v e k < 3*r) := by
  let r := 2*(size m : ℤ)
  have hr : 2*(N (nVar m) (nCla m) : ℤ) ≤ r := by rw [size_eq]
  dsimp only
  rw [← value_eq]
  refine ⟨residue_injective _ _ _ hr, ?_, value_range _ _ _ hr⟩
  intro j
  simpa only [size_eq] using complete (m*3) (layout σ) k hr j

theorem fixed_values (G : Triples n m) {r : ℤ} (hr : 2*(size m : ℤ) ≤ r)
    (K : Type*) [Field K] :
    Values K (fun x => RectCI.free4 (paired (wiring G) r x))
      (fun y => RectCI.free4 (reference m r y)) (ThreeSAT G) (r-1) r ∧
    Values K (rectangles (wiring G) r)
      (fun y => plane8 r (reference m r y)) (ThreeSAT G) (r-1) r := by
  have hr' : 2*(N (nVar m) (nCla m) : ℤ) ≤ r := by rw [size_eq]; exact hr
  have he := values (m*3) (layout (wiring G)) (contiguous _) hr' K (layout_iff G)
  rw [paired_eq, reference_eq, rectangles_eq] at he
  exact he

/-- For r = 2(62m+3) both distances are explicit. All fields use the very same lists. -/
theorem one_pairing (G : Triples n m) (K : Type*) [Field K] :
    let r := 2*(size m : ℤ)
    Values K (fun x => RectCI.free4 (paired (wiring G) r x))
      (fun y => RectCI.free4 (reference m r y)) (ThreeSAT G) (r-1) r ∧
    Values K (rectangles (wiring G) r)
      (fun y => plane8 r (reference m r y)) (ThreeSAT G) (r-1) r :=
  fixed_values G le_rfl K

#print axioms sizes
#print axioms active_count
#print axioms fixed_off_active
#print axioms reference_eq
#print axioms paired_eq
#print axioms rectangles_eq
#print axioms residues
#print axioms fixed_values
#print axioms one_pairing

end PTG.Coord.Fixed
