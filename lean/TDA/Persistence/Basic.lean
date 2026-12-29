import TDA.Path
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.Field.Defs

/-!
# Finite sums of nonempty planar upset indicators

An index represents one copy, even when two copies have the same support.
Scales are real. Distances are used with inhabited sets of admissible scales.
-/
namespace TDA

noncomputable section

universe u

/-- The grade space ℝ² with the coordinatewise order. -/
abbrev Plane := ℝ × ℝ
/-- Translate a grade by `(t, t)`. -/
def shift (p : Plane) (t : ℝ) : Plane := (p.1 + t, p.2 + t)

/-- A zero shift fixes every grade. -/
@[simp] theorem shift_zero (p : Plane) : shift p 0 = p := by simp [shift]

/-- A nonnegative shift moves a grade weakly upward. -/
theorem le_shift (p : Plane) {t : ℝ} (ht : 0 ≤ t) : p ≤ shift p t :=
  ⟨le_add_of_nonneg_right ht, le_add_of_nonneg_right ht⟩

/-- A common shift preserves the order of two grades. -/
theorem shift_mono {p q : Plane} (h : p ≤ q) (t : ℝ) : shift p t ≤ shift q t :=
  ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩

/-- The support of a nonzero upset indicator. -/
structure Upset where
  /-- The grades where the indicator has a nonzero fiber. -/
  carrier : Set Plane
  /-- Every grade above a member also belongs to the support. -/
  upper : IsUpperSet carrier
  /-- At least one grade belongs to the support. -/
  nonempty : carrier.Nonempty

/-- A grade belongs to an upset when it lies in its support. -/
instance : Membership Plane Upset := ⟨fun U p => p ∈ U.carrier⟩

/-- Two upsets are equal if they contain the same grades. -/
@[ext] theorem Upset.ext {U V : Upset} (h : ∀ p : Plane, p ∈ U ↔ p ∈ V) : U = V := by
  have h' : U.carrier = V.carrier := Set.ext h
  cases U; cases V; congr

/-- Two upsets are equal exactly when they contain the same grades. -/
add_decl_doc Upset.ext_iff

/-- `Covers U V t` means that translating every grade of `U` by `(t, t)` lands in `V`. -/
def Covers (U V : Upset) (t : ℝ) : Prop := ∀ p : Plane, p ∈ U → shift p t ∈ V

/-- An upset contains every nonnegative diagonal translate of itself. -/
theorem Covers.self (U : Upset) {t : ℝ} (ht : 0 ≤ t) : Covers U U t :=
  fun p hp => U.upper (le_shift p ht) hp

variable {I J : Type} {𝕜 : Type u} [Field 𝕜]

/-- Each nonzero entry in row `j` and column `i` requires the shifted inclusion from `U i`
to `V j`. -/
def Respects (U : I → Upset) (V : J → Upset) (t : ℝ) (A : Matrix J I 𝕜) : Prop :=
  ∀ i j, A j i ≠ 0 → Covers (U i) (V j) t

/-- Mutually inverse matrices respect the shifted inclusions in both directions at scale `t`. -/
def Interleaved (𝕜 : Type u) [Field 𝕜] [Fintype I] [DecidableEq I]
    (U V : I → Upset) (t : ℝ) : Prop :=
  ∃ A B : Matrix I I 𝕜, A * B = 1 ∧ B * A = 1 ∧ Respects U V t A ∧ Respects V U t B

/-- A bijection pairs all summand labels by mutual shifted inclusion, preserving multiplicities. -/
def Matched (U V : I → Upset) (t : ℝ) : Prop :=
  ∃ e : Equiv.Perm I, ∀ i, Covers (U i) (V (e i)) t ∧ Covers (V (e i)) (U i) t

/-- A refinement `Z` lies inside `U` and contains the translate of `U` by `(t, t)`. -/
def Refines (Z U : Upset) (t : ℝ) : Prop := Covers U Z t ∧ Covers Z U 0

/-- The two families have summandwise refinements whose sums are isomorphic at shift zero. -/
def Common (𝕜 : Type u) [Field 𝕜] [Fintype I] [DecidableEq I]
    (U V : I → Upset) (t : ℝ) : Prop :=
  ∃ Z W : I → Upset, (∀ i, Refines (Z i) (U i) t) ∧
    (∀ j, Refines (W j) (V j) t) ∧ Interleaved 𝕜 Z W 0

/-- The real infimum of nonnegative scales satisfying `P`, used when such a scale exists. -/
def distance (P : ℝ → Prop) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ P t}
/-- Bottleneck distance from matchings of nonempty upset indicators. -/
def dB (U V : I → Upset) : ℝ := distance (Matched U V)
/-- Interleaving distance of the two sums of upset indicators over `𝕜`. -/
def dI (𝕜 : Type u) [Field 𝕜] [Fintype I] [DecidableEq I] (U V : I → Upset) : ℝ :=
  distance (Interleaved 𝕜 U V)
/-- Infimum of nonnegative scales admitting a common refinement over `𝕜`. -/
def fR (𝕜 : Type u) [Field 𝕜] [Fintype I] [DecidableEq I] (U V : I → Upset) : ℝ :=
  distance (Common 𝕜 U V)

/-- An upset is the union of the closed upper quadrants with corners `g s`. -/
def GeneratedBy {S : Type} (U : Upset) (g : S → Plane) : Prop :=
  ∀ p : Plane, p ∈ U ↔ ∃ s, g s ≤ p

end
end TDA
