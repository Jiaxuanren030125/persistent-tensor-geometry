import TDA.Path
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi

/-! Interfaces for the one-coordinate factorization and its tensor powers. -/
namespace TDA

universe u

/-- A site on the cycle of length `2 ^ k`, with addition modulo that length. -/
abbrev Site (k : ℕ) := ZMod (2 ^ k)
/-- A left label consisting of `h` sites on the same cycle. -/
abbrev Word (k h : ℕ) := Fin h → Site k

/-- A coordinate stays fixed or advances by a power of two modulo the cycle length. -/
def Jump {k : ℕ} (x y : Site k) : Prop :=
  y = x ∨ ∃ r : ℕ, y = x + 2 ^ r

/-- A factorization of the cyclic difference operator with controlled support. -/
structure Seed (𝕜 : Type u) [Field 𝕜] (k : ℕ) (I : Type) [Fintype I] where
  /-- The return matrix from auxiliary labels to sites. -/
  C : Matrix (Site k) I 𝕜
  /-- The forward matrix from sites to auxiliary labels. -/
  H : Matrix I (Site k) 𝕜
  /-- Column `j` of `C * H` is the cyclic difference `eⱼ - eⱼ₊₁`. -/
  factor : ∀ i j, (C * H) i j =
    (if i = j then 1 else 0) - (if i = j + 1 then 1 else 0)
  /-- Every two-step move through an auxiliary label is a permitted jump. -/
  jump : ∀ x y a, H a x ≠ 0 → C y a ≠ 0 → Jump x y
  /-- Each auxiliary label and some site have arcs in both directions. -/
  direct : ∀ a, ∃ x, H a x ≠ 0 ∧ C x a ≠ 0
  /-- For `k ≥ 2`, each auxiliary label has a reciprocal partner in `H * C`, possibly itself. -/
  cross : 2 ≤ k → ∀ a, ∃ a', (H * C) a a' ≠ 0 ∧ (H * C) a' a ≠ 0

/-- The summands on the right are respectively the W and T labels. -/
structure Rect (𝕜 : Type u) [Field 𝕜] (k h : ℕ) (T : Type) [Fintype T] where
  /-- The forward matrix from left words to right labels of type W or T. -/
  F : Matrix (Word k h ⊕ T) (Word k h) 𝕜
  /-- The return matrix from right labels to left words. -/
  G : Matrix (Word k h) (Word k h ⊕ T) 𝕜
  /-- `G` is a left inverse of `F`. -/
  inverse : G * F = 1
  /-- Each coordinate of a two-step move makes a permitted jump. -/
  jump : ∀ x y a, F a x ≠ 0 → G y a ≠ 0 → ∀ d, Jump (x d) (y d)
  /-- A two-step move through a W label advances some coordinate by exactly one. -/
  advance : ∀ x y w, F (.inl w) x ≠ 0 → G y (.inl w) ≠ 0 → ∃ d, y d = x d + 1
  /-- Each T label has arcs in both directions to a common left word. -/
  direct : ∀ a, ∃ x, F (.inr a) x ≠ 0 ∧ G x (.inr a) ≠ 0
  /-- For `k ≥ 2`, each T label has a reciprocal T partner in `F * G`, possibly itself. -/
  cross : 2 ≤ k → ∀ a, ∃ a',
    (F * G) (.inr a) (.inr a') ≠ 0 ∧ (F * G) (.inr a') (.inr a) ≠ 0

end TDA
