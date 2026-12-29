import TDA.Path
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Square completion. There are l+1 ordinary right layers, c = 2l+1.
The first summand is the initial block on the left and the terminal block on the right. -/
namespace TDA

universe u

/-- Indices for one side of the square completion. The `X` block is initial on the left
and terminal on the right. Each of the `l + 1` other blocks has labels in `V`. -/
abbrev Layer (l : ℕ) (X V : Type) := X ⊕ (Fin (l + 1) × V)

variable {𝕜 : Type u} [Field 𝕜] {X V : Type}

section
variable [Fintype X] [DecidableEq V]
variable (l : ℕ) (F : Matrix V X 𝕜) (G : Matrix X V 𝕜)

/-- In indices starting at zero, left layer i denotes block u_(i+1). -/
def sqA : Matrix (Layer l X V) (Layer l X V) 𝕜 := Matrix.of fun row col =>
  match row, col with
  | .inl _, .inl _ => 0
  | .inl z, .inr (i, v) => if i.val = l then G z v else 0
  | .inr (j, w), .inl x => if j.val = 0 then F w x else 0
  | .inr (j, w), .inr (i, v) =>
    if j.val = i.val then ((1 : Matrix V V 𝕜) - F * G) w v
    else if j.val = i.val + 1 then (F * G) w v else 0

/-- The reverse operator uses the same local matrices in the opposite layers. -/
def sqB : Matrix (Layer l X V) (Layer l X V) 𝕜 := Matrix.of fun row col =>
  match row, col with
  | .inl _, .inl _ => 0
  | .inl x, .inr (j, w) => if j.val = 0 then G x w else 0
  | .inr (i, v), .inl z => if i.val = l then F v z else 0
  | .inr (i, v), .inr (j, w) =>
    if j.val = i.val then ((1 : Matrix V V 𝕜) - F * G) v w
    else if j.val = i.val + 1 then (F * G) v w else 0

end

/-- Signs sum to one, even in characteristic two. -/
def sign (𝕜 : Type u) [Field 𝕜] (ρ : Fin 3) : 𝕜 := if ρ = 2 then -1 else 1

/-- Stack three copies of `F` vertically, indexing rows by the copy and the original label. -/
def tripleF (F : Matrix V X 𝕜) : Matrix (Fin 3 × V) X 𝕜 :=
  Matrix.of fun v x => F v.2 x

/-- Join the three column blocks `G`, `G` and `-G` horizontally in that order. -/
def tripleG (G : Matrix X V 𝕜) : Matrix X (Fin 3 × V) 𝕜 :=
  Matrix.of fun x v => sign 𝕜 v.1 * G x v.2

end TDA
