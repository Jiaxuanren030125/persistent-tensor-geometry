import TDA.CI.Square

/-!
# Projection from the completed graph to the rectangular graph

A physical edge projects to zero, one or two rectangular edges. Weighted length
bounds in both directions telescope even when a walk revisits the initial block.
The terminal block can also be projected to words, but its height prevents it
from being a right neighbor within the prescribed budget.
-/
namespace TDA

universe u

namespace Projection

variable {𝕜 : Type u} [Field 𝕜] {X V : Type} {l : ℕ}
variable (F : Matrix V X 𝕜) (G : Matrix X V 𝕜)

private abbrev Vertex (l : ℕ) (X V : Type) :=
  Layer l X (Fin 3 × V) ⊕ Layer l X (Fin 3 × V)

private def height : Vertex l X V → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (i, _)) => 2 * i.val + 2
  | .inr (.inr (j, _)) => 2 * j.val + 1
  | .inr (.inl _) => 2 * l + 3

private def label : Vertex l X V → X ⊕ V
  | .inl (.inl x) => .inl x
  | .inl (.inr (_, v)) => .inr v.2
  | .inr (.inr (_, v)) => .inr v.2
  | .inr (.inl z) => .inl z

private def weight : X ⊕ V → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Opposite projected sides save one from the naive bound of twice the length. -/
private def Cost (n : ℕ) (a b : X ⊕ V) : Prop :=
  ∃ d, Steps (support F G) d a b ∧
    d + weight b ≤ 2 * n + weight a ∧ d + weight a ≤ 2 * n + weight b

private theorem viaF {x : X} {v : Fin 3 × V} (h : tripleF F v x ≠ 0) :
    Cost F G 1 (.inl x) (.inr v.2) :=
  ⟨1, .single h, by simp [weight], by simp [weight]⟩

private theorem viaG {x : X} {v : Fin 3 × V} (h : tripleG G x v ≠ 0) :
    Cost F G 1 (.inr v.2) (.inl x) := by
  have hg : G x v.2 ≠ 0 := by
    intro he
    exact h (by simp only [tripleG, Matrix.of_apply, he, mul_zero])
  exact ⟨1, .single hg, by simp [weight], by simp [weight]⟩

variable [Fintype X]

/-- A nonzero sum has a nonzero term. No converse is needed. -/
private theorem viaP {v w : Fin 3 × V} (h : (tripleF F * tripleG G) w v ≠ 0) :
    Cost F G 1 (.inr v.2) (.inr w.2) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨x, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hf : F w.2 x ≠ 0 := by
    intro he
    exact hn (by simp only [tripleF, Matrix.of_apply, he, zero_mul])
  have hg : G x v.2 ≠ 0 := by
    intro he
    exact hn (by simp only [tripleG, Matrix.of_apply, he, mul_zero])
  have back : support F G (.inr v.2) (.inl x) := hg
  have forth : support F G (.inl x) (.inr w.2) := hf
  exact ⟨2, .cons back (.single forth), by simp [weight], by simp [weight]⟩

variable [DecidableEq V]

private theorem viaD {v w : Fin 3 × V}
    (h : ((1 : Matrix (Fin 3 × V) (Fin 3 × V) 𝕜) - tripleF F * tripleG G) w v ≠ 0) :
    Cost F G 1 (.inr v.2) (.inr w.2) := by
  by_cases he : w = v
  · subst w
    exact ⟨0, .nil _, by simp [weight], by simp [weight]⟩
  · apply viaP F G (v := v) (w := w)
    intro hp
    exact h (by simp only [Matrix.sub_apply, Matrix.one_apply, if_neg he, hp, sub_zero])

private abbrev graph (l : ℕ) :=
  support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G))

private theorem edge {a b : Vertex l X V} (h : graph F G l a b) :
    height b ≤ height a + 1 ∧ Cost F G 1 (label a) (label b) := by
  rcases a with a|a <;> rcases b with b|b
  · exact False.elim h
  · rcases a with x|⟨i,v⟩ <;> rcases b with z|⟨j,w⟩ <;>
      simp only [graph, support, sqA, Matrix.of_apply, height, label] at h ⊢
    · exact False.elim (h rfl)
    · split at h
      · exact ⟨by omega, viaF F G (v := w) h⟩
      · exact False.elim (h rfl)
    · split at h
      · exact ⟨by omega, viaG F G (v := v) h⟩
      · exact False.elim (h rfl)
    · split at h
      · exact ⟨by omega, viaD F G (v := v) (w := w) h⟩
      · split at h
        · exact ⟨by omega, viaP F G (v := v) (w := w) h⟩
        · exact False.elim (h rfl)
  · rcases a with z|⟨j,w⟩ <;> rcases b with x|⟨i,v⟩ <;>
      simp only [graph, support, sqB, Matrix.of_apply, height, label] at h ⊢
    · exact False.elim (h rfl)
    · split at h
      · exact ⟨by omega, viaF F G (v := v) h⟩
      · exact False.elim (h rfl)
    · split at h
      · exact ⟨by omega, viaG F G (v := w) h⟩
      · exact False.elim (h rfl)
    · split at h
      · exact ⟨by omega, viaD F G (v := w) (w := v) h⟩
      · split at h
        · exact ⟨by omega, viaP F G (v := w) (w := v) h⟩
        · exact False.elim (h rfl)
  · exact False.elim h

private theorem walk {a b : Vertex l X V} {n : ℕ} (p : Steps (graph F G l) n a b) :
    height b ≤ height a + n ∧ Cost F G n (label a) (label b) := by
  induction p with
  | nil a => exact ⟨by omega, 0, .nil _, by omega, by omega⟩
  | cons h _ ih =>
    obtain ⟨hh, d, u, hu, hu'⟩ := edge F G h
    obtain ⟨hh', e, v, hv, hv'⟩ := ih
    exact ⟨by omega, d + e, u.append v, by omega, by omega⟩

end Projection

open Projection in
/-- A short round trip from the initial block projects to two short walks
with the same endpoints. The bound is 2c − 1 in each direction. -/
theorem project_mutual {𝕜 : Type u} [Field 𝕜] {X V : Type} [Fintype X] [DecidableEq V]
    (l : ℕ) (F : Matrix V X 𝕜) (G : Matrix X V 𝕜) (x : X) (y : Layer l X (Fin 3 × V))
    (h : Mutual (support (sqA l (tripleF F) (tripleG G)) (sqB l (tripleF F) (tripleG G)))
      (2*l+1) (.inl x) y) :
    ∃ (j : Fin (l+1)) (ρ : Fin 3) (v : V),
      y = .inr (j, ρ, v) ∧ Mutual (support F G) (4*l+1) x v := by
  obtain ⟨⟨m, hm, p⟩, ⟨n, hn, q⟩⟩ := h
  obtain ⟨ht, d, r, hd, _⟩ := walk F G p
  rcases y with z | ⟨j, ρ, v⟩
  · simp only [height] at ht
    omega
  · obtain ⟨_, e, s, _, he⟩ := walk F G q
    simp only [label, weight] at hd he
    exact ⟨j, ρ, v, rfl, ⟨d, by omega, r⟩, ⟨e, by omega, s⟩⟩

end TDA
