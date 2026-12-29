import ThinPosets

/-!
# Descent of thin isomorphisms across any embedding of fields

Choose one representative of each orbit of the nonzero ground scalars
acting on the extension. A homogeneous function taking each representative
to one descends the scalar intertwining equations simultaneously. There is
no assumption of connectedness in this argument.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical

variable {K L P : Type*} [Field K] [Field L] (φ : K →+* L)

/-- A homogeneous function, with no additivity requirement. -/
theorem exists_homogeneous_nonvanishing :
    ∃ g : L → K, (∀ x, x ≠ 0 → g x ≠ 0) ∧ ∀ t x, g (φ t * x) = t * g x := by
  let S : Setoid L :=
    { r := fun x y => ∃ t : K, t ≠ 0 ∧ φ t * x = y
      iseqv := by
        constructor
        · exact fun x => ⟨1, one_ne_zero, by rw [map_one, one_mul]⟩
        · rintro x y ⟨t, ht, rfl⟩
          refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul]
        · rintro x y z ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩
          exact ⟨s * t, mul_ne_zero hs ht, by rw [map_mul, mul_assoc]⟩ }
  let rep (x : L) : L := (Quotient.mk S x).out
  have hv (x : L) : ∃ t : K, t ≠ 0 ∧ φ t * rep x = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  choose c hc hd using hv
  refine ⟨fun x => if x = 0 then 0 else c x, fun x hx => by simpa only [if_neg hx] using hc x, ?_⟩
  intro t x
  by_cases hx : x = 0
  · simp [hx]
  by_cases ht : t = 0
  · simp [ht]
  have hn : φ t * x ≠ 0 := mul_ne_zero ((map_ne_zero φ).mpr ht) hx
  simp only [if_neg hn, if_neg hx]
  have hq : Quotient.mk S x = Quotient.mk S (φ t * x) := Quotient.sound ⟨t, ht, rfl⟩
  have he : rep x = rep (φ t * x) := congrArg Quotient.out hq
  have hr : rep x ≠ 0 := fun hz => hx (by rw [← hd x, hz, mul_zero])
  apply φ.injective
  apply mul_right_cancel₀ hr
  rw [map_mul, mul_assoc, hd x, he, hd]

namespace Diagram

variable [PartialOrder P] (A B : Diagram P K)

/-- Base change of the chosen scalar coordinates. -/
def extendField : Diagram P L where
  occupied := A.occupied
  value p q := φ (A.value p q)
  identity p := by rw [A.identity]; split <;> simp
  compose hpq hqr := by rw [A.compose hpq hqr, map_mul]

theorem extend_active :
    active (A.extendField φ).arrows.entries = active A.arrows.entries := by
  ext e
  cases e with
  | inl p => simp [active, QuiverData.entries, arrows, extendField]
  | inr e =>
    change (φ (A.value _ _) ≠ 0) ↔ A.value _ _ ≠ 0
    exact map_ne_zero φ

theorem extend_connected : (A.extendField φ).Connected ↔ A.Connected := by
  unfold Connected QuiverData.Connected
  rw [extend_active]

/-- Invertible intertwiners on the occupied one-dimensional spaces
exist after base change if and only if they exist before it. -/
theorem extend_isomorphic :
    (A.extendField φ).Isomorphic (B.extendField φ) ↔ A.Isomorphic B := by
  constructor
  · rintro ⟨ho, u, hu, hf⟩
    obtain ⟨g, hg, he⟩ := exists_homogeneous_nonvanishing φ
    refine ⟨ho, fun p => g (u p), fun p => hg _ (hu p), ?_⟩
    intro p q hpq
    have heq : u q * φ (A.value p q) = φ (B.value p q) * u p := hf p q hpq
    rw [mul_comm, ← he, ← he, mul_comm (φ (A.value p q)), heq]
  · rintro ⟨ho, u, hu, hf⟩
    refine ⟨ho, fun p => φ (u p), fun p => (map_ne_zero φ).mpr (hu p), ?_⟩
    intro p q hpq
    change φ (u q) * φ (A.value p q) = φ (B.value p q) * φ (u p)
    rw [← map_mul, ← map_mul, hf p q hpq]

end Diagram

end

#print axioms exists_homogeneous_nonvanishing
#print axioms Diagram.extend_active
#print axioms Diagram.extend_connected
#print axioms Diagram.extend_isomorphic

end TensorTDA.Thin
