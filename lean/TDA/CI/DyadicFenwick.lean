import TDA.CI.Dyadic
import Mathlib.Data.Nat.MaxPowDiv

/-!
# Dyadic index maps in the manuscript's coordinates

The nonzero residues are represented by the integers 1 through 2^k−1.  The
functions below use precisely the update and query endpoints from §2.  Their
matrices agree, up to a permutation of auxiliary labels, with one step of the
block recursion in `TDA.CI.Dyadic`.  This identifies the concrete matrices over
every field, including characteristic two.
-/

namespace TDA

universe u

namespace Dyadic

open Matrix

noncomputable section

variable {k : ℕ}

/-- Auxiliary labels, omitting the root 0 of the cycle. -/
abbrev Aux (k : ℕ) := { x : Site k // x ≠ 0 }

/-- Omitting the root leaves `2 ^ k - 1` auxiliary labels. -/
lemma aux_card (k : ℕ) : Fintype.card (Aux k) = 2 ^ k - 1 := by
  simp [Aux, ZMod.card]

/-- The low bit of the positive representative, interpreted in the cycle. -/
def lowBit (a : Aux k) : Site k := 2 ^ padicValNat 2 a.val.val

/-- Advance by the low bit, identifying the update root with site zero. -/
def update (a : Aux k) : Site k := a.val + lowBit a

/-- Move back by the low bit to the preceding Fenwick query endpoint. -/
def query (a : Aux k) : Site k := a.val - lowBit a

/-- Column a sends a unit vector to e_a − e_{update(a)}. -/
def fenwickC (𝕜 : Type u) [Field 𝕜] (k : ℕ) : Matrix (Site k) (Aux k) 𝕜 :=
  Matrix.of fun i a =>
    (if i = a.val then 1 else 0) - (if i = update a then 1 else 0)

/-- Row a takes the difference between coordinates a and query(a). -/
def fenwickH (𝕜 : Type u) [Field 𝕜] (k : ℕ) : Matrix (Aux k) (Site k) 𝕜 :=
  Matrix.of fun a j =>
    (if j = a.val then 1 else 0) - (if j = query a then 1 else 0)

private lemma split_zero (k : ℕ) : (0 : Site (k+1)) = splitCycle k (.inl 0) := by
  simp [splitCycle_even, evenSite]

private def indexMap (k : ℕ) : Aux k ⊕ Site k → Aux (k+1)
  | .inl a => ⟨splitCycle k (.inl a.val), by rw [split_zero k]; simp [a.property]⟩
  | .inr x => ⟨splitCycle k (.inr x), by rw [split_zero k]; simp⟩

/-- The old labels become the nonzero even residues. New labels are odd. -/
def splitAux (k : ℕ) : Aux k ⊕ Site k ≃ Aux (k+1) :=
  Equiv.ofBijective (indexMap k) <| (Fintype.bijective_iff_injective_and_card _).mpr <| by
    constructor
    · intro s t h
      have he := congrArg Subtype.val h
      rcases s with a | x <;> rcases t with b | y <;>
        simp [indexMap, Subtype.val_inj] at he ⊢ <;> exact he
    · rw [Fintype.card_sum, aux_card, aux_card, ZMod.card, pow_succ]
      have hp : 0 < 2^k := Nat.pow_pos (by decide)
      omega

/-- An old auxiliary label maps to the even site at twice its index. -/
lemma splitAux_even (a : Aux k) :
    (splitAux k (.inl a)).val = splitCycle k (.inl a.val) := rfl

/-- The new label for site `x` maps to the odd site following its even image. -/
lemma splitAux_odd (x : Site k) :
    (splitAux k (.inr x)).val = splitCycle k (.inr x) := rfl

/-- The low bit doubles when an old auxiliary label is embedded as an even label. -/
lemma lowBit_even (a : Aux k) : lowBit (splitAux k (.inl a)) = evenSite (lowBit a) := by
  have h : a.val.val ≠ 0 := (ZMod.val_eq_zero _).not.mpr a.property
  rw [lowBit, splitAux_even, splitCycle_even, evenSite_val,
    padicValNat_base_mul (by decide) h, lowBit, evenSite_pow]

/-- Every newly inserted odd label has low bit one. -/
lemma lowBit_odd (x : Site k) : lowBit (splitAux k (.inr x)) = 1 := by
  have h : ¬ 2 ∣ 2 * x.val + 1 := by omega
  rw [lowBit, splitAux_odd, splitCycle_odd, oddSite_val, padicValNat,
    Nat.maxPowDvdDiv_of_not_dvd h]
  exact pow_zero _

/-- The update of an even label is the even image of its old update. -/
lemma update_even (a : Aux k) :
    update (splitAux k (.inl a)) = splitCycle k (.inl (update a)) := by
  rw [update, lowBit_even, splitAux_even, splitCycle_even, splitCycle_even, update, evenSite_add]

/-- The query of an even label is the even image of its old query. -/
lemma query_even (a : Aux k) :
    query (splitAux k (.inl a)) = splitCycle k (.inl (query a)) := by
  rw [query, lowBit_even, splitAux_even, splitCycle_even, splitCycle_even,
    sub_eq_iff_eq_add, ← evenSite_add, query, sub_add_cancel]

/-- An odd label updates to the next even site. -/
lemma update_odd (x : Site k) :
    update (splitAux k (.inr x)) = splitCycle k (.inl (x + 1)) := by
  rw [update, splitAux_odd, lowBit_odd, next_odd]

/-- An odd label queries the preceding even site. -/
lemma query_odd (x : Site k) :
    query (splitAux k (.inr x)) = splitCycle k (.inl x) := by
  rw [query, splitAux_odd, lowBit_odd, ← next_even, add_sub_cancel_right]

/-- Ordering the update columns by old and new labels recovers `doubleC`. -/
lemma fenwickC_split (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    (fenwickC 𝕜 (k+1)).submatrix id (splitAux k) = doubleC (fenwickC 𝕜 k) := by
  ext i a
  obtain ⟨x, rfl⟩ := (splitCycle k).surjective i
  rcases x with x | x <;> rcases a with a | a <;>
    simp [fenwickC, blockC, Matrix.one_apply, update_even, update_odd,
      splitAux_even, splitAux_odd]

/-- Ordering the query rows by old and new labels recovers `doubleH`. -/
lemma fenwickH_split (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    (fenwickH 𝕜 (k+1)).submatrix (splitAux k) id = doubleH (fenwickH 𝕜 k) := by
  ext a j
  obtain ⟨x, rfl⟩ := (splitCycle k).surjective j
  rcases x with x | x <;> rcases a with a | a <;>
    simp [fenwickH, blockH, Matrix.one_apply, query_even, query_odd,
      splitAux_even, splitAux_odd, eq_comm]

private structure Valid {𝕜 : Type u} [Field 𝕜] {I : Type} [Fintype I]
    (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜) : Prop where
  factor : C * H = 1 - shift 𝕜 k
  jump : ∀ x y a, H a x ≠ 0 → C y a ≠ 0 → Jump x y
  direct : ∀ a, ∃ x, H a x ≠ 0 ∧ C x a ≠ 0
  cross : CrossInv C H

private lemma valid_reindex {𝕜 : Type u} [Field 𝕜] {I J : Type} [Fintype I] [Fintype J]
    {C : Matrix (Site k) J 𝕜} {H : Matrix J (Site k) 𝕜}
    (e : I ≃ J) (p : Valid (C.submatrix id e) (H.submatrix e id)) :
    Valid C H := by
  have hf := p.factor
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at hf
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro x y a
    obtain ⟨a, rfl⟩ := e.surjective a
    exact p.jump x y a
  · intro a
    obtain ⟨a, rfl⟩ := e.surjective a
    exact p.direct a
  · intro a
    obtain ⟨a, rfl⟩ := e.surjective a
    rcases p.cross a with ⟨b, hab, hba⟩ | hx
    · exact Or.inl ⟨e b, by simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using hab,
        by simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using hba⟩
    · exact Or.inr hx

private lemma fenwick_valid (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    Valid (fenwickC 𝕜 k) (fenwickH 𝕜 k) := by
  induction k with
  | zero =>
    haveI : Subsingleton (Site 0) := ZMod.subsingleton_iff.mpr (by simp)
    haveI : IsEmpty (Aux 0) := ⟨fun a => a.property (Subsingleton.elim _ _)⟩
    refine ⟨?_, fun _ _ a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a⟩
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim i j,
      Subsingleton.elim (j + 1) j]
  | succ k ih =>
    apply valid_reindex (splitAux k)
    rw [fenwickC_split, fenwickH_split]
    exact ⟨double_factor _ _ ih.factor, double_jump _ _ ih.jump, double_direct _ _ ih.direct,
      double_cross _ _ ih.cross⟩

/-- Equation CH = I − J for the exact cyclic Fenwick formulas. -/
theorem fenwick_factor (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    fenwickC 𝕜 k * fenwickH 𝕜 k = 1 - shift 𝕜 k := (fenwick_valid 𝕜 k).factor

/-- The seed with the literal coefficient formulas used in §§2 and 4. -/
def fenwickSeed (𝕜 : Type u) [Field 𝕜] (k : ℕ) : Seed 𝕜 k (Aux k) where
  C := fenwickC 𝕜 k
  H := fenwickH 𝕜 k
  factor i j := by rw [fenwick_factor, Matrix.sub_apply, Matrix.one_apply, shift_apply]
  jump := (fenwick_valid 𝕜 k).jump
  direct := (fenwick_valid 𝕜 k).direct
  cross hk a := ((fenwick_valid 𝕜 k).cross a).resolve_right (by rintro ⟨h1, _⟩; omega)

end

end Dyadic

/-- Specialize the existence statement to the manuscript's auxiliary labels
and index maps. -/
theorem fenwick_seed_exists (𝕜 : Type u) [Field 𝕜] (k : ℕ) (_hk : 0 < k) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 2^k - 1 ∧ Nonempty (Seed 𝕜 k I) :=
  ⟨Dyadic.Aux k, inferInstance, Dyadic.aux_card k, ⟨Dyadic.fenwickSeed 𝕜 k⟩⟩

end TDA
