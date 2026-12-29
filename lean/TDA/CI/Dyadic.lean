import TDA.CI.Seed
import Mathlib.Data.Matrix.Block

namespace TDA

/-!
The dyadic splitting in §2 can be read recursively.  At scale k+1 the even sites
are the old cycle, and there is one new auxiliary label for every odd site.  A
new column runs from this midpoint to its successor, and the corresponding row
compares it to its predecessor.  The resulting products are 2×2 block identities.
-/

namespace Dyadic

open Matrix

noncomputable section

universe u
variable {𝕜 : Type u} [Field 𝕜] {k : ℕ} {I : Type}

/-- Double the integer representative.  This is an additive embedding of cycles. -/
def evenSite (x : Site k) : Site (k+1) := ↑(2 * x.val)

/-- The even site has least nonnegative representative `2 * x.val`. -/
lemma evenSite_val (x : Site k) : (evenSite x).val = 2 * x.val := by
  apply ZMod.val_natCast_of_lt
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)

/-- The odd site after the image of `x` has representative `2 * x.val + 1`. -/
lemma oddSite_val (x : Site k) : (evenSite x + 1).val = 2 * x.val + 1 := by
  rw [evenSite, ← Nat.cast_add_one]
  apply ZMod.val_natCast_of_lt
  rw [pow_succ']
  have hx := x.val_lt
  omega

private lemma evenSite_nat (n : ℕ) :
    evenSite (n : Site k) = ↑(2 * n) := by
  have he : (n : Site k).val ≡ n [MOD 2^k] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _)
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  rw [pow_succ']
  exact he.mul_left' 2

/-- Doubling respects addition on the two cycles. -/
lemma evenSite_add (x y : Site k) :
    evenSite (x + y) = evenSite x + evenSite y := by
  have he : (↑(x.val + y.val) : Site k) = x + y := by simp
  rw [← he, evenSite_nat, mul_add, Nat.cast_add]
  rfl

/-- Advancing one site in the old cycle advances its image by two sites. -/
lemma evenSite_succ (x : Site k) :
    evenSite (x + 1) = evenSite x + 1 + 1 := by
  rw [evenSite_add, add_assoc]
  congr 1
  simpa [one_add_one_eq_two] using (evenSite_nat (k := k) 1)

/-- Doubling a jump of length `2 ^ r` gives a jump of length `2 ^ (r + 1)`. -/
lemma evenSite_pow (r : ℕ) :
    evenSite ((2 : Site k) ^ r) = 2 ^ (r+1) := by
  simpa [pow_succ'] using (evenSite_nat (k := k) (2^r))

private def encode : Site k ⊕ Site k → Site (k+1) :=
  Sum.elim evenSite (fun x => evenSite x + 1)

private lemma encode_injective (k : ℕ) : Function.Injective (encode (k := k)) := by
  intro s t he
  have hv := congrArg ZMod.val he
  rcases s with x | x <;> rcases t with y | y <;>
    simp only [encode, Sum.elim_inl, Sum.elim_inr, evenSite_val, oddSite_val] at hv
  · exact congrArg Sum.inl (ZMod.val_injective _ (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (ZMod.val_injective _ (by omega))

/-- Identify two copies of the old cycle with the even and odd sites of the doubled cycle. -/
def splitCycle (k : ℕ) : Site k ⊕ Site k ≃ Site (k+1) :=
  Equiv.ofBijective encode <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨encode_injective k, by rw [Fintype.card_sum, ZMod.card, ZMod.card, pow_succ, mul_two]⟩

/-- The first copy maps to the even sites by doubling. -/
lemma splitCycle_even (x : Site k) : splitCycle k (.inl x) = evenSite x := rfl

/-- The second copy maps to the odd sites immediately after their even partners. -/
lemma splitCycle_odd (x : Site k) : splitCycle k (.inr x) = evenSite x + 1 := rfl

/-- The successor of an even site is the odd site with the same old index. -/
lemma next_even (x : Site k) : splitCycle k (.inl x) + 1 = splitCycle k (.inr x) := rfl

/-- The successor of an odd site is the even site at the next old index. -/
lemma next_odd (x : Site k) :
    splitCycle k (.inr x) + 1 = splitCycle k (.inl (x + 1)) := (evenSite_succ x).symm

/-- The cyclic successor matrix. -/
def shift (𝕜 : Type u) [Field 𝕜] (k : ℕ) : Matrix (Site k) (Site k) 𝕜 :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- Column `j` of the shift matrix has its unique unit entry in row `j + 1`. -/
@[simp] lemma shift_apply (i j : Site k) :
    shift 𝕜 k i j = if i = j + 1 then 1 else 0 := rfl

private lemma mul_shift (H : Matrix I (Site k) 𝕜) (a : I) (x : Site k) :
    (H * shift 𝕜 k) a x = H a (x + 1) := by
  simp [Matrix.mul_apply]

/-- Add one column per odd site, with +1 there and −1 at its even successor. -/
def blockC (C : Matrix (Site k) I 𝕜) :
    Matrix (Site k ⊕ Site k) (I ⊕ Site k) 𝕜 :=
  Matrix.fromBlocks C (-(shift 𝕜 k)) 0 1

/-- Extend the query matrix by rows comparing each odd site to its even predecessor. -/
def blockH (H : Matrix I (Site k) 𝕜) :
    Matrix (I ⊕ Site k) (Site k ⊕ Site k) 𝕜 :=
  Matrix.fromBlocks H 0 (-1) 1

/-- Reindex the rows of `blockC` in cyclic order on the doubled cycle. -/
def doubleC (C : Matrix (Site k) I 𝕜) :
    Matrix (Site (k+1)) (I ⊕ Site k) 𝕜 :=
  (blockC C).submatrix (splitCycle k).symm id

/-- Reindex the columns of `blockH` in cyclic order on the doubled cycle. -/
def doubleH (H : Matrix I (Site k) 𝕜) :
    Matrix (I ⊕ Site k) (Site (k+1)) 𝕜 :=
  (blockH H).submatrix id (splitCycle k).symm

/-- Evaluating the doubled update matrix at a split site recovers the block entry. -/
@[simp] lemma doubleC_apply (C : Matrix (Site k) I 𝕜)
    (x : Site k ⊕ Site k) (a : I ⊕ Site k) :
    doubleC C (splitCycle k x) a = blockC C x a := by
  simp [doubleC]

/-- Evaluating the doubled query matrix at a split site recovers the block entry. -/
@[simp] lemma doubleH_apply (H : Matrix I (Site k) 𝕜)
    (a : I ⊕ Site k) (x : Site k ⊕ Site k) :
    doubleH H a (splitCycle k x) = blockH H a x := by
  simp [doubleH]

/-- If `CH = I − J`, the doubled product in parity order has blocks `[[I, −J], [−I, I]]`. -/
lemma doubleCH [Fintype I] (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜)
    (h : C * H = 1 - shift 𝕜 k) (x y : Site k ⊕ Site k) :
    (doubleC C * doubleH H) (splitCycle k x) (splitCycle k y) =
    (Matrix.fromBlocks (1 : Matrix (Site k) (Site k) 𝕜) (-shift 𝕜 k) (-1) 1) x y := by
  have he : (doubleC C * doubleH H) (splitCycle k x) (splitCycle k y) =
      (blockC C * blockH H) x y := by
    simp only [Matrix.mul_apply, doubleC_apply, doubleH_apply]
  rw [he]
  simp [blockC, blockH, Matrix.fromBlocks_multiply, h]

/-- In old and new label order, the doubled product has blocks `[[HC, −HJ], [−C, J + I]]`. -/
lemma doubleHC (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜) :
    doubleH H * doubleC C =
    Matrix.fromBlocks (H * C) (-(H * shift 𝕜 k)) (-C) (shift 𝕜 k + 1) := by
  unfold doubleH doubleC
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  simp [blockH, blockC, Matrix.fromBlocks_multiply]

/-- The block extension preserves the cyclic difference identity `CH = I − J`. -/
lemma double_factor [Fintype I] (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜)
    (h : C * H = 1 - shift 𝕜 k) :
    doubleC C * doubleH H = 1 - shift 𝕜 (k+1) := by
  ext i j
  obtain ⟨x, rfl⟩ := (splitCycle k).surjective i
  obtain ⟨y, rfl⟩ := (splitCycle k).surjective j
  rw [doubleCH C H h]
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Matrix.one_apply, next_even, next_odd]

private lemma double_jump_aux {x y : Site k} (p : Jump x y) :
    Jump (evenSite x) (evenSite y) := by
  rcases p with rfl | ⟨r, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨r + 1, by rw [evenSite_add, evenSite_pow]⟩

/-- Doubling preserves the restriction to zero or power-of-two increments. -/
lemma double_jump (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜)
    (p : ∀ x y a, H a x ≠ 0 → C y a ≠ 0 → Jump x y)
    (i j : Site (k+1)) (a : I ⊕ Site k)
    (hi : doubleH H a i ≠ 0) (hj : doubleC C j a ≠ 0) : Jump i j := by
  obtain ⟨x, rfl⟩ := (splitCycle k).surjective i
  obtain ⟨y, rfl⟩ := (splitCycle k).surjective j
  rw [doubleH_apply] at hi
  rw [doubleC_apply] at hj
  rcases a with a | a
  · rcases x with x | x <;> rcases y with y | y <;>
      simp [blockH, blockC] at hi hj
    exact double_jump_aux (p x y a hi hj)
  · rcases x with x | x <;> rcases y with y | y <;>
      simp [blockH, blockC, Matrix.one_apply] at hi hj <;>
      subst x <;> subst y
    · exact Or.inr ⟨1, by rw [splitCycle_even, splitCycle_even, evenSite_succ, add_assoc,
                              one_add_one_eq_two, pow_one]⟩
    · exact Or.inr ⟨0, by rw [pow_zero, next_even]⟩
    · exact Or.inr ⟨0, by rw [pow_zero, next_odd]⟩
    · exact Or.inl rfl

/-- After doubling, each auxiliary label still has a site joined to it in both directions. -/
lemma double_direct (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜)
    (p : ∀ a, ∃ x, H a x ≠ 0 ∧ C x a ≠ 0)
    (a : I ⊕ Site k) : ∃ x, doubleH H a x ≠ 0 ∧ doubleC C x a ≠ 0 := by
  rcases a with a | a
  · obtain ⟨x, h, g⟩ := p a
    exact ⟨splitCycle k (.inl x), by simpa [blockH] using h, by simpa [blockC] using g⟩
  · exact ⟨splitCycle k (.inr a), by simp [blockH], by simp [blockC]⟩

/-- In the two-site cycle the sole auxiliary label may lack a nonzero diagonal
entry of HC in characteristic two.  In that case remember the adjacent sites
that give a reciprocal pair when the cycle is next subdivided. -/
def CrossInv (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜) : Prop :=
  ∀ a, (∃ b, (H * C) a b ≠ 0 ∧ (H * C) b a ≠ 0) ∨
    k = 1 ∧ ∃ x, C x a ≠ 0 ∧ H a (x + 1) ≠ 0

/-- The reciprocal-entry invariant for `HC` is preserved when the cycle doubles. -/
lemma double_cross (C : Matrix (Site k) I 𝕜) (H : Matrix I (Site k) 𝕜)
    (p : CrossInv C H) : CrossInv (doubleC C) (doubleH H) := by
  rintro (a|x)
  · left
    rcases p a with ⟨b, hab, hba⟩ | ⟨_, x, hC, hH⟩
    · exact ⟨.inl b, by simpa [doubleHC] using hab, by simpa [doubleHC] using hba⟩
    · exact ⟨.inr x, by simpa [doubleHC, mul_shift] using hH, by simpa [doubleHC] using hC⟩
  · by_cases hk : k = 0
    · subst k
      right
      haveI : Subsingleton (Site 0) := ZMod.subsingleton_iff.mpr (by simp)
      have h : x + 1 = x := Subsingleton.elim _ _
      exact ⟨rfl, splitCycle 0 (.inr x), by simp [blockC], by simp [next_odd, h, blockH]⟩
    · left
      haveI : Nontrivial (Site k) :=
        ZMod.nontrivial_iff.mpr (ne_of_gt (one_lt_pow₀ (by decide) hk))
      have h : x ≠ x + 1 := by simp
      exact ⟨.inr x, by simp [doubleHC, h], by simp [doubleHC, h]⟩

private lemma seed_and_cross (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 2 ^ k - 1 ∧
      ∃ S : Seed 𝕜 k I, CrossInv S.C S.H := by
  induction k with
  | zero =>
    haveI : Subsingleton (Site 0) := ZMod.subsingleton_iff.mpr (by simp)
    refine ⟨Empty, inferInstance, by simp, ⟨0, 0, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j
      simp [Subsingleton.elim i j, Subsingleton.elim (j + 1) j]
    · exact fun _ _ a => nomatch a
    · exact fun a => nomatch a
    · exact fun _ a => nomatch a
    · exact fun a => nomatch a
  | succ k ih =>
    obtain ⟨I, inst, hI, s, h⟩ := ih
    have hc := double_cross s.C s.H h
    have hf : s.C * s.H = 1 - shift 𝕜 k := by
      ext i j
      simp only [s.factor, Matrix.sub_apply, Matrix.one_apply, shift_apply]
    refine ⟨I ⊕ Site k, inferInstance, ?_, ⟨doubleC s.C, doubleH s.H, ?_,
      double_jump _ _ s.jump, double_direct _ _ s.direct, ?_⟩, hc⟩
    · rw [Fintype.card_sum, hI, ZMod.card, pow_succ]
      have hp : 0 < 2^k := Nat.pow_pos (by decide)
      omega
    · intro i j
      rw [double_factor _ _ hf, Matrix.sub_apply, Matrix.one_apply, shift_apply]
    · intro hk a
      exact (hc a).resolve_right (by rintro ⟨h1, _⟩; omega)

end

end Dyadic

universe u

/-- The one-coordinate system of §2, including the reciprocal entries of HC
needed in §4.  The auxiliary type has one fewer label than there are sites. -/
theorem seed_exists (𝕜 : Type u) [Field 𝕜] (k : ℕ) (_hk : 0 < k) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 2^k - 1 ∧ Nonempty (Seed 𝕜 k I) := by
  obtain ⟨I, inst, hI, s, _⟩ := Dyadic.seed_and_cross 𝕜 k
  exact ⟨I, inst, hI, ⟨s⟩⟩

end TDA
