import ExactDistances
import Mathlib.GroupTheory.Perm.List

/-!
# Equalizing signed occurrence counts

One Boolean variable per occurrence records the truth of that literal.
Implications around a cycle enforce agreement of the signed copies of
each old variable. One-element cycles are allowed. The permutation below
records how to place the two ends of each implication.
-/

namespace PTG.Coord.Fixed

variable {n m : ℕ}

abbrev Copy (m : ℕ) := Fin (m * 3)
abbrev Position (m : ℕ) := Copy m × Fin 3

def occNo (c : Fin m) (i : Fin 3) : Copy m := finProdFinEquiv (c,i)

def signed (G : Triples n m) (j : Copy m) : Lit n :=
  let ci := finProdFinEquiv.symm j
  G ci.1 ci.2

@[simp] theorem signed_occ (G : Triples n m) (c : Fin m) (i : Fin 3) :
    signed G (occNo c i) = G c i := by simp [signed, occNo]

def copies (G : Triples n m) (v : Fin n) :=
  (List.finRange (m*3)).filter fun j => decide ((signed G j).1 = v)

theorem no_repeats (G : Triples n m) (v : Fin n) : (copies G v).Nodup :=
  (List.nodup_finRange _).filter _

@[simp] theorem in_copies (G : Triples n m) (v : Fin n) (j : Copy m) :
    j ∈ copies G v ↔ (signed G j).1 = v := by simp [copies]

def succCopy (G : Triples n m) (j : Copy m) : Copy m :=
  (copies G (signed G j).1).formPerm j

def predCopy (G : Triples n m) (j : Copy m) : Copy m :=
  (copies G (signed G j).1).formPerm.symm j

theorem same_succ (G : Triples n m) (j : Copy m) :
    (signed G (succCopy G j)).1 = (signed G j).1 := by
  rw [← in_copies]
  exact List.formPerm_apply_mem_of_mem (by simp)

theorem same_pred (G : Triples n m) (j : Copy m) :
    (signed G (predCopy G j)).1 = (signed G j).1 := by
  rw [← in_copies]
  apply List.mem_of_formPerm_apply_mem
  simp [predCopy]

def rotation (G : Triples n m) : Equiv.Perm (Copy m) where
  toFun := succCopy G
  invFun := predCopy G
  left_inv j := by rw [predCopy, same_succ, succCopy, Equiv.symm_apply_apply]
  right_inv j := by rw [succCopy, same_pred, predCopy, Equiv.apply_symm_apply]

/-- A forward-closed predicate on one cycle has a constant truth value there. -/
theorem cycle_closed {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (P : α → Prop) (hp : ∀ j ∈ xs, P j → P (xs.formPerm j))
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (h : P a) : P b := by
  have hall (k : ℕ) : (xs.formPerm ^ k) a ∈ xs ∧ P ((xs.formPerm ^ k) a) := by
    induction k with
    | zero => simpa using And.intro ha h
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨List.formPerm_apply_mem_of_mem ih.1, hp _ ih.1 ih.2⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hf⟩ := List.mem_iff_getElem.mp hb
  have hk := (hall (xs.length - i + j)).2
  rw [← he, List.formPerm_pow_apply_getElem xs hn,
    show i + (xs.length-i+j) = j+xs.length by omega] at hk
  simpa only [Nat.add_mod_right, Nat.mod_eq_of_lt hj, hf] using hk

def Propagates (G : Triples n m) (v : Copy m → Bool) : Prop :=
  ∀ j, v j = (signed G j).2 → v (succCopy G j) = (signed G (succCopy G j)).2

theorem coherent (G : Triples n m) {v : Copy m → Bool} (hv : Propagates G v)
    (i j : Copy m) (hij : (signed G i).1 = (signed G j).1) :
    v i = (signed G i).2 → v j = (signed G j).2 := by
  apply cycle_closed (copies G (signed G j).1) (no_repeats _ _)
    (fun k => v k = (signed G k).2) _ ((in_copies _ _ _).mpr hij) (by simp)
  intro k hk h
  have he := (in_copies _ _ _).mp hk
  simpa only [succCopy, he] using hv k h

def BalancedSAT (G : Triples n m) : Prop :=
  ∃ v : Copy m → Bool, (∀ c, ∃ i, v (occNo c i) = true) ∧ Propagates G v

/-- The old variable has value true iff some signed copy is true. -/
theorem balanced_iff (G : Triples n m) : BalancedSAT G ↔ ThreeSAT G := by
  constructor
  · rintro ⟨v, hit, h⟩
    let t := fun x : Fin n => decide (∃ i : Copy m, (signed G i).1 = x ∧ v i = (signed G i).2)
    have ht (j : Copy m) : t (signed G j).1 = true ↔ v j = (signed G j).2 := by
      simp only [t, decide_eq_true_eq]
      exact ⟨fun ⟨i, he, hv⟩ => coherent G h i j he hv, fun hv => ⟨j, rfl, hv⟩⟩
    refine ⟨t, fun c => ?_⟩
    obtain ⟨i, hi⟩ := hit c
    have := ht (occNo c i)
    rw [hi, signed_occ] at this
    refine ⟨i, ?_⟩
    cases he : (G c i).2 <;> simp [he] at this <;> exact this
  · rintro ⟨t, ht⟩
    let v := fun j => decide (t (signed G j).1 = (signed G j).2)
    have hv (j : Copy m) : v j = (signed G j).2 ↔ t (signed G j).1 = true := by
      unfold v
      cases (signed G j).2 <;> cases t (signed G j).1 <;> decide
    refine ⟨v, ?_, ?_⟩
    · intro c
      obtain ⟨i, hi⟩ := ht c
      exact ⟨i, by simp [v, hi]⟩
    · intro j hj
      rw [hv, same_succ]
      exact (hv j).mp hj

/-- Phase zero enters a positive triple. The tail and head of the edge use phases one and two. -/
def shiftHead (G : Triples n m) : Equiv.Perm (Position m) where
  toFun z := (if z.2 = 2 then rotation G z.1 else z.1, z.2)
  invFun z := (if z.2 = 2 then (rotation G).symm z.1 else z.1, z.2)
  left_inv := by rintro ⟨j,k⟩; by_cases h : k = 2 <;> simp [h]
  right_inv := by rintro ⟨j,k⟩; by_cases h : k = 2 <;> simp [h]

def orient (G : Triples n m) : Equiv.Perm (Position m) where
  toFun z := (z.1, if (signed G z.1).2 then Equiv.swap 1 2 z.2 else z.2)
  invFun z := (z.1, if (signed G z.1).2 then Equiv.swap 1 2 z.2 else z.2)
  left_inv := by rintro ⟨j,k⟩; cases he : (signed G j).2 <;> simp [he]
  right_inv := by rintro ⟨j,k⟩; cases he : (signed G j).2 <;> simp [he]

/-- The formula is now represented by this permutation of 9m places. -/
def wiring (G : Triples n m) : Equiv.Perm (Position m) := (shiftHead G).trans (orient G)

def polarity (i : Fin 3) : Bool := decide (i ≠ 2)

def wanted (v : Copy m → Bool) (z : Position m) : Prop :=
  v z.1 = polarity z.2

theorem wanted_zero (G : Triples n m) (v : Copy m → Bool) (j : Copy m) :
    wanted v (wiring G (j,0)) ↔ v j = true := by
  cases h : (signed G j).2 <;>
    simp [wanted, wiring, shiftHead, orient, polarity, h, Equiv.swap_apply_def]

theorem wanted_one (G : Triples n m) (v : Copy m → Bool) (j : Copy m) :
    wanted v (wiring G (j,1)) ↔ v j ≠ (signed G j).2 := by
  cases h : (signed G j).2 <;>
    simp [wanted, wiring, shiftHead, orient, polarity, h]

theorem wanted_two (G : Triples n m) (v : Copy m → Bool) (j : Copy m) :
    wanted v (wiring G (j,2)) ↔ v (succCopy G j) = (signed G (succCopy G j)).2 := by
  cases h : (signed G (succCopy G j)).2 <;>
    simp [wanted, wiring, shiftHead, orient, rotation, polarity, h]

#print axioms same_succ
#print axioms cycle_closed
#print axioms coherent
#print axioms balanced_iff
#print axioms wiring
#print axioms wanted_zero
#print axioms wanted_one
#print axioms wanted_two

end PTG.Coord.Fixed
