import CoordLabels
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From triples of literals to contiguous incidence

A fresh variable is indexed by its place in a sorted list of occurrences.
The first block keeps the original clause order, replacing every occurrence
by its positive fresh literal.  The second block is a list of implications
from the fresh variables to the associated old literals.  No hypothesis
excludes repeated literals, tautologies, empty lists or unused variables.
-/

namespace PTG.Coord

open PTG.Clause

abbrev Triples (n m : ℕ) := Fin m → Fin 3 → Lit n

variable {n m : ℕ}

def source (G : Triples n m) : Inc n m := fun c u => ∃ j, G c j = u

/-- The key includes the sign, so opposite signs need not occur together. -/
def key (G : Triples n m) (j : Fin (m * 3)) : Fin n ×ₗ Bool :=
  let a := finProdFinEquiv.symm j
  toLex (G a.1 a.2)

/-- Sorted position to original occurrence. This is an equivalence, even with ties. -/
def occ (G : Triples n m) : Fin (m * 3) ≃ Fin m × Fin 3 :=
  (Tuple.sort (key G)).trans finProdFinEquiv.symm

def old (G : Triples n m) (j : Fin (m * 3)) : Lit n :=
  G (occ G j).1 (occ G j).2

theorem grouped (G : Triples n m) (a b c : Fin (m * 3)) (hab : a ≤ b) (hbc : b ≤ c)
    (he : old G a = old G c) : old G b = old G a := by
  have hm : Monotone (fun j => toLex (old G j)) := Tuple.monotone_sort (key G)
  have h₁ := hm hab
  have h₂ := hm hbc
  change toLex (old G b) ≤ toLex (old G c) at h₂
  rw [← he] at h₂
  exact toLex.injective (le_antisymm h₂ h₁)

/-- Incidence on the two clause blocks and the two variable blocks. -/
def blocks (G : Triples n m) :
    Fin m ⊕ Fin (m * 3) → Fin n ⊕ Fin (m * 3) → Bool → Prop
  | .inl _, .inl _, _ => False
  | .inl c, .inr j, s => s = true ∧ (occ G j).1 = c
  | .inr k, .inl i, s => (i, s) = old G k
  | .inr k, .inr j, s => s = false ∧ j = k

instance blocksDec (G : Triples n m) (a : Fin m ⊕ Fin (m * 3))
    (v : Fin n ⊕ Fin (m * 3)) (s : Bool) : Decidable (blocks G a v s) := by
  cases a <;> cases v <;> unfold blocks <;> infer_instance

/-- The concrete incidence table, including the clause order used by the geometry. -/
def ordered (G : Triples n m) : Inc (n + m * 3) (m + m * 3) :=
  fun c u => blocks G (finSumFinEquiv.symm c) (finSumFinEquiv.symm u.1) u.2

instance orderedDec (G : Triples n m) (c : Fin (m + m * 3)) (u : Lit (n + m * 3)) :
    Decidable (ordered G c u) := by
  unfold ordered
  infer_instance

theorem sum_cases {k l : ℕ} (x : Fin (k + l)) :
    (∃ i, x = Fin.castAdd l i) ∨ (∃ j, x = Fin.natAdd k j) := by
  obtain ⟨i | j, rfl⟩ := (finSumFinEquiv (m := k) (n := l)).surjective x
  · exact .inl ⟨i, rfl⟩
  · exact .inr ⟨j, rfl⟩

/-- Every literal, including the fresh negations, satisfies the interval hypothesis. -/
theorem ordered_contiguous (G : Triples n m) : Contiguous (ordered G) := by
  rintro ⟨v, s⟩ a b c hab hbc ha hc
  rcases sum_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rcases sum_cases a with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · simp [ordered, blocks] at ha
    rcases sum_cases c with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · simp [ordered, blocks] at hc
    rcases sum_cases b with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · change m + x.val ≤ y.val at hab
      omega
    change m + x.val ≤ m + y.val at hab
    change m + y.val ≤ m + z.val at hbc
    simp [ordered, blocks] at ha hc ⊢
    exact ha.trans (grouped G x y z (by omega) (by omega) (ha.symm.trans hc)).symm
  · have e : a = c := by
      rcases sum_cases a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases sum_cases c with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
          simp [ordered, blocks] at ha hc ⊢ <;> grind
    have eb : a = b := le_antisymm hab (e ▸ hbc)
    exact eb ▸ ha

/-- The sign determines the only clause containing a given fresh literal. -/
theorem fresh_once (G : Triples n m) (j : Fin (m * 3)) (s : Bool) (c : Fin (m + m * 3)) :
    ordered G c (Fin.natAdd n j, s) ↔
      c = if s then Fin.castAdd (m * 3) (occ G j).1 else Fin.natAdd m j := by
  rcases sum_cases c with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> cases s <;>
    simp [ordered, blocks, Fin.ext_iff] <;> omega

/-- The literals of one clause, counted without multiplicities. -/
def clauseLits (G : Triples n m) (c : Fin (m + m * 3)) : Finset (Lit (n + m * 3)) :=
  Finset.univ.filter (ordered G c)

theorem first_size (G : Triples n m) (i : Fin m) :
    (clauseLits G (Fin.castAdd (m * 3) i)).card = 3 := by
  let f := fun k : Fin 3 => (Fin.natAdd n ((occ G).symm (i, k)), true)
  have hi : Function.Injective f := by
    intro a b h
    have h' := congrArg (fun x => x.1.val) h
    simp [f] at h'
    have he : (occ G).symm (i, a) = (occ G).symm (i, b) := Fin.ext h'
    exact congrArg Prod.snd ((occ G).symm.injective he)
  have he : clauseLits G (Fin.castAdd (m * 3) i) = Finset.univ.image f := by
    ext ⟨v, s⟩
    simp only [clauseLits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      rcases sum_cases v with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp [ordered, blocks] at h
      · simp [ordered, blocks] at h
        refine ⟨(occ G j).2, ?_⟩
        simp [f, ← h.2, h.1]
    · rintro ⟨k, he⟩
      rw [← he]
      simp [ordered, blocks, f]
  rw [he, Finset.card_image_of_injective _ hi]
  simp

theorem second_size (G : Triples n m) (j : Fin (m * 3)) :
    (clauseLits G (Fin.natAdd m j)).card = 2 := by
  let a := (Fin.castAdd (m * 3) (old G j).1, (old G j).2)
  let b := (Fin.natAdd n j, false)
  have hne : a ≠ b := by
    intro h
    have hv := congrArg (fun x => x.1.val) h
    change (old G j).1.val = n + j.val at hv
    omega
  have he : clauseLits G (Fin.natAdd m j) = {a, b} := by
    ext ⟨v, s⟩
    simp only [clauseLits, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases sum_cases v with ⟨i, rfl⟩ | ⟨k, rfl⟩
      · simp [ordered, blocks] at h
        left
        simp [a, ← h]
      · simp [ordered, blocks] at h
        right
        simp [b, h]
    · rintro (h | h) <;> rw [h] <;> simp [ordered, blocks, a, b]
  rw [he, Finset.card_pair hne]

/-- A clause in the first block is hit by a selected occurrence of that clause. -/
theorem first_block (G : Triples n m) (t : Fin (n + m * 3) → Bool) (c : Fin m) :
    (∃ u, ordered G (Fin.castAdd (m * 3) c) u ∧ t u.1 = u.2) ↔
      ∃ j, (occ G j).1 = c ∧ t (Fin.natAdd n j) = true := by
  constructor
  · rintro ⟨⟨v, s⟩, h, e⟩
    rcases sum_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp [ordered, blocks] at h
    · simp [ordered, blocks] at h
      exact ⟨j, h.2, e.trans h.1⟩
  · rintro ⟨j, hj, ht⟩
    exact ⟨(Fin.natAdd n j, true), by simp [ordered, blocks, hj], ht⟩

/-- A clause in the second block is hit exactly when the implication holds. -/
theorem second_block (G : Triples n m) (t : Fin (n + m * 3) → Bool) (j : Fin (m * 3)) :
    (∃ u, ordered G (Fin.natAdd m j) u ∧ t u.1 = u.2) ↔
      (t (Fin.natAdd n j) = true →
        t (Fin.castAdd (m * 3) (old G j).1) = (old G j).2) := by
  constructor
  · rintro ⟨⟨v, s⟩, h, e⟩ ht
    rcases sum_cases v with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · simp [ordered, blocks] at h
      rw [← h]
      exact e
    · simp [ordered, blocks] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Bool.noConfusion (e.symm.trans ht)
  · intro h
    cases he : t (Fin.natAdd n j) with
    | false => exact ⟨(Fin.natAdd n j, false), by simp [ordered, blocks], he⟩
    | true => exact ⟨(Fin.castAdd (m * 3) (old G j).1, (old G j).2),
        by simp [ordered, blocks], h he⟩

/-- Equisatisfiability, with an explicit extension and restriction of assignments. -/
theorem ordered_sat (G : Triples n m) :
    Satisfiable (ordered G) ↔ Satisfiable (source G) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i => t (Fin.castAdd (m * 3) i), ?_⟩
    intro c
    obtain ⟨j, h, e⟩ := (first_block G t c).mp (ht _)
    refine ⟨old G j, ⟨(occ G j).2, ?_⟩, (second_block G t j).mp (ht _) e⟩
    rw [← h]
    rfl
  · rintro ⟨t, ht⟩
    let mark := fun j => decide (t (old G j).1 = (old G j).2)
    let t' : Fin (n + m * 3) → Bool := fun v => Sum.elim t mark (finSumFinEquiv.symm v)
    refine ⟨t', ?_⟩
    intro c
    rcases sum_cases c with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨u, ⟨k, hk⟩, hu⟩ := ht i
      let j := (occ G).symm (i, k)
      have e : occ G j = (i, k) := (occ G).apply_symm_apply _
      have ho : old G j = u := by simp [old, e, hk]
      exact (first_block G t' i).mpr ⟨j, congrArg Prod.fst e, by simp [t', mark, ho, hu]⟩
    · apply (second_block G t' j).mpr
      simp [t', mark]

theorem ordered_size (n m : ℕ) :
    N (n + m * 3) (m + m * 3) = 3 * n + 17 * m + 3 ∧
    R (n + m * 3) (m + m * 3) = 3 * (n : ℤ) + 17 * m + 5 := by
  unfold R N
  omega

#print axioms grouped
#print axioms ordered_contiguous
#print axioms fresh_once
#print axioms first_size
#print axioms second_size
#print axioms first_block
#print axioms second_block
#print axioms ordered_sat
#print axioms ordered_size

end PTG.Coord
