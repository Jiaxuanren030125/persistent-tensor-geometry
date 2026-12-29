import CellMap

/-!
# A length-two resolution with explicit zero continuation
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic TensorTDA.Cubic.FiniteSource

variable {K E Q : Type*} [Field K] [AddCommGroup E] [Module K E] [Lattice Q]
    {A₀ A₁ A₂ : Type}

def Labels (I J H : Type) : ℕ → Type
  | 0 => I
  | 1 => J
  | 2 => H
  | _ + 3 => Empty

instance labelsFinite [Fintype A₀] [Fintype A₁] [Fintype A₂] : ∀ n, Fintype (Labels A₀ A₁ A₂ n)
  | 0 => inferInstanceAs (Fintype A₀)
  | 1 => inferInstanceAs (Fintype A₁)
  | 2 => inferInstanceAs (Fintype A₂)
  | _ + 3 => inferInstanceAs (Fintype Empty)

theorem stop (I J H : Type) (n : ℕ) (h : 3 ≤ n) : IsEmpty (Labels I J H n) := by
  match n with
  | 0 | 1 | 2 => omega
  | _ + 3 => exact inferInstanceAs (IsEmpty Empty)

theorem count_labels (I J H : Type) [Fintype I] [Fintype J] [Fintype H] :
    (∑ n ∈ Finset.range 3, Fintype.card (Labels I J H n)) =
      Fintype.card I + Fintype.card J + Fintype.card H := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  rfl

def grades (u₀ : A₀ → Q) (u₁ : A₁ → Q) (u₂ : A₂ → Q) :
    ∀ n, Labels A₀ A₁ A₂ n → Q
  | 0 => u₀
  | 1 => u₁
  | 2 => u₂
  | _ + 3 => Empty.elim

theorem grades_le {u₀ : A₀ → Q} {u₁ : A₁ → Q} {u₂ : A₂ → Q} {a : Q}
    (h₀ : ∀ i, u₀ i ≤ a) (h₁ : ∀ i, u₁ i ≤ a) (h₂ : ∀ i, u₂ i ≤ a) :
    ∀ n i, grades u₀ u₁ u₂ n i ≤ a
  | 0 => h₀
  | 1 => h₁
  | 2 => h₂
  | _ + 3 => fun i => Empty.elim i

variable {F : Type*} [AddCommGroup F] [Module K F]

def nullMap (a : Q) (X : Q × Q →o Submodule K E) (Y : Q × Q →o Submodule K F) :
    FiniteSource.Map a X Y where
  linear _ := 0
  natural := by intro p q h x; simp

section Maps

variable [Fintype A₀] [Fintype A₁] [Fintype A₂] {a : Q} {M : Presentation K E Q}
    {u₀ v₀ : A₀ → Q} {u₁ v₁ : A₁ → Q} {u₂ v₂ : A₂ → Q}
    (d : FiniteSource.Map a (principalSpace K u₁ v₁) (principalSpace K u₀ v₀))
    (e : FiniteSource.Map a (principalSpace K u₂ v₂) (principalSpace K u₁ v₁))
    (f : FiniteSource.Map a (principalSpace K u₀ v₀) (intersectionSpace M))

def differentials : ∀ n, FiniteSource.Map a
    (principalSpace K (grades u₀ u₁ u₂ (n+1)) (grades v₀ v₁ v₂ (n+1)))
    (principalSpace K (grades u₀ u₁ u₂ n) (grades v₀ v₁ v₂ n))
  | 0 => d
  | 1 => e
  | _ + 2 => nullMap _ _ _

/-- Assemble an augmented complex with its injectivity at the left end
and no labels in degrees above two. -/
def assemble (h₀ : ∀ i, u₀ i ≤ a) (h₁ : ∀ i, u₁ i ≤ a) (h₂ : ∀ i, u₂ i ≤ a)
    (hs : ∀ z, Function.Surjective (f.linear z))
    (ha : ∀ z, Function.Exact (d.linear z) (f.linear z))
    (hb : ∀ z, Function.Exact (e.linear z) (d.linear z))
    (hi : ∀ z, Function.Injective (e.linear z)) :
    FiniteSource.Resolution a M (grades u₀ u₁ u₂) (grades v₀ v₁ v₂) where
  finiteBirth := grades_le h₀ h₁ h₂
  d := differentials d e
  aug := f
  onto := hs
  exactAug := ha
  exactSucc := by
    intro n z
    match n with
    | 0 => exact hb z
    | 1 =>
      intro x
      change e.linear z x = 0 ↔ ∃ _w, (0 : principalSpace K u₂ v₂ (point z)) = x
      exact ⟨fun h => ⟨0, hi z ((map_zero _).trans h.symm)⟩,
        by rintro ⟨_, rfl⟩; exact map_zero _⟩
    | n + 2 =>
      intro x
      constructor
      · intro _
        refine ⟨0, Subtype.ext ?_⟩
        funext i
        exact Empty.elim i
      · intro _
        rfl

end Maps

#print axioms stop
#print axioms count_labels
#print axioms grades_le
#print axioms differentials
#print axioms assemble

end TensorTDA.Cell
