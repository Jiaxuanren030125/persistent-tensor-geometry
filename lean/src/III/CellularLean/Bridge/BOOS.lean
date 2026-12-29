import Bridge.CellPresentation
import Bridge.ChangeTarget

/-!
# Cubic comparison for the first two ordinary free terms

All labels retain multiplicity. The maximum over finite degree sets is
attained in degrees 0, 1 and 2. The input only uses the presentation
part of an ordinary resolution and right minimality for the rank-exact
resolution. Existence of a rank-exact resolution of the stated size
is proved separately, with no minimality assumption.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic

variable {K E G H : Type*} [Field K] [AddCommGroup E] [Module K E]
    {M : Presentation K E Plane}

namespace FreePresentation

variable [Fintype G] [Fintype H] {s : G → ℝ × ℝ} {t : H → ℝ × ℝ}

/-- A small rank-exact resolution of the original presented module. -/
theorem construct (F : FreePresentation M s t) :
    ∃ (I J L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L)
      (u v : ∀ i, Labels I J L i → Plane),
      Nonempty (HookResolution M u v) ∧
      (∀ i, 3 ≤ i → IsEmpty (Labels I J L i)) ∧
      ∀ d : Finset ℕ, Hooks.size u v d ≤
        (4 * (Fintype.card G + Fintype.card H)^2 + 2) * Fintype.card G := by
  have hd := matrix_columns s t F.columns F.homogeneous
  have ht := matrix_terminal s t F.columns F.homogeneous
  obtain ⟨I,J,L,iI,iJ,iL,u,v,_,⟨T⟩,hs,h⟩ := plane_growth F.model s t F.columns rfl hd ht
  exact ⟨I,J,L,iI,iJ,iL,u,v,⟨changeTarget F.toTarget F.toTarget_bijective T⟩,
    hs,fun d => (h d).1.trans (h d).2⟩

variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {a b : ∀ i, A i → Plane}

theorem compare (F : FreePresentation M s t) (R : HookResolution M a b) (hm : ByCovers R) :
    (∀ d : Finset ℕ, Hooks.size a b d ≤
      (4 * (Fintype.card G + Fintype.card H)^2 + 2) * Fintype.card G) ∧
    (∀ i, 3 ≤ i → (surviving (a i) (b i)).ncard = 0) := by
  obtain ⟨I,J,L,iI,iJ,iL,u,v,⟨T⟩,hs,h⟩ := F.construct
  constructor
  · exact fun d => (comparison R T hm d).trans (h d)
  · intro i hi
    haveI := hs i hi
    have he := (comparison R T hm {i}).trans (Hooks.size_le _ _ _)
    rw [Finset.sum_singleton, Fintype.card_eq_zero] at he
    rw [Hooks.size, Finset.sum_singleton] at he
    exact Nat.eq_zero_of_le_zero he

end FreePresentation

section Total

variable {A : ℕ → Type*} {a b : ∀ i, A i → Plane}

theorem greatest_size (h : ∀ i, 3 ≤ i → (surviving (a i) (b i)).ncard = 0) :
    IsGreatest (Set.range (Hooks.size a b)) (Hooks.size a b (Finset.range 3)) := by
  refine ⟨⟨_,rfl⟩, ?_⟩
  rintro _ ⟨d,rfl⟩
  unfold Hooks.size
  calc
    _ ≤ ∑ i ∈ Finset.range 3 ∪ d, (surviving (a i) (b i)).ncard :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_left
      intro i _ hi
      exact h i (le_of_not_gt (fun h' => hi (Finset.mem_range.mpr h')))

theorem first_two (I : ℕ → Type*) [∀ i, Fintype (I i)] (D : Finset ℕ)
    (h₀ : 0 ∈ D) (h₁ : 1 ∈ D) :
    Fintype.card (I 0) + Fintype.card (I 1) ≤ ∑ i ∈ D, Fintype.card (I i) := by
  have hs : ({0,1} : Finset ℕ) ⊆ D := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h₀
    · exact h₁
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => Fintype.card (I i))
    hs (fun _ _ _ => Nat.zero_le _)
  simpa using h

variable [∀ i, Fintype (A i)]

/-- The numerical assertion of BOOS Conjecture 5.30 in the presentation
model. The ordinary labels can be those of a minimal free resolution,
or any presentation with additional ordinary terms. The relative
resolution uses the standard right-minimality condition for its covers. -/
theorem cubic_comparison (I : ℕ → Type*) [∀ i, Fintype (I i)]
    {s : I 0 → ℝ × ℝ} {t : I 1 → ℝ × ℝ} (F : FreePresentation M s t)
    (D : Finset ℕ) (h₀ : 0 ∈ D) (h₁ : 1 ∈ D)
    (R : HookResolution M a b) (hm : ByCovers R) :
    IsGreatest (Set.range (Hooks.size a b)) (Hooks.size a b (Finset.range 3)) ∧
    Hooks.size a b (Finset.range 3) ≤ 6 * (∑ i ∈ D, Fintype.card (I i))^3 ∧
    (∀ i, 3 ≤ i → (surviving (a i) (b i)).ncard = 0) := by
  obtain ⟨h,hs⟩ := F.compare R hm
  exact ⟨greatest_size hs, (h _).trans (cubic_budget (first_two I D h₀ h₁)), hs⟩

end Total

#print axioms FreePresentation.construct
#print axioms FreePresentation.compare
#print axioms greatest_size
#print axioms first_two
#print axioms cubic_comparison

end TensorTDA.Cell
