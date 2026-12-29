import CellCount
import CellNatural

/-!
# Cubic estimate for the real plane in the presentation model

A module is presented on the plane by a finite homogeneous matrix.
Its value at the one formal greatest grade is set to zero. The theorem
compares every resolution by right-minimal covers to a constructed
resolution. The comparison works even if the former is initially given
with infinitely many degrees.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic

variable {K G H : Type*} [Field K]

abbrev Plane := WithTop (ℝ × ℝ)

section Matrix

variable (s : G → ℝ × ℝ) (t : H → ℝ × ℝ) (w : H → G → K)

/-- A relation column only uses generators born by its grade. -/
def Homogeneous [Fintype G] : Prop := ∀ j, w j ∈ active K (finiteGrade s) (finiteGrade t j)

noncomputable def relations (x : Plane) : Submodule K (G → K) := by
  classical
  exact if x = ⊤ then ⊤ else Submodule.span K (w '' {j | finiteGrade t j ≤ x})

theorem relations_top : relations t w ⊤ = ⊤ := by simp [relations]

theorem relations_finite {x : Plane} (hx : x ≠ ⊤) :
    relations t w x = Submodule.span K (w '' {j | finiteGrade t j ≤ x}) := by
  simp [relations,hx]

theorem relations_mono : Monotone (relations t w) := by
  intro x y h
  by_cases hy : y = ⊤
  · rw [hy,relations_top]
    exact le_top
  have hx : x ≠ ⊤ := fun he => hy (top_le_iff.mp (he ▸ h))
  rw [relations_finite t w hx,relations_finite t w hy]
  exact Submodule.span_mono (Set.image_mono (fun _ hj => le_trans hj h))

variable [Fintype G]

noncomputable def matrix (hw : Homogeneous s t w) : Presentation K (G → K) Plane where
  U := active K (finiteGrade s)
  D := relations t w
  up := active_mono K _
  rel := relations_mono t w
  sub x := by
    by_cases hx : x = ⊤
    · rw [hx, active_top]
      exact le_top
    rw [relations_finite t w hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact active_mono K (finiteGrade s) hj (hw j)

theorem matrix_columns (hw : Homogeneous s t w) :
    Columns (matrix s t w hw) (finiteGrade t) w :=
  fun _ hx => relations_finite t w hx

theorem matrix_terminal (hw : Homogeneous s t w) :
    (matrix s t w hw).D ⊤ = (matrix s t w hw).U ⊤ :=
  (relations_top t w).trans (active_top K (finiteGrade s)).symm

theorem matrix_image (hw : Homogeneous s t w) (p : ℝ × ℝ) :
    (matrix s t w hw).D ↑p = Submodule.span K (w '' {j | t j ≤ p}) := by
  rw [matrix_columns s t w hw _ WithTop.coe_ne_top]
  simp only [finiteGrade,WithTop.coe_le_coe]

end Matrix

section Main

variable [Fintype G] [Fintype H] {I : ℕ → Type*} [∀ i, Fintype (I i)] {u v : ∀ i, I i → Plane}
    (M : Presentation K (G → K) Plane) (s : G → ℝ × ℝ) (t : H → ℝ × ℝ)
    (w : H → G → K)

/-- Every resolution by covers has the stated size in arbitrary sets
of degrees. Degrees three and higher have no surviving labels. -/
theorem by_covers_bound (hU : M.U = active K (finiteGrade s))
    (hD : Columns M (finiteGrade t) w) (ht : M.D ⊤ = M.U ⊤)
    (R : HookResolution M u v) (hm : ByCovers R) :
    (∀ d : Finset ℕ, Hooks.size u v d ≤
      (4 * (Fintype.card G + Fintype.card H)^2 + 2) * Fintype.card G) ∧
    (∀ i, 3 ≤ i → (surviving (u i) (v i)).ncard = 0) := by
  obtain ⟨A,B,C,iA,iB,iC,a,b,_,⟨T⟩,hs,h⟩ := plane_growth M s t w hU hD ht
  constructor
  · intro d
    exact (comparison R T hm d).trans ((h d).1.trans (h d).2)
  · intro i hi
    haveI := hs i hi
    have he := (comparison R T hm {i}).trans (h {i}).1
    rw [Finset.sum_singleton, Fintype.card_eq_zero] at he
    rw [Hooks.size, Finset.sum_singleton] at he
    exact Nat.eq_zero_of_le_zero he

/-- Both existence and comparison, starting from the homogeneous matrix.
The parameter B can be the total ordinary Betti count whenever the given
generator and relation lists are the first two ordinary terms. -/
theorem real_cubic (hw : Homogeneous s t w)
    {B : ℕ} (hB : Fintype.card G + Fintype.card H ≤ B) :
    (∃ (U V W : Type) (_ : Fintype U) (_ : Fintype V) (_ : Fintype W)
      (a b : ∀ i, Labels U V W i → Plane),
      Nonempty (HookResolution (matrix s t w hw) a b) ∧
      (∀ i, 3 ≤ i → IsEmpty (Labels U V W i)) ∧
      ∀ d : Finset ℕ, Hooks.size a b d ≤ 6 * B^3) ∧
    (∀ (R : HookResolution (matrix s t w hw) u v), ByCovers R →
      (∀ d : Finset ℕ, Hooks.size u v d ≤ 6 * B^3) ∧
      (∀ i, 3 ≤ i → (surviving (u i) (v i)).ncard = 0)) := by
  have hd := matrix_columns s t w hw
  have ht := matrix_terminal s t w hw
  refine ⟨real_growth _ s t w rfl hd ht hB, ?_⟩
  intro R hm
  obtain ⟨h₁,h₂⟩ := by_covers_bound _ s t w rfl hd ht R hm
  exact ⟨fun d => (h₁ d).trans (cubic_budget hB),h₂⟩

end Main

#print axioms matrix
#print axioms matrix_columns
#print axioms matrix_terminal
#print axioms matrix_image
#print axioms by_covers_bound
#print axioms real_cubic

end TensorTDA.Cell
