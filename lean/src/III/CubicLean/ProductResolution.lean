import Resolution
import KernelGrid

/-!
# From the intersection diagram to a rank-exact hook resolution

Here even the augmentation has an unquotiented target. A resolution of
`L(a,b) = U(a) ⊓ D(b)` restricts to the input data below on ordered pairs.
Surjectivity onto the diagonal of `L` gives the last lifting step.
-/

namespace TensorTDA.Cubic

variable {K E E' P : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [Lattice P]

namespace LiftMap

variable {F : Presentation K E P} {G : Presentation K E' P} (f : LiftMap F G)

theorem lifts_of_onto (hs : ∀ z, Function.Surjective (f.linear z)) (z : Window P) :
    f.LiftsDiagonal z := by
  intro x hx
  obtain ⟨w, hw⟩ := (G.project_zero_diag_iff z _).mp hx
  obtain ⟨t, rfl⟩ := hs (diag z.val.1) w
  exact ⟨F.step (diag_le z) t, (F.project_zero_diag_iff z _).mpr ⟨t, rfl⟩,
    (f.natural _ t).trans hw⟩

theorem quotient_onto (hs : ∀ z, Function.Surjective (f.linear z)) (z : Window P) :
    Function.Surjective (f.quotient.atWindow z) :=
  f.projectTarget.quotient_surjective z ((G.windows.project_surjective z).comp (hs z))

end LiftMap

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

open Hooks

/-- The ordinary resolution of the unquotiented intersection on comparable
pairs, with principal terms written in labelled coordinates. -/
structure IntersectionResolution (M : Presentation K E P) (u v : ∀ n, A n → P) where
  d : ∀ n, LiftMap (term K u v (n+1)) (term K u v n)
  aug : LiftMap (term K u v 0) M
  onto : ∀ z, Function.Surjective (aug.linear z)
  exactAug : ∀ z, Function.Exact ((d 0).linear z) (aug.linear z)
  exactSucc : ∀ n z, Function.Exact ((d (n+1)).linear z) ((d n).linear z)

namespace IntersectionResolution

variable {M : Presentation K E P} {u v : ∀ n, A n → P} (R : IntersectionResolution M u v)

theorem quotient_augmented (z : Window P) :
    Function.Exact ((R.d 0).quotient.atWindow z) (R.aug.quotient.atWindow z) :=
  (R.d 0).quotient_exact_of_lifts R.aug z (R.exactAug z) (R.aug.lifts_of_onto R.onto z)

theorem quotient_successor (n : ℕ) (z : Window P) :
    Function.Exact ((R.d (n+1)).quotient.atWindow z) ((R.d n).quotient.atWindow z) := by
  cases n with
  | zero => exact (R.d 1).exact_interior (R.d 0) R.aug (R.exactSucc 0) R.exactAug z
  | succ n =>
    exact (R.d (n+2)).exact_interior (R.d (n+1)) (R.d n)
      (R.exactSucc (n+1)) (R.exactSucc n) z

variable [OrderTop P] [FiniteDimensional K E]

/-- The all-degree form of the diagonal quotient construction with
unquotiented augmentation. The original labels are unchanged. -/
noncomputable def convert (R : IntersectionResolution M u v) (hM : M.D ⊤ = M.U ⊤) :
    HookResolution M u v where
  d n := (R.d n).quotient.recover (term_top K u v (n+1)) (term_top K u v n)
  aug := R.aug.quotient.recover (term_top K u v 0) hM
  onto := R.aug.quotient.recover_surjective (term_top K u v 0) hM
    (R.aug.quotient_onto R.onto)
  lifts := R.aug.quotient.recover_lifts (term_top K u v 0) hM (R.aug.quotient_onto R.onto)
  exactAug := (R.d 0).quotient.exact_at_grade (term_top K u v 1) (term_top K u v 0)
    R.aug.quotient hM R.quotient_augmented
  exactSucc n := (R.d (n+1)).quotient.exact_at_grade (term_top K u v (n+2))
    (term_top K u v (n+1)) (R.d n).quotient (term_top K u v n) (R.quotient_successor n)
  rankTerminal h := R.aug.quotient.rank_terminal (term_top K u v 0) hM
    (R.aug.quotient_onto R.onto) h
  rankAug h := (R.d 0).quotient.rank_exact (term_top K u v 1) (term_top K u v 0)
    R.aug.quotient hM R.quotient_augmented h
  rankSucc n {_ _} h := (R.d (n+1)).quotient.rank_exact (term_top K u v (n+2))
    (term_top K u v (n+1)) (R.d n).quotient (term_top K u v n) (R.quotient_successor n) h

/-- Transfer of any term budget, independently in any finite set of degrees. -/
theorem transfer (R : IntersectionResolution M u v) (hM : M.D ⊤ = M.U ⊤)
    (degrees : Finset ℕ) (B : ℕ) (hb : (∑ n ∈ degrees, Fintype.card (A n)) ≤ B) :
    Nonempty (HookResolution M u v) ∧ Hooks.size u v degrees ≤ B :=
  ⟨⟨R.convert hM⟩, (Hooks.size_le u v degrees).trans hb⟩

end IntersectionResolution

#print axioms LiftMap.lifts_of_onto
#print axioms LiftMap.quotient_onto
#print axioms IntersectionResolution.quotient_augmented
#print axioms IntersectionResolution.quotient_successor
#print axioms IntersectionResolution.convert
#print axioms IntersectionResolution.transfer

end TensorTDA.Cubic
