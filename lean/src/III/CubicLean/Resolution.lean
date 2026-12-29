import Endpoint

/-!
# Converting an entire restricted principal resolution

The labels may change in every degree. Input exactness is ordinary exactness
at each ordered pair before quotienting. The output consists of actual maps
of hook sums, exactness at every grade and rank additivity in every degree.
-/

namespace TensorTDA.Cubic

open Module

variable {K E E' P : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [Lattice P]

namespace Morphism

variable {F : Presentation K E P} {G : Presentation K E' P}

/-- Structure map on the objectwise kernel of a natural transformation. -/
def syzygy (f : Morphism F G) {p q : P} (h : p ≤ q) :
    LinearMap.ker (f.linear p) →ₗ[K] LinearMap.ker (f.linear q) :=
  (F.arrow h).restrict (by
    intro x hx
    rw [LinearMap.mem_ker, f.natural, LinearMap.mem_ker.mp hx, map_zero])

end Morphism

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

namespace Hooks

abbrev term (K : Type*) [Field K] (u v : ∀ n, A n → P) (n : ℕ) :=
  diagram K (u n) (v n)

theorem term_top [OrderTop P] (K : Type*) [Field K] (u v : ∀ n, A n → P) (n : ℕ) :
    (term K u v n).D ⊤ = (term K u v n).U ⊤ :=
  top_eq K (u n) (v n)

/-- Count surviving labels with multiplicity in any finite set of degrees. -/
noncomputable def size (u v : ∀ n, A n → P) (degrees : Finset ℕ) :=
  ∑ n ∈ degrees, {i : A n | ∃ p, i ∈ live (u n) (v n) p}.ncard

theorem size_le (u v : ∀ n, A n → P) (degrees : Finset ℕ) :
    size u v degrees ≤ ∑ n ∈ degrees, Fintype.card (A n) :=
  Finset.sum_le_sum fun _ _ => (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card

end Hooks

open Hooks

/-- The input. Over the ordered pairs these terms are sums of restricted
principals, by `Hooks.principal_eq`. The diagonal has not yet been removed. -/
structure RestrictedResolution (M : Presentation K E P) (u v : ∀ n, A n → P) where
  d : ∀ n, LiftMap (term K u v (n+1)) (term K u v n)
  aug : Augment (term K u v 0) M
  onto : ∀ z, Function.Surjective (aug.linear z)
  exactAug : ∀ z, Function.Exact ((d 0).linear z) (aug.linear z)
  exactSucc : ∀ n z, Function.Exact ((d (n+1)).linear z) ((d n).linear z)

/-- A rank-exact resolution by sums of hooks. All maps are on the original
grade poset. Exactness is pointwise. The three rank fields include every
short exact syzygy sequence, including the terminal one. -/
structure HookResolution (M : Presentation K E P) (u v : ∀ n, A n → P) where
  d : ∀ n, Morphism (term K u v (n+1)) (term K u v n)
  aug : Morphism (term K u v 0) M
  onto : ∀ p, Function.Surjective (aug.linear p)
  lifts : aug.LiftsKernels
  exactAug : ∀ p, Function.Exact ((d 0).linear p) (aug.linear p)
  exactSucc : ∀ n p, Function.Exact ((d (n+1)).linear p) ((d n).linear p)
  rankTerminal : ∀ {p q : P} (h : p ≤ q),
    finrank K (LinearMap.range ((term K u v 0).arrow h)) =
      finrank K (LinearMap.range (aug.syzygy h)) + finrank K (LinearMap.range (M.arrow h))
  rankAug : ∀ {p q : P} (h : p ≤ q),
    finrank K (LinearMap.range ((term K u v 1).arrow h)) =
      finrank K (LinearMap.range ((d 0).syzygy h)) + finrank K (LinearMap.range (aug.syzygy h))
  rankSucc : ∀ n {p q : P} (h : p ≤ q),
    finrank K (LinearMap.range ((term K u v (n+2)).arrow h)) =
      finrank K (LinearMap.range ((d (n+1)).syzygy h)) +
        finrank K (LinearMap.range ((d n).syzygy h))

namespace RestrictedResolution

variable {M : Presentation K E P} {u v : ∀ n, A n → P} (R : RestrictedResolution M u v)

theorem quotient_exact (n : ℕ) (z : Window P) :
    Function.Exact ((R.d (n+1)).quotient.atWindow z) ((R.d n).quotient.atWindow z) := by
  cases n with
  | zero => exact (R.d 1).exact_penultimate (R.d 0) R.aug (R.exactSucc 0) R.exactAug z
  | succ n =>
    exact (R.d (n+2)).exact_interior (R.d (n+1)) (R.d n)
      (R.exactSucc (n+1)) (R.exactSucc n) z

variable [OrderTop P] [FiniteDimensional K E]

/-- Transfer works in all degrees at once and keeps the same label family.
The terminal condition is satisfied by adjoining a new top with zero fibre. -/
noncomputable def convert (R : RestrictedResolution M u v) (hM : M.D ⊤ = M.U ⊤) : HookResolution M u v where
  d n := (R.d n).quotient.recover (term_top K u v (n+1)) (term_top K u v n)
  aug := R.aug.quotient.recover (term_top K u v 0) hM
  onto := R.aug.quotient.recover_surjective (term_top K u v 0) hM
    (fun z => R.aug.quotient_surjective z (R.onto z))
  lifts := R.aug.quotient.recover_lifts (term_top K u v 0) hM
    (fun z => R.aug.quotient_surjective z (R.onto z))
  exactAug := (R.d 0).quotient.exact_at_grade (term_top K u v 1) (term_top K u v 0)
    R.aug.quotient hM ((R.d 0).exact_augmented R.aug R.exactAug)
  exactSucc n := (R.d (n+1)).quotient.exact_at_grade (term_top K u v (n+2))
    (term_top K u v (n+1)) (R.d n).quotient (term_top K u v n) (R.quotient_exact n)
  rankTerminal h := R.aug.quotient.rank_terminal (term_top K u v 0) hM
    (fun z => R.aug.quotient_surjective z (R.onto z)) h
  rankAug h := (R.d 0).quotient.rank_exact (term_top K u v 1) (term_top K u v 0)
    R.aug.quotient hM ((R.d 0).exact_augmented R.aug R.exactAug) h
  rankSucc n {_ _} h := (R.d (n+1)).quotient.rank_exact (term_top K u v (n+2))
    (term_top K u v (n+1)) (R.d n).quotient (term_top K u v n) (R.quotient_exact n) h

/-- A size bound on principal terms transfers without any increase. -/
theorem transfer (R : RestrictedResolution M u v) (hM : M.D ⊤ = M.U ⊤)
    (degrees : Finset ℕ) (B : ℕ) (hb : (∑ n ∈ degrees, Fintype.card (A n)) ≤ B) :
    Nonempty (HookResolution M u v) ∧ Hooks.size u v degrees ≤ B :=
  ⟨⟨R.convert hM⟩, (Hooks.size_le u v degrees).trans hb⟩

end RestrictedResolution

#print axioms Hooks.term_top
#print axioms Hooks.size_le
#print axioms RestrictedResolution.quotient_exact
#print axioms RestrictedResolution.convert
#print axioms RestrictedResolution.transfer

end TensorTDA.Cubic
