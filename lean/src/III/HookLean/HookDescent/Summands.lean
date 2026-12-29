import HookDescent.Diagrams
import HookDescent.Examples

/-!
# Interleavings in ModuleCat and all split summands

A natural transformation in either presentation gives one in the other.
The side-length condition in the example is verified for *all* nonzero
retracts, without invoking uniqueness of interval decompositions.
-/

noncomputable section
open CategoryTheory
open scoped DirectSum
namespace HookDescent.Diagram

-- Use the preorder category of the product, so its arrows are inequalities.
attribute [local instance 2000] Preorder.smallCategory

universe u
variable {K : Type u} [Field K] {D X Y : Type}
variable {T S : Shift D} {U : X → Support D} {V : Y → Support D}

/-- From the direct-sum presentation to a natural transformation in ModuleCat. -/
def asArrow (f : Natural K U V T) : sum K U ⟶ shifted T (sum K V) where
  app p := ModuleCat.ofHom (f.app p)
  naturality _ _ h := ModuleCat.hom_ext (LinearMap.ext (f.natural h.le))

/-- From a natural transformation in ModuleCat to the direct-sum presentation. -/
def asNatural (f : sum K U ⟶ shifted T (sum K V)) : Natural K U V T where
  app p := (f.app p).hom
  natural h x := step_natural f h x

def asWitness (w : Interleaving K U V T S) : Witness (sum K U) (sum K V) T S where
  hT := w.hT
  hS := w.hS
  f := asArrow w.f
  g := asArrow w.g
  left p := ModuleCat.hom_ext (LinearMap.ext (w.return_left p))
  right p := ModuleCat.hom_ext (LinearMap.ext (w.return_right p))

def asInterleaving (w : Witness (sum K U) (sum K V) T S) : Interleaving K U V T S where
  hT := w.hT
  hS := w.hS
  f := asNatural w.f
  g := asNatural w.g
  left := by
    apply Natural.ext
    intro p x
    exact congrArg (fun f : (sum K U).obj p ⟶ (sum K U).obj (S (T p)) => f.hom x) (w.left p)
  right := by
    apply Natural.ext
    intro p x
    exact congrArg (fun f : (sum K V).obj p ⟶ (sum K V).obj (T (S p)) => f.hom x) (w.right p)

theorem sum_iff {ε : ℝ} :
    Interleaved (sum K U) (sum K V) ε ↔ HookDescent.Interleaved K U V ε := by
  constructor
  · rintro ⟨h, ⟨w⟩⟩
    exact ⟨h, ⟨asInterleaving w⟩⟩
  · rintro ⟨h, ⟨w⟩⟩
    exact ⟨h, ⟨asWitness w⟩⟩

theorem sum_distance (K : Type u) [Field K] (U : X → Support D) (V : Y → Support D) :
    dI (sum K U) (sum K V) = HookDescent.dI K U V := by
  unfold dI HookDescent.dI
  simp only [sum_iff]

/-- Every retract which interleaves with zero at this scale is itself zero. -/
def NoShortSummand (M : Persistence K D) (ε : ℝ) : Prop :=
  ∀ (R : Persistence K D) (i : R ⟶ M) (r : M ⟶ R), i ≫ r = 𝟙 R →
    Interleaved R (sum K (empty D)) ε → ∀ p (x : R.obj p), x = 0


/-- The return is injective at each birth if only that summand is present
there and it persists through the full return time. -/
def Isolated (A : X → Bar D) (ε : ℝ) : Prop :=
  (∀ i k, (A i).birth k + ε + ε < (A i).death k) ∧
  ∀ j k, (A j).birth ≤ (A k).birth → j = k

variable {A : X → Bar D} {ε : ℝ}

private theorem at_birth {k : X} (iso : Isolated A ε)
    {v : Fiber K (rects A) (A k).birth}
    {h : (A k).birth ≤ Shift.diag D ε (Shift.diag D ε (A k).birth)}
    (hv : move K (rects A) h v = 0) : v = 0 := by
  apply DFinsupp.ext
  intro j
  by_cases eq : j = k
  · subst j
    have live : (rects A k).live (Shift.diag D ε (Shift.diag D ε (A k).birth)) :=
      ⟨h, iso.1 k⟩
    apply Subtype.ext
    exact (keep_live live (v k)).symm.trans
      (congrArg (fun y : Fiber K (rects A) _ => (y k).val) hv)
  · have dead : ¬ (rects A j).live (A k).birth := fun bad => eq (iso.2 j k bad.1)
    exact slot_dead dead _

theorem no_short_of_isolated (K : Type u) [Field K] (iso : Isolated A ε) :
    NoShortSummand (sum K (rects A)) ε := by
  classical
  rintro R i r hir ⟨_, ⟨w⟩⟩
  let U := rects A
  let T := Shift.diag D ε
  have ht (p : Grade D) : p ≤ T (T p) := (w.hT p).trans (w.hS (T p))
  have dead (p : Grade D) (x : R.obj p) : step R (ht p) x = 0 := by
    have z : (w.f.app p).hom x = 0 := DFinsupp.ext fun j => j.elim
    have e := congrArg (fun b : R.obj p ⟶ R.obj (T (T p)) => b.hom x) (w.left p)
    change (w.g.app (T p)).hom ((w.f.app p).hom x) = step R (ht p) x at e
    rw [z, map_zero] at e
    exact e.symm
  have split (p : Grade D) (x : R.obj p) : (r.app p).hom ((i.app p).hom x) = x :=
    congrArg (fun b : R.obj p ⟶ R.obj p => b.hom x) (NatTrans.congr_app hir p)
  have birth (k : X) (x : R.obj (A k).birth) : x = 0 := by
    let p := (A k).birth
    have e := congrArg (fun b : R.obj p ⟶ (sum K U).obj (T (T p)) => b.hom x)
      (i.naturality (homOfLE (ht p)))
    change (i.app (T (T p))).hom (step R (ht p) x) =
      move K U (ht p) ((i.app p).hom x) at e
    rw [dead, map_zero] at e
    have z : (i.app p).hom x = 0 := at_birth (k := k) iso e.symm
    exact (split p x).symm.trans ((congrArg (r.app p).hom z).trans (map_zero _))
  have all (p : Grade D) (v : Fiber K U p) : (r.app p).hom v = 0 := by
    induction v using DirectSum.induction_on with
    | zero => exact map_zero _
    | add v w hv hw => rw [map_add, hv, hw, add_zero]
    | of k x =>
      change (r.app p).hom (DirectSum.lof K X _ k x) = 0
      by_cases live : (U k).live p
      · have h : (A k).birth ≤ p := live.1
        let y := keep K ((U k).live p) ((U k).live (A k).birth) x
        have hy : keep K ((U k).live (A k).birth) ((U k).live p) y = x :=
          (keep_comp (Q := (U k).live (A k).birth) (R := (U k).live p)
            (fun _ _ => (A k).rect_birth) x).trans (keep_id x)
        let v : Fiber K U (A k).birth := DirectSum.lof K X _ k y
        have e := congrArg (fun b : (sum K U).obj (A k).birth ⟶ R.obj p => b.hom v)
          (r.naturality (homOfLE h))
        change (r.app p).hom (move K U h (DirectSum.lof K X _ k y)) =
          step R h ((r.app (A k).birth).hom v) at e
        rw [move_lof, hy, birth k ((r.app (A k).birth).hom v), map_zero] at e
        exact e
      · rw [slot_dead live x, map_zero, map_zero]
  intro p x
  exact (split p x).symm.trans (all p _)

open HookDescent.Gap

theorem no_short (K : Type u) [Field K] {s : Scale} {a : X → Grade D}
    (sep : Separated s a) : NoShortSummand (sum K (rects (cubes s a))) s.delay := by
  apply no_short_of_isolated K
  constructor
  · intro j t
    change a j t + s.delay + s.delay < a j t + s.side
    linarith [s.long]
  · intro j k h
    by_contra e
    obtain ⟨t, ht⟩ := sep j k e
    have hp : a j t ≤ a k t := h t
    linarith [s.long]

/-- The counterexample meets even the stronger condition on all nonzero
direct summands of the two modules in the functor category. -/
theorem counterexample (K : Type u) [Field K] (d : Gap.Data D) :
    NoShortSummand (sum K (rects d.A)) d.scale.delay ∧
    NoShortSummand (sum K (rects d.B)) d.scale.delay ∧
    Interleaved (sum K (rects d.A)) (sum K (rects d.B)) d.scale.delay ∧
    ¬ Interleaved (sum K (hooks d.A)) (sum K (hooks d.B)) d.scale.delay :=
  ⟨no_short K d.sepL, no_short K d.sepR, sum_iff.mpr (d.rectangles K),
    fun h => d.no_hooks K (sum_iff.mp h)⟩

end HookDescent.Diagram

end
