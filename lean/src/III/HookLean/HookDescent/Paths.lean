import HookDescent.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# A signed transportation matrix with unit margins

The two lists contain every even position from zero to 4n. Their n
additional odd positions lie on opposite halves. Each correction adds a
pair of odd endpoints and transports one unit along a path of even
positions. All calculations are identities over any field.
-/

noncomputable section
namespace HookDescent.Transport

universe u
variable {n : ℕ} {K : Type u} [Field K]

abbrev Label (n : ℕ) := Fin (2*n+1) ⊕ Fin n

def base (n r : ℕ) : Label n := .inl ⟨min r (2*n), by omega⟩

def left : Label n → ℕ
  | .inl i => 2*i.val
  | .inr i => 2*i.val+1

def right : Label n → ℕ
  | .inl i => 2*i.val
  | .inr i => 2*(n+i.val)+1

theorem left_inj : Function.Injective (@left n) := by
  rintro (i|i) (j|j) h <;> simp [left, Fin.ext_iff] at h ⊢ <;> omega

theorem right_inj : Function.Injective (@right n) := by
  rintro (i|i) (j|j) h <;> simp [right, Fin.ext_iff] at h ⊢ <;> omega

def Adjacent (i j : Label n) : Prop := left i ≤ right j + 2 ∧ right j ≤ left i + 2

variable (K : Type u) [Field K]

def unitAt (x i : Label n) : K := if i = x then 1 else 0

def edge (x y i j : Label n) : K := unitAt K x i * unitAt K y j

theorem edge_row (x y i : Label n) : ∑ j, edge K x y i j = unitAt K x i := by
  simp [edge, unitAt]

theorem edge_col (x y j : Label n) : ∑ i, edge K x y i j = unitAt K y j := by
  simp [edge, unitAt]

theorem off_edge {x y i j : Label n} (h : ¬ Adjacent i j) (he : Adjacent x y) :
    edge K x y i j = 0 := by
  by_cases hi : i = x
  · subst i
    have hj : j ≠ y := fun e => h (e.symm ▸ he)
    simp [edge, unitAt, hj]
  · simp [edge, unitAt, hi]

def diagonal (i j : Label n) : K :=
  match i with
  | .inl _ => unitAt K i j
  | .inr _ => 0

theorem diagonal_symm (i j : Label n) : diagonal K i j = diagonal K j i := by
  cases i <;> cases j <;> simp [diagonal, unitAt, eq_comm]

theorem diagonal_margin (i : Label n) :
    (∑ j, diagonal K i j) + ∑ k : Fin n, unitAt K (.inr k : Label n) i = 1 := by
  cases i <;> simp [diagonal, unitAt]

def correction (k : Fin n) (i j : Label n) : K :=
  edge K (.inr k) (base n k.val) i j +
  edge K (base n (k.val+n)) (.inr k) i j -
  edge K (base n (k.val+n)) (base n (k.val+n)) i j +
  ∑ t ∈ Finset.range n,
    (edge K (base n (k.val+t)) (base n (k.val+(t+1))) i j -
     edge K (base n (k.val+t)) (base n (k.val+t)) i j)

theorem correction_row (k : Fin n) (i : Label n) :
    ∑ j, correction K k i j = unitAt K (.inr k) i := by
  unfold correction
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    edge_row, edge_row, edge_row, add_sub_cancel_right, Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, edge_row, sub_self, Finset.sum_const_zero, add_zero]

theorem correction_col (k : Fin n) (j : Label n) :
    ∑ i, correction K k i j = unitAt K (.inr k) j := by
  unfold correction
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    edge_col, edge_col, edge_col, Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, edge_col]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun t => unitAt K (base n (k.val+t)) j)]
  abel_nf

theorem correction_off (k : Fin n) (i j : Label n) (h : ¬ Adjacent i j) :
    correction K k i j = 0 := by
  have h1 : Adjacent (.inr k) (base n k.val) := by
    simp only [Adjacent, base, left, right]
    omega
  have h2 : Adjacent (base n (k.val+n)) (.inr k) := by
    simp only [Adjacent, base, left, right]
    omega
  have same (r : ℕ) : Adjacent (base n r) (base n r) := by
    simp only [Adjacent, base, left, right]
    omega
  have next (t : ℕ) : Adjacent (base n (k.val+t)) (base n (k.val+(t+1))) := by
    simp only [Adjacent, base, left, right]
    omega
  unfold correction
  simp only [off_edge K h h1, off_edge K h h2, off_edge K h (same _), off_edge K h (next _),
    add_zero, sub_self, Finset.sum_const_zero]

def weight (i j : Label n) : K := diagonal K i j + ∑ k : Fin n, correction K k i j

theorem row (i : Label n) : ∑ j, weight K i j = 1 := by
  unfold weight
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k => correction K k i j)]
  simp only [correction_row]
  exact diagonal_margin K i

theorem column (j : Label n) : ∑ i, weight K i j = 1 := by
  unfold weight
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i k => correction K k i j)]
  simp only [correction_col]
  rw [show (∑ i, diagonal K i j) = ∑ i, diagonal K j i from
    Finset.sum_congr rfl (fun i _ => diagonal_symm K i j)]
  exact diagonal_margin K j

theorem weight_off {i j : Label n} (h : ¬ Adjacent i j) : weight K i j = 0 := by
  have hd : diagonal K i j = 0 := by
    cases i with
    | inr _ => rfl
    | inl a =>
      have hne : j ≠ .inl a := by
        intro e
        subst j
        apply h
        simp [Adjacent, left, right]
      exact if_neg hne
  unfold weight
  rw [hd, zero_add]
  exact Finset.sum_eq_zero fun k _ => correction_off K k i j h

end HookDescent.Transport

end

/-!
# The rank obstruction for arbitrary finite sets of coordinates
-/

noncomputable section
open scoped DirectSum
namespace HookDescent

universe u
variable {K : Type u} [Field K] {D X Y I J : Type}
variable {T S : Shift D} {U : X → Support D} {V : Y → Support D} {p : Grade D}

def readSlot (K : Type u) [Field K] (U : X → Support D) (p : Grade D) (x : X) :
    Fiber K U p →ₗ[K] K :=
  (Slot K ((U x).live p)).subtype.comp (DirectSum.component K X _ x)

theorem readSlot_apply (x : X) (v : Fiber K U p) : readSlot K U p x v = (v x).val := rfl

section Selected
variable [Fintype I] [DecidableEq X]

def selected (K : Type u) [Field K] (σ : I → X) (h : ∀ i, (U (σ i)).live p) :
    (I → K) →ₗ[K] Fiber K U p :=
  ∑ i, (LinearMap.proj i).smulRight (gen K U (σ i) (h i))

theorem selected_apply (σ : I → X) (hσ : Function.Injective σ)
    (h : ∀ i, (U (σ i)).live p) (v : I → K) (i : I) :
    (selected K σ h v (σ i)).val = v i := by
  classical
  change readSlot K U p (σ i) (selected K σ h v) = _
  unfold selected
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [LinearMap.smulRight_apply, map_smul, readSlot_apply, gen_self, smul_eq_mul, mul_one]
    rfl
  · intro j _ hj
    rw [LinearMap.smulRight_apply, map_smul, readSlot_apply, gen_other K (h j) (hσ.ne hj), smul_zero]

end Selected

/-- The rank of a return cannot exceed the dimension available halfway. -/
theorem rank_bound [Fintype I] [Fintype J] (w : Interleaving K U V T S)
    (σ : I → X) (hσ : Function.Injective σ) (τ : J → Y)
    (h : ∀ i, (U (σ i)).live p)
    (hs : ∀ i, (U (σ i)).live (S (T p)))
    (ht : ∀ j, (V j).live (T p) → ∃ t, τ t = j) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  let P : Fiber K V (T p) →ₗ[K] (J → K) :=
    LinearMap.pi fun t => readSlot K V (T p) (τ t)
  let F := P.comp ((w.f.app p).comp (selected K σ h))
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    let v := selected K σ h x
    have zero : w.f.app p v = 0 := by
      apply DFinsupp.ext
      intro j
      by_cases hj : (V j).live (T p)
      · obtain ⟨t, rfl⟩ := ht j hj
        exact Subtype.ext (congrFun hx t)
      · exact slot_dead hj _
    have eq := w.return_left p v
    rw [zero, map_zero] at eq
    funext i
    have hcoord := congrArg (fun y : Fiber K U (S (T p)) => (y (σ i)).val) eq
    change (0 : K) = (move K U ((w.hT p).trans (w.hS (T p))) v (σ i)).val at hcoord
    rw [move_apply, keep_live (hs i)] at hcoord
    exact (selected_apply σ hσ h x i).symm.trans hcoord.symm
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi] using dim

end HookDescent

end
