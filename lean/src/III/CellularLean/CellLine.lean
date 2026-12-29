import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# A filtered interval and its cellular boundary

All arrays live on the entire interval. A cutoff imposes zero entries
outside a prefix. Coefficients are increasing submodules of one module.
The same boundary on the ambient array gives the map at every cutoff.
-/

namespace TensorTDA.Cell

open Finset

variable {K E F : Type*} [Ring K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] {m : ℕ}

abbrev Axis (m : ℕ) := Fin (m + 1)

/-- For vertices use offset zero and for forward edges use offset one. -/
def strip (L : Axis m → Submodule K E) (a : Axis m) (r : ℕ) :
    Submodule K (Axis m → E) where
  carrier := {x | ∀ i, x i ∈ L i ∧ (¬ i.val + r ≤ a.val → x i = 0)}
  add_mem' := by
    intro x y hx hy i
    exact ⟨(L i).add_mem (hx i).1 (hy i).1, fun h => by
      rw [Pi.add_apply, (hx i).2 h, (hy i).2 h, add_zero]⟩
  zero_mem' := fun i => ⟨(L i).zero_mem, fun _ => rfl⟩
  smul_mem' := by
    intro c x hx i
    exact ⟨(L i).smul_mem _ (hx i).1, fun h => by
      rw [Pi.smul_apply, (hx i).2 h, smul_zero]⟩

section Operators

variable (K) in
/-- The oriented boundary sends the edge at i to its head minus its tail. -/
def diff : (Axis m → E) →ₗ[K] (Axis m → E) where
  toFun f i := (Fin.cases 0 (fun j => f j.castSucc) i : E) - f i
  map_add' := by
    intro f g
    funext i
    cases i using Fin.cases
    · simp [add_comm]
    · simp [add_sub_add_comm]
  map_smul' := by
    intro c f
    funext i
    cases i using Fin.cases <;> simp [smul_sub]

variable (K) in
/-- Summation is the augmentation, including any trailing zeroes. -/
def total : (Axis m → E) →ₗ[K] E where
  toFun f := ∑ i, f i
  map_add' := fun _ _ => sum_add_distrib
  map_smul' := by intro c f; simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]

theorem diff_zero (f : Axis m → E) : diff K f 0 = -f 0 := by
  simp [diff]

theorem diff_succ (f : Axis m → E) (i : Fin m) :
    diff K f i.succ = f i.castSucc - f i.succ := by simp [diff]

theorem diff_injective : Function.Injective (diff K (E := E) (m := m)) := by
  intro f g h
  funext i
  induction i using Fin.induction with
  | zero => simpa only [diff_zero, neg_inj] using congrFun h 0
  | succ j ih =>
    have hj := congrFun h j.succ
    rw [diff_succ, diff_succ, ih] at hj
    exact sub_right_injective hj

theorem total_single (i : Axis m) (x : E) : total K (Pi.single i x) = x := by
  simp [total, Pi.single_apply]

theorem diff_map (f : E →ₗ[K] F) (x : Axis m → E) :
    diff K (f ∘ x) = f ∘ diff K x := by
  funext i
  cases i using Fin.cases <;> simp [diff_zero, diff_succ]

theorem total_map (f : E →ₗ[K] F) (x : Axis m → E) :
    total K (f ∘ x) = f (total K x) := by simp [total, map_sum]

theorem total_diff (x : Axis m → E) (hx : x (Fin.last m) = 0) :
    total K (diff K x) = 0 := by
  change (∑ i, diff K x i) = 0
  rw [Fin.sum_univ_succ, diff_zero]
  simp only [diff_succ, sum_sub_distrib]
  have h := (Fin.sum_univ_castSucc x).symm.trans (Fin.sum_univ_succ x)
  rw [hx, add_zero] at h
  rw [h, add_sub_cancel_right, neg_add_cancel]

/-- Prefix sums solve the boundary equation before imposing support. -/
def primitive (x : Axis m → E) (i : Axis m) := -∑ j ∈ Iic i, x j

theorem diff_primitive (x : Axis m → E) : diff K (primitive x) = x := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h0 : Iic (0 : Axis m) = {0} := by
      ext k
      rw [mem_Iic, mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_zero]
      omega
    rw [diff_zero, primitive, h0, sum_singleton, neg_neg]
  | succ j =>
    have hi : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext k
      simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [diff_succ, primitive, primitive, hi, sum_insert (by rw [mem_Iic]; exact not_le.mpr Fin.castSucc_lt_succ),
      neg_sub_neg, add_sub_cancel_right]

end Operators

section Interval

variable {L L' : Axis m → Submodule K E} {a a' : Axis m} {r : ℕ}

theorem strip_mono (hL : ∀ i, L i ≤ L' i) (ha : a ≤ a') :
    strip L a r ≤ strip L' a' r := by
  intro x hx i
  exact ⟨hL i (hx i).1, fun hi => (hx i).2 (fun h => hi (h.trans ha))⟩

theorem diff_mem (hL : Monotone L) {x : Axis m → E} (hx : x ∈ strip L a 1) :
    diff K x ∈ strip L a 0 := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [diff_zero]
    exact ⟨(L 0).neg_mem (hx 0).1, by simp⟩
  | succ j =>
    rw [diff_succ]
    exact ⟨(L j.succ).sub_mem (hL Fin.castSucc_lt_succ.le (hx j.castSucc).1) (hx j.succ).1,
      fun h => by rw [(hx j.castSucc).2 (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega),
        (hx j.succ).2 (by omega), sub_zero]⟩

theorem total_mem (hL : Monotone L) {x : Axis m → E} (hx : x ∈ strip L a 0) :
    total K x ∈ L a := by
  change (∑ i, x i) ∈ L a
  apply (L a).sum_mem
  intro i _
  by_cases h : i ≤ a
  · exact hL h (hx i).1
  · rw [(hx i).2 (by rw [Nat.add_zero]; exact h)]
    exact (L a).zero_mem

theorem single_mem {x : E} (hx : x ∈ L a) : Pi.single a x ∈ strip L a 0 := by
  intro i
  by_cases h : i = a
  · subst i
    rw [Pi.single_eq_same]
    exact ⟨hx, by omega⟩
  · rw [Pi.single_eq_of_ne h]
    exact ⟨(L i).zero_mem, fun _ => rfl⟩

theorem diff_total_zero {x : Axis m → E} (hx : x ∈ strip L a 1) :
    total K (diff K x) = 0 :=
  total_diff x ((hx _).2 (by rw [Fin.val_last]; exact Nat.not_le.mpr a.isLt))

theorem primitive_mem (hL : Monotone L) {x : Axis m → E} (hx : x ∈ strip L a 0)
    (hz : total K x = 0) : primitive x ∈ strip L a 1 := by
  intro i
  refine ⟨(L i).neg_mem ((L i).sum_mem fun j hj => hL (mem_Iic.mp hj) (hx j).1), ?_⟩
  intro h
  have he : ∑ j ∈ Iic i, x j = total K x :=
    sum_subset (subset_univ (Iic i)) fun j _ hj => (hx j).2 (by rw [mem_Iic, Fin.le_def] at hj; omega)
  rw [primitive, he, hz, neg_zero]

theorem line_exact (hL : Monotone L) {x : Axis m → E} (hx : x ∈ strip L a 0) :
    total K x = 0 ↔ ∃ y ∈ strip L a 1, diff K y = x := by
  constructor
  · intro h
    exact ⟨_, primitive_mem hL hx h, diff_primitive x⟩
  · rintro ⟨y, hy, rfl⟩
    exact diff_total_zero hy

end Interval

#print axioms diff_injective
#print axioms diff_map
#print axioms total_map
#print axioms diff_primitive
#print axioms strip_mono
#print axioms diff_mem
#print axioms total_mem
#print axioms single_mem
#print axioms primitive_mem
#print axioms line_exact

end TensorTDA.Cell
