import GridFree

/-!
# Intersections with coordinate subspaces

The ambient coordinate set is the set of generator labels. Different labels
may have the same grade. The slicing map may simultaneously fix coordinates
and clamp the remaining coordinates at a prescribed vertex.
-/

namespace TensorTDA.Cubic

open Module

variable {K G T : Type*} [Field K] [Finite G] [SemilatticeInf T]

/-- Free generators active at a grade. -/
def active (K : Type*) [Field K] (s : G → T) (a : T) : Submodule K (G → K) :=
  Pi.spanSubset K {k | s k ≤ a}

theorem mem_active {s : G → T} {a : T} {x : G → K} :
    x ∈ active K s a ↔ ∀ k, ¬ s k ≤ a → x k = 0 :=
  Pi.mem_spanSubset_iff

theorem active_mono (K : Type*) [Field K] (s : G → T) : Monotone (active K s) := by
  intro a b hab x hx
  exact mem_active.mpr fun k hk => mem_active.mp hx k (fun h => hk (h.trans hab))

theorem active_inf (K : Type*) [Field K] (s : G → T) (a b : T) :
    active K s a ⊓ active K s b = active K s (a ⊓ b) := by
  apply le_antisymm _ (le_inf (active_mono K s inf_le_left) (active_mono K s inf_le_right))
  intro x hx
  apply mem_active.mpr
  intro k hk
  by_cases ha : s k ≤ a
  · exact mem_active.mp hx.2 k (fun hb => hk (le_inf ha hb))
  · exact mem_active.mp hx.1 k ha

theorem active_top (K : Type*) [Field K] [OrderTop T] (s : G → T) :
    active K s ⊤ = ⊤ := by
  ext x
  simp [mem_active]

/-- A fixed subspace intersected with the live generator space. -/
def cut (s : G → T) (V : Submodule K (G → K)) (a : T) : Submodule K (G → K) :=
  V ⊓ active K s a

theorem cut_mono (s : G → T) (V : Submodule K (G → K)) : Monotone (cut s V) :=
  fun _ _ h => inf_le_inf_left V (active_mono K s h)

theorem cut_inf (s : G → T) (V : Submodule K (G → K)) (a b : T) :
    cut s V a ⊓ cut s V b = cut s V (a ⊓ b) := by
  unfold cut
  rw [inf_inf_inf_comm, inf_idem, active_inf]

/-- If all vectors of `V` are supported by grade `b`, clamping has no effect. -/
theorem cut_clamp (s : G → T) {V : Submodule K (G → K)} {b : T}
    (hb : V ≤ active K s b) (a : T) : cut s V (a ⊓ b) = cut s V a := by
  rw [← cut_inf, inf_eq_left.mpr]
  exact le_inf inf_le_left (inf_le_left.trans hb)

section Slices

variable {I J : Type*} [LinearOrder I] [LinearOrder J]

/-- The freeness theorem on any meet-preserving two-dimensional slice. -/
theorem split_slice [Finite I] [Finite J] (s : G → T) (V : Submodule K (G → K))
    (f : I × J → T) (hf : ∀ p q, f (p ⊓ q) = f p ⊓ f q) :
    Nonempty (Splitting (fun p => cut s V (f p))) := by
  have hm : Monotone f := by
    intro p q hpq
    exact inf_eq_left.mp ((hf p q).symm.trans (congrArg f (inf_eq_left.mpr hpq)))
  exact split_grid ((cut_mono s V).comp hm) (fun p q => by rw [cut_inf, hf])

/-- Fix any additional grade, with no restriction on the size of its poset. -/
theorem split_fixed [Finite I] [Finite J] (s : G → (I × J) × T)
    (V : Submodule K (G → K)) (r : T) :
    Nonempty (Splitting (fun p : I × J => cut s V (p, r))) :=
  split_slice s V (fun p => (p, r)) (fun _ _ => Prod.ext rfl (inf_idem r).symm)

theorem split_coordinates [Finite I] [Finite J] (s : G → I × J)
    (V : Submodule K (G → K)) : Nonempty (Splitting (cut s V)) :=
  split_grid (cut_mono s V) (cut_inf s V)

variable [Fintype I] [Fintype J] [OrderTop I] [OrderTop J]

/-- On the full two-grid the exact total multiplicity is the dimension of `V`. -/
theorem coordinate_count (s : G → I × J) (V : Submodule K (G → K))
    (S : Splitting (cut s V)) :
    ∑ p, finrank K (S.piece p) = finrank K V := by
  rw [S.total_count, cut, active_top, inf_top_eq]

end Slices

section Budget

variable {I J : Type*} [LinearOrder I] [LinearOrder J]
  [Fintype I] [Fintype J] [OrderTop I] [OrderTop J]

/-- A family of sliced filtrations has at most one generator-space dimension
per slice. The bound counts multiplicities even for higher-dimensional pieces. -/
theorem slice_budget {H R : Type*} [Fintype H] [Fintype R] (s : H → T)
    (V : R → Submodule K (H → K)) (f : R → I × J → T)
    (S : ∀ r, Splitting (fun p => cut s (V r) (f r p))) :
    (∑ r, ∑ p, finrank K ((S r).piece p)) ≤ Fintype.card R * Fintype.card H := by
  calc
    _ ≤ ∑ _r : R, Fintype.card H := by
      apply Finset.sum_le_sum
      intro r _
      rw [(S r).total_count]
      exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi K)
    _ = _ := by simp

end Budget

#print axioms active_inf
#print axioms cut_inf
#print axioms cut_clamp
#print axioms split_slice
#print axioms split_fixed
#print axioms split_coordinates
#print axioms coordinate_count
#print axioms slice_budget

end TensorTDA.Cubic
