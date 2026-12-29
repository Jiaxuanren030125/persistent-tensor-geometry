import CellCompare

/-!
# Counting with multiplicity under a retraction

For each grade keep only the coordinates of generators born there. This
projection annihilates strictly earlier images. Under a pointwise
surjection of hook sums, every surviving target coordinate vector belongs
to the span of at most one vector per surviving source label.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic TensorTDA.Cubic.Hooks Module

variable {K P : Type*} [Field K] [Lattice P]

section Count

variable {I J : Type*} [Fintype I] [Fintype J]
    (K : Type*) [Field K] (u v : I → P)

def surviving : Set I := {i | ∃ p, i ∈ live u v p}

noncomputable def newborn (p : P) : (diagram K u v).Fiber p →ₗ[K] (I → K) := by
  classical
  exact (basis K u v p).constr K (fun i =>
    if u i.val = p then Pi.basisFun K I i.val else 0)

theorem newborn_at (i : surviving u v) :
    newborn K u v (u i.val) (generator K u v _ i.val le_rfl) = Pi.basisFun K I i.val := by
  classical
  have hi : i.val ∈ live u v (u i.val) :=
    (mem_live u v _ i.val).mpr ⟨le_rfl, (nonzero_iff u v i.val).mp i.property⟩
  have h := basis_apply K u v (u i.val) ⟨i.val,hi⟩
  rw [← h, newborn, Basis.constr_basis, if_pos rfl]

theorem newborn_earlier {p q : P} (h : p < q) (x : (diagram K u v).Fiber p) :
    newborn K u v q ((diagram K u v).arrow h.le x) = 0 := by
  classical
  suffices he : (newborn K u v q).comp ((diagram K u v).arrow h.le) = 0 from
    LinearMap.congr_fun he x
  apply (basis K u v p).ext
  intro i
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases hu : v i.val ≤ q
  · rw [basis_dies K u v h.le i hu, map_zero]
  · have hi := (mem_live u v p i.val).mp i.property
    have hq := (mem_live u v q i.val).mpr ⟨hi.1.trans h.le,hu⟩
    rw [basis_survives K u v h.le i hq, newborn, Basis.constr_basis,
      if_neg (ne_of_lt (lt_of_le_of_lt hi.1 h))]

variable {K u v} {s t : J → P} (f : Morphism (diagram K s t) (diagram K u v))

noncomputable def emitted (j : surviving s t) : I → K :=
  newborn K u v (s j.val) (f.linear _ (generator K s t _ j.val le_rfl))

theorem emitted_eq (j : surviving s t) {p : P} (h : s j.val = p) :
    newborn K u v p (f.linear p (generator K s t p j.val h.le)) = emitted f j := by
  subst p
  rfl

theorem born_span (p : P) (x : (diagram K s t).Fiber p) :
    newborn K u v p (f.linear p x) ∈ Submodule.span K (Set.range (emitted f)) := by
  let V := Submodule.span K (Set.range (emitted f))
  suffices h : ⊤ ≤ V.comap ((newborn K u v p).comp (f.linear p)) from
    h (Submodule.mem_top (x := x))
  apply (spans K s t p).trans
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change newborn K u v p (f.linear p (generator K s t p i.val i.property.1)) ∈ V
  have hi : s i.val ≤ p := i.property.1
  rcases hi.lt_or_eq with h | h
  · have ha := f.natural h.le (generator K s t _ i.val le_rfl)
    rw [generator_arrow] at ha
    rw [ha, newborn_earlier K u v h]
    exact V.zero_mem
  · let j : surviving s t := ⟨i.val, p, i.property⟩
    have he : newborn K u v p (f.linear p (generator K s t p i.val i.property.1)) =
        emitted f j := emitted_eq f j h
    rw [he]
    exact Submodule.subset_span ⟨j,rfl⟩

theorem count_surjection (hf : ∀ p, Function.Surjective (f.linear p)) :
    (surviving u v).ncard ≤ (surviving s t).ncard := by
  classical
  letI := Fintype.ofFinite (surviving s t)
  have h : Pi.spanSubset K (surviving u v) ≤ Submodule.span K (Set.range (emitted f)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let j : surviving u v := ⟨i,hi⟩
    obtain ⟨x,hx⟩ := hf (u i) (generator K u v _ i le_rfl)
    have he := born_span f (u i) x
    rw [hx,newborn_at K u v j] at he
    exact he
  have hc := (Submodule.finrank_mono h).trans (finrank_range_le_card (R := K) (emitted f))
  rwa [Pi.dim_spanSubset,Fintype.card_eq_nat_card,Nat.card_coe_set_eq] at hc

end Count

section Comparison

variable {E : Type*} [AddCommGroup E] [Module K E]
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {u v : ∀ n, I n → P} {s t : ∀ n, J n → P}
    {M : Presentation K E P} (R : HookResolution M u v) (S : HookResolution M s t)

theorem comparison (S : HookResolution M s t) (hm : ByCovers R) (degrees : Finset ℕ) :
    Hooks.size u v degrees ≤ Hooks.size s t degrees := by
  apply Finset.sum_le_sum
  intro n _
  obtain ⟨i,r,h⟩ := term_retract R S hm n
  exact count_surjection r (fun p x => ⟨_,h p x⟩)

end Comparison

#print axioms newborn_at
#print axioms newborn_earlier
#print axioms born_span
#print axioms count_surjection
#print axioms comparison

end TensorTDA.Cell
