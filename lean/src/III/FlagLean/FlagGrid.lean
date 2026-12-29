import FlagRows
import FlagCharge

/-!
# The four-flag bound on a coordinate target grid

Target steps have distinct labels on each axis, in possibly different
orders. The source flags need only satisfy the earlier-term containment
in `CutFlag`. All counts use the degree-one homology dimension itself.
-/

namespace TensorTDA.Flag
noncomputable section
open Module Submodule LinearMap
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I]

/-- All functions supported on the specified coordinates. -/
def coordSpace (K : Type*) [Field K] (s : Finset I) : Submodule K (I → K) where
  carrier := {v | ∀ i, i ∉ s → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv i hi
    simp only [Pi.add_apply, hu i hi, hv i hi, add_zero]
  smul_mem' := by
    intro a v hv i hi
    simp only [Pi.smul_apply, hv i hi, smul_zero]

omit [Fintype I] in
theorem coordSpace_mem {s : Finset I} {v : I → K} :
    v ∈ coordSpace K s ↔ ∀ i, i ∉ s → v i = 0 := Iff.rfl

/-- Restrict to the selected coordinates. -/
def coordView (K : Type*) [Field K] (s : Finset I) : coordSpace K s →ₗ[K] (s → K) where
  toFun v i := v.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
theorem coordView_bijective (K : Type*) [Field K] (s : Finset I) :
    Function.Bijective (coordView K s) := by
  constructor
  · intro u v he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrFun he ⟨i, hi⟩
    exact (u.property i hi).trans (v.property i hi).symm
  intro v
  let u := fun i => if h : i ∈ s then v ⟨i, h⟩ else 0
  have hu : u ∈ coordSpace K s := fun i hi => dif_neg hi
  refine ⟨⟨u, hu⟩, ?_⟩
  ext i
  change u i.val = v i
  exact dif_pos i.property

omit [Fintype I] in
theorem coordSpace_dim (K : Type*) [Field K] (s : Finset I) :
    finrank K (coordSpace K s) = s.card := by
  rw [(LinearEquiv.ofBijective _ (coordView_bijective K s)).finrank_eq, Module.finrank_pi,
    Fintype.card_coe]

omit [Fintype I] in
theorem coord_present (s : Finset I) (i : I)
    (h : ¬ coordSpace K s ≤ ker (LinearMap.proj i : Dual K (I → K))) : i ∈ s := by
  by_contra hi
  exact h fun _ hv => hv i hi

variable [LinearOrder J] [LinearOrder T] [Fintype J] [Fintype T]

def targetSlice (x y : I → ℕ) (F : CutFlag K (I → K) J) (G : CutFlag K (I → K) T)
    (ij : I × I) : ℕ :=
  ∑ j, row (LinearMap.proj ij.1) (LinearMap.proj ij.2)
    (coordSpace K (selected x y ij)) F G j

theorem targetSlice_bound (x y : I → ℕ)
    (F : CutFlag K (I → K) J) (G : CutFlag K (I → K) T) (ij : I × I) :
    targetSlice x y F G ij ≤ (claims x y ij).card * coefficient K := by
  by_cases hp : 0 < targetSlice x y F G ij
  · unfold targetSlice at hp ⊢
    have hn := slice_pos (K := K) (E := I → K) _ _ _ F G hp
    have hi := coord_present _ _ hn.1
    have hj := coord_present _ _ hn.2
    rw [claims, if_pos ⟨hi, hj⟩, Finset.card_erase_of_mem hi, ← coordSpace_dim K]
    exact slice_bound _ _ _ F G
  exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

theorem four_cut_flags (x y : I → ℕ) (hx : Function.Injective x) (hy : Function.Injective y)
    (F : CutFlag K (I → K) J) (G : CutFlag K (I → K) T) :
    (∑ ij, targetSlice x y F G ij) ≤ coefficient K * (Fintype.card I + 1).choose 3 := by
  calc
    _ ≤ ∑ ij, (claims x y ij).card * coefficient K :=
      Finset.sum_le_sum fun ij _ => targetSlice_bound x y F G ij
    _ = (∑ ij, (claims x y ij).card) * coefficient K := (Finset.sum_mul ..).symm
    _ ≤ (Fintype.card I + 1).choose 3 * coefficient K :=
      Nat.mul_le_mul_right _ (charge_bound x y hx hy)
    _ = _ := Nat.mul_comm _ _

#print axioms coordSpace_dim
#print axioms targetSlice_bound
#print axioms four_cut_flags

end
end TensorTDA.Flag
