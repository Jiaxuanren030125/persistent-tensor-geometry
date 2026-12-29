import FlagGrid
import FlagSteps

/-!
# Four flags on the refined grid

The input here is purely geometric. No normals, ranks, Betti numbers, or
local inequalities are supplied. The four predecessor spaces are defined
using strict target inequalities and the two actual source predecessors.
-/

namespace TensorTDA.Flag
noncomputable section
open Module Submodule LinearMap
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [LinearOrder J] [LinearOrder T]

/-- Part of a target coordinate flag strictly before the step labelled by `i`. -/
def strictCoord (K : Type*) [Field K] (x : I → ℕ) (i : I) : Submodule K (I → K) :=
  coordSpace K (Finset.univ.filter fun k => x k < x i)

theorem strictCoord_ker (x : I → ℕ) (hx : Function.Injective x) (i : I)
    {U : Submodule K (I → K)} (h : ∀ (v : U) k, x i < x k → v.val k = 0) :
    (strictCoord K x i).submoduleOf U =
      ker ((LinearMap.proj i : Dual K (I → K)).domRestrict U) := by
  ext v
  change (∀ k, k ∉ Finset.univ.filter (fun k => x k < x i) → v.val k = 0) ↔ v.val i = 0
  constructor
  · exact fun hv => hv i (by simp)
  intro hv k hn
  rcases lt_trichotomy (x k) (x i) with hlt | he | hgt
  · exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
  · rw [hx he]
    exact hv
  exact h v k hgt

variable (x y : I → ℕ) (F : ThinFlag K (I → K) J) (G : ThinFlag K (I → K) T)

/-- The fibre at target label pair `ij` and source levels `j,t`. -/
def fibre (ij : I × I) (j : J) (t : T) : Submodule K (I → K) :=
  coordSpace K (selected x y ij) ⊓ F.space j ⊓ G.space t

/-- Genuine predecessors, viewed as subspaces of the fibre. -/
def predecessors (ij : I × I) (j : J) (t : T) :
    Fin 4 → Submodule K (fibre x y F G ij j t) :=
  let Z := fibre x y F G ij j t
  ![(strictCoord K x ij.1).submoduleOf Z, (strictCoord K y ij.2).submoduleOf Z,
    (F.prior j).submoduleOf Z, (G.prior t).submoduleOf Z]

/-- Multiplicity at the vertex, computed as cycles modulo pairwise boundaries. -/
def betaOne (ij : I × I) (j : J) (t : T) : ℕ :=
  finrank K (Homology (predecessors x y F G ij j t))

theorem predecessors_eq (hx : Function.Injective x) (hy : Function.Injective y)
    (ij : I × I) (j : J) (t : T) :
    predecessors x y F G ij j t =
      walls (restrictForms
        (addFourth (thirdForms (LinearMap.proj ij.1) (LinearMap.proj ij.2) F.cuts j)
          (G.cuts.form t)) (fibre x y F G ij j t)) := by
  let Z := fibre x y F G ij j t
  have hZ : Z ≤ coordSpace K (selected x y ij) := inf_le_left.trans inf_le_left
  funext i
  fin_cases i
  · apply strictCoord_ker x hx ij.1 (U := Z)
    intro v k hk
    exact hZ v.property k (fun h => hk.not_ge (mem_selected.mp h).1)
  · apply strictCoord_ker y hy ij.2 (U := Z)
    intro v k hk
    exact hZ v.property k (fun h => hk.not_ge (mem_selected.mp h).2)
  · exact F.restrict_prior j (U := Z) (inf_le_left.trans inf_le_right)
  exact G.restrict_prior t (U := Z) inf_le_right

theorem betaOne_eq (hx : Function.Injective x) (hy : Function.Injective y)
    (ij : I × I) (j : J) (t : T) :
    betaOne x y F G ij j t = entry (LinearMap.proj ij.1) (LinearMap.proj ij.2)
      (coordSpace K (selected x y ij)) F.cuts G.cuts j t := by
  rw [betaOne, predecessors_eq x y F G hx hy]
  rfl

variable [Fintype J] [Fintype T]

/-- The field-sensitive four-flag bound for the refined intersection module. -/
theorem four_flags (hx : Function.Injective x) (hy : Function.Injective y) :
    (∑ ij, ∑ j, ∑ t, betaOne x y F G ij j t) ≤
      coefficient K * (Fintype.card I + 1).choose 3 := by
  simp_rw [betaOne_eq x y F G hx hy]
  exact four_cut_flags x y hx hy F.cuts G.cuts

theorem four_flags_binary (hx : Function.Injective x) (hy : Function.Injective y)
    (hk : Nat.card K = 2) :
    (∑ ij, ∑ j, ∑ t, betaOne x y F G ij j t) ≤ (Fintype.card I + 1).choose 3 := by
  simpa only [coefficient, if_pos hk, one_mul] using four_flags x y F G hx hy

#print axioms predecessors_eq
#print axioms betaOne_eq
#print axioms four_flags
#print axioms four_flags_binary

end
end TensorTDA.Flag
