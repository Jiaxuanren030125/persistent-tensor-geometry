import FlagCost
import FlagSplit

/-!
# The geometric multiplicity is subadditive in each interval
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]


def vertex (D : Fin 4 → Step K E) : Submodule K E := ⨅ i, (D i).2

def sides (D : Fin 4 → Step K E) : Fin 4 → Submodule K E :=
  fun i => vertex D ⊓ (D i).1

def localMass (D : Fin 4 → Step K E) : ℕ := mass (sides D)

def cube (a b c d : Step K E) : ℕ := localMass ![a, b, c, d]

theorem vertex_le (D : Fin 4 → Step K E) (i : Fin 4) : vertex D ≤ (D i).2 :=
  iInf_le _ i

theorem vertex_mono {A B : Fin 4 → Step K E} (h : ∀ i, (A i).2 ≤ (B i).2) :
    vertex A ≤ vertex B := iInf_mono h

variable [FiniteDimensional K E]

theorem local_cost (D : Step K E → Fin 4 → Step K E) (k : Fin 4)
    (hk : ∀ w, D w k = w) (ho : ∀ i, i ≠ k → ∀ w z, D w i = D z i) :
    IsCost (fun w => localMass (D w)) := by
  constructor
  · intro A
    apply mass_zero _ k
    intro j
    have h := vertex_le (D (A, A)) k
    rw [hk] at h
    unfold sides
    rw [hk]
    exact le_inf inf_le_left (inf_le_left.trans h)
  intro A B C hab hbc
  let H := sides (D (A, C))
  let U := sides (D (B, C))
  let L := sides (D (A, B))
  have hv : vertex (D (A, C)) = vertex (D (B, C)) := by
    unfold vertex
    apply iInf_congr
    intro i
    by_cases hi : i = k
    · rw [hi, hk, hk]
    rw [ho i hi (A, C) (B, C)]
  have hv' : vertex (D (A, B)) = vertex (D (A, C)) ⊓ B := by
    apply le_antisymm
    · refine le_inf (vertex_mono ?_) ?_
      · intro i
        by_cases hi : i = k
        · rw [hi, hk, hk]
          exact hbc
        rw [ho i hi (A, B) (A, C)]
      have ht := vertex_le (D (A, B)) k
      rw [hk] at ht
      exact ht
    apply le_iInf
    intro i
    by_cases hi : i = k
    · rw [hi, hk]
      exact inf_le_right
    rw [ho i hi (A, B) (A, C)]
    exact inf_le_left.trans (vertex_le _ i)
  have hle : H ≤ U := by
    intro i
    unfold H U sides
    rw [hv]
    by_cases hi : i = k
    · rw [hi, hk, hk]
      exact inf_le_inf le_rfl hab
    rw [ho i hi (A, C) (B, C)]
  have he : L = fun i => H i ⊓ B := by
    funext i
    unfold L H sides
    rw [hv', inf_right_comm]
    by_cases hi : i = k
    · rw [hi, hk, hk]
    rw [ho i hi (A, B) (A, C)]
  have hor : ∀ i, U i ≤ H i ∨ U i ≤ B := by
    intro i
    unfold U H sides
    rw [hv]
    by_cases hi : i = k
    · right
      rw [hi, hk]
      exact inf_le_right
    left
    rw [ho i hi (B, C) (A, C)]
  change mass H ≤ mass L + mass U
  rw [he, add_comm]
  exact mass_split hle hor

theorem cube_cost1 (b c d : Step K E) : IsCost (fun a => cube a b c d) := by
  apply local_cost (fun a => ![a, b, c, d]) 0 (fun _ => rfl)
  intro i hi w z
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem cube_cost2 (a c d : Step K E) : IsCost (fun b => cube a b c d) := by
  apply local_cost (fun b => ![a, b, c, d]) 1 (fun _ => rfl)
  intro i hi w z
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem cube_cost3 (a b d : Step K E) : IsCost (fun c => cube a b c d) := by
  apply local_cost (fun c => ![a, b, c, d]) 2 (fun _ => rfl)
  intro i hi w z
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem cube_cost4 (a b c : Step K E) : IsCost (fun d => cube a b c d) := by
  apply local_cost (fun d => ![a, b, c, d]) 3 (fun _ => rfl)
  intro i hi w z
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem cube_eq (a b c d : Step K E) :
    cube a b c d =
    finrank K (Homology (fun i => (![a, b, c, d] i).1.submoduleOf (vertex ![a, b, c, d]))) := by
  let D := ![a, b, c, d]
  have he : (fun i => ((sides D) i).submoduleOf (vertex D)) =
      fun i => (D i).1.submoduleOf (vertex D) := by
    funext i
    ext x
    change (x : E) ∈ vertex D ⊓ (D i).1 ↔ (x : E) ∈ (D i).1
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  have hm := mass_restrict (sides D) (vertex D) (fun _ => inf_le_left)
  rw [he, mass_eq] at hm
  exact hm.symm

#print axioms cube_eq
#print axioms local_cost
#print axioms cube_cost1
#print axioms cube_cost2
#print axioms cube_cost3
#print axioms cube_cost4

end
end TensorTDA.Flag
