import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The outgoing three-leaf star

The strict order has just 0 < 1, 0 < 2, 0 < 3. The four set elements
at the root are represented in the order 0,1,2,3. Each leaf has three
elements. The two sets of structure arrows are defined by 'labels'.
An arbitrary pair of subsets gives the strict two-slice matrix below.
No dimension or characteristic assumptions on the field are needed.
-/

namespace TensorTDA.Multirank
noncomputable section
universe u
variable (K : Type u) [Field K]

abbrev Root := Fin 4 → K
abbrev Leaf := Fin 3 → K
abbrev Leaves := Fin 3 → Leaf K

/-- The first two quotient maps are shared. The third identifies either
0 and 2 (triangle) or 2 and 3 (path). -/
def labels (path : Bool) : Fin 3 → Fin 4 → Fin 3 :=
  ![![0,0,1,2], ![1,0,0,2], if path then ![1,2,0,0] else ![0,1,0,2]]

def rows (path : Bool) (i : Fin 3) (x : Root K) : Leaf K :=
  ![![x 0 + x 1, x 2, x 3],
    ![x 1 + x 2, x 0, x 3],
    if path then ![x 2 + x 3, x 0, x 1] else ![x 0 + x 2, x 1, x 3]] i

def edge (path : Bool) (i : Fin 3) : Root K →ₗ[K] Leaf K where
  toFun := rows K path i
  map_add' := by
    intro x y
    funext j
    cases path <;> fin_cases i <;> fin_cases j <;>
      simp [rows, add_add_add_comm]
  map_smul' := by
    intro a x
    funext j
    cases path <;> fin_cases i <;> fin_cases j <;>
      simp [rows, mul_add]

theorem linearizes (path : Bool) (i : Fin 3) (j : Fin 4) :
    edge K path i (Pi.single j 1) = Pi.single (labels path i j) 1 := by
  change rows K path i _ = _
  funext k
  cases path <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [rows, labels]

/-- Both sets of arrows consist of surjections. -/
theorem edge_surjective (path : Bool) (i : Fin 3) :
    Function.Surjective (edge K path i) := by
  intro z
  let x : Root K :=
    ![![z 0, 0, z 1, z 2], ![z 1, z 0, 0, z 2],
      if path then ![z 1, z 2, z 0, 0] else ![z 0, z 1, 0, z 2]] i
  refine ⟨x, ?_⟩
  change rows K path i x = z
  funext k
  cases path <;> fin_cases i <;> fin_cases k <;> simp [rows, x]

/-- Label 0 is the unique root. An output grade is one of 1, 2, 3.
In the nilpotent operator the other source columns and root row vanish. -/
def block (path : Bool) (S T : Finset (Fin 4)) : Root K →ₗ[K] Leaves K :=
  LinearMap.pi (fun i => if 0 ∈ S ∧ i.succ ∈ T then edge K path i else 0)

theorem get_row (path : Bool) (S T : Finset (Fin 4)) (x : Root K) (i : Fin 3) :
    block K path S T x i =
    if 0 ∈ S ∧ i.succ ∈ T then edge K path i x else 0 := by
  change (if _ then edge K path i else 0) x = _
  split <;> rfl

theorem two_legs (path : Bool) (x : Root K)
    (h2 : edge K path 2 x = 0)
    (h : edge K path 0 x = 0 ∨ edge K path 1 x = 0) : x = 0 := by
  change rows K path 2 x = 0 at h2
  change rows K path 0 x = 0 ∨ rows K path 1 x = 0 at h
  have h20 := congrFun h2 0
  have h21 := congrFun h2 1
  have h22 := congrFun h2 2
  rcases h with h | h <;>
    have h0 := congrFun h 0 <;>
    have h1 := congrFun h 1 <;>
    have h' := congrFun h 2 <;>
    cases path <;> simp [rows] at h0 h1 h' h20 h21 h22 <;>
    funext i <;> fin_cases i <;> simp_all

theorem injective_block (path : Bool) (S T : Finset (Fin 4))
    (hr : 0 ∈ S) (ht : 3 ∈ T) (he : 1 ∈ T ∨ 2 ∈ T) :
    Function.Injective (block K path S T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  apply two_legs K path x
  · have k := congrFun h (2 : Fin 3)
    rw [get_row, if_pos ⟨hr,ht⟩] at k
    exact k
  · rcases he with a | b
    · left
      have k := congrFun h (0 : Fin 3)
      rw [get_row, if_pos ⟨hr,a⟩] at k
      exact k
    · right
      have k := congrFun h (1 : Fin 3)
      rw [get_row, if_pos ⟨hr,b⟩] at k
      exact k

def mr (path : Bool) (S T : Finset (Fin 4)) : ℕ :=
  Module.finrank K (LinearMap.range (block K path S T))

theorem multirank_equal (S T : Finset (Fin 4)) :
    mr K false S T = mr K true S T := by
  unfold mr
  by_cases hr : 0 ∈ S
  · by_cases ht : 3 ∈ T
    · by_cases he : 1 ∈ T ∨ 2 ∈ T
      · rw [LinearMap.finrank_range_of_inj (injective_block K false S T hr ht he),
            LinearMap.finrank_range_of_inj (injective_block K true S T hr ht he)]
      · have same : ∀ b c : Bool, (block K b S T).range ≤ (block K c S T).range := by
          intro b c z hz
          obtain ⟨x, rfl⟩ := hz
          obtain ⟨y,hy⟩ := edge_surjective K c 2 (edge K b 2 x)
          refine ⟨y, ?_⟩
          funext i
          rw [get_row, get_row]
          fin_cases i
          · rw [if_neg (fun e => he (.inl e.2)), if_neg (fun e => he (.inl e.2))]
          · rw [if_neg (fun e => he (.inr e.2)), if_neg (fun e => he (.inr e.2))]
          · rw [if_pos ⟨hr,ht⟩, if_pos ⟨hr,ht⟩]
            exact hy
        rw [le_antisymm (same false true) (same true false)]
    · have eq : block K false S T = block K true S T := by
        apply LinearMap.ext
        intro x
        funext i
        rw [get_row, get_row]
        fin_cases i
        · rfl
        · rfl
        · rw [if_neg (fun h => ht h.2), if_neg (fun h => ht h.2)]
      rw [eq]
  · have eq : block K false S T = block K true S T := by
      apply LinearMap.ext
      intro x
      funext i
      simp [get_row, hr]
    rw [eq]

/-- The full strict slice operator with absent rows and columns filled by zeros. -/
def operator (p : Bool) (S T : Finset (Fin 4)) :
    (Root K × Leaves K) →ₗ[K] (Root K × Leaves K) :=
  (LinearMap.inr K (Root K) (Leaves K)).comp
    ((block K p S T).comp (LinearMap.fst K (Root K) (Leaves K)))

theorem operator_action (p : Bool) (S T : Finset (Fin 4)) (x : Root K × Leaves K) :
    operator K p S T x = (0, fun i =>
        if 0 ∈ S ∧ i.succ ∈ T then edge K p i x.1 else 0) := by
  apply Prod.ext
  · rfl
  · funext i
    exact get_row K p S T x.1 i

theorem operator_square (p : Bool) (S T : Finset (Fin 4)) :
    (operator K p S T).comp (operator K p S T) = 0 := by
  ext x <;> simp [operator_action]

theorem operator_rank (p : Bool) (S T : Finset (Fin 4)) :
    Module.finrank K (operator K p S T).range = mr K p S T := by
  unfold operator mr
  have h : (LinearMap.fst K (Root K) (Leaves K)).range = ⊤ := by
    exact LinearMap.range_eq_top.mpr (fun v => ⟨(v,0), rfl⟩)
  rw [LinearMap.range_comp, LinearMap.range_comp, h, Submodule.map_top]
  exact (Submodule.equivMapOfInjective
          (LinearMap.inr K (Root K) (Leaves K))
          LinearMap.inr_injective (block K p S T).range).finrank_eq.symm

theorem all_slice_ranks (S T : Finset (Fin 4)) :
    Module.finrank K (operator K false S T).range =
    Module.finrank K (operator K true S T).range := by
  rw [operator_rank, operator_rank, multirank_equal]

def Isomorphic : Prop :=
  ∃ (f : Root K ≃ₗ[K] Root K) (g : Fin 3 → (Leaf K ≃ₗ[K] Leaf K)),
    ∀ i x, edge K true i (f x) = g i (edge K false i x)

theorem not_isomorphic : ¬ Isomorphic K := by
  rintro ⟨f,g,h⟩
  let x : Root K := ![1,-1,0,0]
  let y : Root K := ![0,1,-1,0]
  have hx : edge K false 0 x = 0 := by
    change rows K false 0 x = 0
    funext i
    fin_cases i <;> simp [rows, x]
  have hy : edge K false 1 y = 0 := by
    change rows K false 1 y = 0
    funext i
    fin_cases i <;> simp [rows, y]
  have hz : edge K false 2 (x+y) = 0 := by
    change rows K false 2 (x+y) = 0
    funext i
    fin_cases i <;> simp [rows, x, y]
  have a := h 0 x
  have b := h 1 y
  have c := h 2 (x+y)
  rw [hx,map_zero] at a
  rw [hy,map_zero] at b
  rw [hz,map_zero,f.map_add] at c
  change rows K true 0 (f x) = 0 at a
  change rows K true 1 (f y) = 0 at b
  change rows K true 2 (f x+f y) = 0 at c
  have a0 := congrFun a 0
  have a1 := congrFun a 1
  have a2 := congrFun a 2
  have b1 := congrFun b 1
  have c1 := congrFun c 1
  simp [rows] at a0 a1 a2 b1 c1
  have c0 : f x 0 = 0 := by simpa [b1] using c1
  have c' : f x 1 = 0 := by simpa [c0] using a0
  have z : f x = 0 := by
    funext i
    fin_cases i <;> simp [c0,c',a1,a2]
  have xx : x = 0 := f.injective (by rw [z,map_zero])
  have := congrFun xx 0
  simp [x] at this

theorem counterexample :
    (∀ b i j, edge K b i (Pi.single j 1) = Pi.single (labels b i j) 1) ∧
    (∀ S T, Module.finrank K (operator K false S T).range =
            Module.finrank K (operator K true S T).range) ∧ ¬ Isomorphic K :=
  ⟨linearizes K, all_slice_ranks K, not_isomorphic K⟩

#print axioms TensorTDA.Multirank.counterexample

end
end TensorTDA.Multirank
