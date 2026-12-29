import FlagLocal
import FlagRefine
import FlagExact

/-!
# Comparing the full grid across four independent refinements
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

open scoped Classical
variable {A B C D A' B' C' D' : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D']

def Finer (a : A → Step K E) (a' : A' → Step K E) : Prop :=
  ∀ f : Step K E → ℕ, IsCost f → (∑ i, f (a i)) ≤ ∑ j, f (a' j)

theorem cost_sum (f : Step K E → A → ℕ) (h : ∀ i, IsCost (fun w => f w i)) :
    IsCost (fun w => ∑ i, f w i) where
  zero U := Finset.sum_eq_zero (fun i _ => (h i).zero U)
  split hab hbc := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).split hab hbc

def gridMass (a : A → Step K E) (b : B → Step K E) (c : C → Step K E) (d : D → Step K E) :=
  ∑ i, ∑ j, ∑ k, ∑ l, cube (a i) (b j) (c k) (d l)

theorem grid_refine [FiniteDimensional K E]
    {a : A → Step K E} {b : B → Step K E} {c : C → Step K E} {d : D → Step K E}
    {a' : A' → Step K E} {b' : B' → Step K E} {c' : C' → Step K E} {d' : D' → Step K E}
    (ha : Finer a a') (hb : Finer b b') (hc : Finer c c') (hd : Finer d d') :
    gridMass a b c d ≤ gridMass a' b' c' d' := by
  calc
    _ ≤ gridMass a' b c d := ha (fun w => ∑ j, ∑ k, ∑ l, cube w (b j) (c k) (d l))
      (cost_sum _ fun j => cost_sum _ fun k => cost_sum _ fun l => cube_cost1 _ _ _)
    _ ≤ gridMass a' b' c d := Finset.sum_le_sum fun i _ =>
      hb (fun w => ∑ k, ∑ l, cube (a' i) w (c k) (d l))
        (cost_sum _ fun k => cost_sum _ fun l => cube_cost2 _ _ _)
    _ ≤ gridMass a' b' c' d := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      hc (fun w => ∑ l, cube (a' i) (b' j) w (d l)) (cost_sum _ fun l => cube_cost3 _ _ _)
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => hd _ (cube_cost4 (a' i) (b' j) (c' k))

variable [Fintype I]

def coords (K : Type*) [Field K] (x : I → ℕ) (i : I) : Step K (I → K) :=
  (strictCoord K x i, coordSpace K (Finset.univ.filter fun k => x k ≤ x i))

theorem coords_inf (K : Type*) [Field K] (x y : I → ℕ) (i j : I) :
    (coords K x i).2 ⊓ (coords K y j).2 = coordSpace K (selected x y (i,j)) := by
  ext v
  simp only [coords, Submodule.mem_inf, coordSpace_mem, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_selected]
  constructor
  · rintro ⟨h, h'⟩ k hk
    by_cases hx : x k ≤ x i
    · exact h' k fun hy => hk ⟨hx, hy⟩
    exact h k hx
  intro h
  exact ⟨fun k hk => h k fun he => hk he.1, fun k hk => h k fun he => hk he.2⟩

theorem vertex_eq (a b c d : Step K E) :
    vertex ![a,b,c,d] = a.2 ⊓ b.2 ⊓ c.2 ⊓ d.2 := by
  apply le_antisymm
  · exact le_inf (le_inf (le_inf (vertex_le _ 0) (vertex_le _ 1))
      (vertex_le _ 2)) (vertex_le _ 3)
  apply le_iInf
  intro i
  fin_cases i
  · exact inf_le_left.trans (inf_le_left.trans inf_le_left)
  · exact inf_le_left.trans (inf_le_left.trans inf_le_right)
  · exact inf_le_left.trans inf_le_right
  exact inf_le_right

variable {J T : Type*} [LinearOrder J] [LinearOrder T]

theorem cube_beta (x y : I → ℕ) (F : ThinFlag K (I → K) J) (G : ThinFlag K (I → K) T)
    (i l : I) (j : J) (t : T) :
    cube (coords K x i) (coords K y l) (F.atStep j) (G.atStep t) =
      betaOne x y F G (i,l) j t := by
  rw [cube_eq, vertex_eq, coords_inf]
  rw [show coordSpace K (selected x y (i,l)) ⊓ (F.atStep j).2 ⊓ (G.atStep t).2 =
    fibre x y F G (i,l) j t from rfl]
  unfold betaOne
  have he : (fun r => (![coords K x i, coords K y l, F.atStep j, G.atStep t] r).1.submoduleOf
      (fibre x y F G (i,l) j t)) = predecessors x y F G (i,l) j t := by
    funext r
    fin_cases r <;> rfl
  rw [← he]

variable [Fintype J] [Fintype T]

theorem grid_thin (x y : I → ℕ) (hx : Function.Injective x) (hy : Function.Injective y)
    (F : ThinFlag K (I → K) J) (G : ThinFlag K (I → K) T) :
    gridMass (coords K x) (coords K y) F.atStep G.atStep ≤
      coefficient K * (Fintype.card I + 1).choose 3 := by
  have h := four_flags x y F G hx hy
  rw [Fintype.sum_prod_type] at h
  unfold gridMass
  simp_rw [cube_beta]
  exact h

theorem grid_source (x y : I → ℕ) (hx : Function.Injective x) (hy : Function.Injective y)
    (F : ChainFlag K (I → K) J) (G : ChainFlag K (I → K) T) :
    gridMass (coords K x) (coords K y) F.atStep G.atStep ≤
      coefficient K * (Fintype.card I + 1).choose 3 := by
  obtain ⟨s, hs⟩ := F.chain.exists_subset_flag
  obtain ⟨u, hu⟩ := G.chain.exists_subset_flag
  letI : Fintype s := @Fintype.ofFinite _ (maxChain_finite s)
  letI : Fintype u := @Fintype.ofFinite _ (maxChain_finite u)
  apply le_trans _ (grid_thin x y hx hy (thin s) (thin u))
  exact grid_refine (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (refine_source F s hs) (refine_source G u hu)

#print axioms grid_refine
#print axioms cube_beta
#print axioms grid_thin
#print axioms grid_source

end
end TensorTDA.Flag
