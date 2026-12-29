import FlagCost

/-!
# Simultaneous refinement of an arbitrary source chain
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

open scoped Classical
variable {J : Type*} [LinearOrder J] [Fintype J] [FiniteDimensional K E]

abbrev MaxChain (K E : Type*) [Field K] [AddCommGroup E] [Module K E] :=
  _root_.Flag (Submodule K E)

theorem maxChain_finite (s : MaxChain K E) : Finite s := by
  let d : s → Fin (finrank K E + 1) :=
    fun a => ⟨finrank K a.val, Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
  apply Finite.of_injective d
  intro a b he
  have hd : finrank K a.val = finrank K b.val := congrArg Fin.val he
  apply Subtype.ext
  rcases s.le_or_le a.property b.property with h | h
  · exact eq_of_le_of_finrank_le h hd.ge
  exact (eq_of_le_of_finrank_le h hd.le).symm

theorem maxChain_width (s : MaxChain K E) (b : s) :
    finrank K b.val ≤ finrank K (lower (fun u : s => u.val) b) + 1 := by
  let P := lower (fun u : s => u.val) b
  have hle : P ≤ b.val := lower_le (s := fun u : s => u.val) (fun _ _ h => h) _
  rcases hle.eq_or_lt with he | hlt
  · change finrank K b.val ≤ finrank K P + 1
    rw [he]
    exact Nat.le_succ _
  obtain ⟨x, hx, hn⟩ := SetLike.exists_of_lt hlt
  obtain ⟨g, hg, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hker : P ≤ ker g := by
    intro y hy
    rw [mem_ker, ← Submodule.mem_bot K, ← hmap]
    exact ⟨y, hy, rfl⟩
  have hne : g.domRestrict b.val ≠ 0 := fun hz => hg (LinearMap.congr_fun hz ⟨x, hx⟩)
  have hdim := ker_step hne
  let M := b.val ⊓ ker g
  have hM : M ∈ s := by
    apply _root_.Flag.mem_iff_forall_le_or_ge.mpr
    intro A hA
    let a : s := ⟨A, hA⟩
    rcases lt_or_ge a b with hab | hba
    · exact Or.inr ((lower_contains (fun u : s => u.val) hab).trans (le_inf hle hker))
    exact Or.inl (inf_le_left.trans (show b.val ≤ A from hba))
  let m : s := ⟨M, hM⟩
  have hlt' : m < b := by
    change M < b.val
    exact lt_of_le_of_ne inf_le_left fun he => hg ((show x ∈ M from he.ge hx).2)
  have hmp : M ≤ P := lower_contains (fun u : s => u.val) hlt'
  exact hdim.ge.trans (Nat.add_le_add_right (finrank_mono hmp) 1)

def thin (s : MaxChain K E) : ThinFlag K E s where
  space := fun u => u.val
  prior := lower (fun u : s => u.val)
  le := fun _ => lower_le (s := fun u : s => u.val) (fun _ _ h => h) _
  earlier := fun _ _ h => lower_contains (fun u : s => u.val) h
  width := maxChain_width s

theorem refine_source (F : ChainFlag K E J) (s : MaxChain K E) [Fintype s]
    (hs : Set.range F.prior ∪ Set.range F.space ⊆ (s : Set (Submodule K E)))
    (f : Step K E → ℕ) (hf : IsCost f) :
    (∑ j, f (F.atStep j)) ≤ ∑ a : s, f ((thin s).atStep a) := by
  let a : J → s := fun j => ⟨F.prior j, hs (Or.inl ⟨j, rfl⟩)⟩
  let b : J → s := fun j => ⟨F.space j, hs (Or.inr ⟨j, rfl⟩)⟩
  have hab : ∀ j, a j ≤ b j := fun j => F.le j
  have hs' : Monotone (fun u : s => u.val) := fun _ _ h => h
  calc
    _ ≤ ∑ j, ∑ z ∈ segment (a j) (b j), f ((thin s).atStep z) :=
      Finset.sum_le_sum fun j _ => segment_cost _ hs' f hf (hab j)
    _ ≤ _ := sum_segments a b (fun _ _ hij => F.earlier hij) _

#print axioms maxChain_width
#print axioms refine_source

end
end TensorTDA.Flag
