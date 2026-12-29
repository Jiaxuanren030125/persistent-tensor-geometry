import FlagRows

/-!
# Thin flags and linear cuts

A thin flag may have repeated steps, including a zero first fibre. Each
predecessor is either the current subspace or a hyperplane therein.
We construct the cutting forms in the common ambient space.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

variable {J : Type*} [LinearOrder J]

structure ThinFlag (K E J : Type*) [Field K] [AddCommGroup E] [Module K E] [LinearOrder J] where
  space : J → Submodule K E
  prior : J → Submodule K E
  le : ∀ j, prior j ≤ space j
  earlier : ∀ ⦃i j⦄, i < j → space i ≤ prior j
  width : ∀ j, finrank K (space j) ≤ finrank K (prior j) + 1

variable [FiniteDimensional K E]

theorem cut_exists {P U : Submodule K E} (h : P ≤ U)
    (hd : finrank K U ≤ finrank K P + 1) : ∃ g : Dual K E, P = U ⊓ ker g := by
  rcases h.eq_or_lt with he | hlt
  · exact ⟨0, by rw [ker_zero, inf_top_eq, he]⟩
  obtain ⟨x, hx, hn⟩ := SetLike.exists_of_lt hlt
  obtain ⟨g, hg, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hker : P ≤ ker g := by
    intro y hy
    rw [mem_ker, ← Submodule.mem_bot K, ← hmap]
    exact ⟨y, hy, rfl⟩
  have hne : g.domRestrict U ≠ 0 := fun hz => hg (LinearMap.congr_fun hz ⟨x, hx⟩)
  have := ker_step hne
  exact ⟨g, eq_of_le_of_finrank_le (le_inf h hker) (by omega)⟩

def ThinFlag.cuts (F : ThinFlag K E J) : CutFlag K E J where
  space := F.space
  form j := (cut_exists (F.le j) (F.width j)).choose
  earlier := by
    intro i j hij
    exact (F.earlier hij).trans_eq (cut_exists (F.le j) (F.width j)).choose_spec

theorem ThinFlag.cuts_prior (F : ThinFlag K E J) (j : J) :
    F.prior j = F.space j ⊓ ker (F.cuts.form j) :=
  (cut_exists (F.le j) (F.width j)).choose_spec

theorem ThinFlag.restrict_prior (F : ThinFlag K E J) (j : J)
    {U : Submodule K E} (h : U ≤ F.space j) :
    (F.prior j).submoduleOf U = ker ((F.cuts.form j).domRestrict U) := by
  ext x
  rw [F.cuts_prior]
  change (x : E) ∈ F.space j ⊓ ker (F.cuts.form j) ↔ F.cuts.form j x = 0
  exact ⟨fun hx => hx.2, fun hx => ⟨h x.property, hx⟩⟩

#print axioms cut_exists
#print axioms ThinFlag.restrict_prior

end
end TensorTDA.Flag
