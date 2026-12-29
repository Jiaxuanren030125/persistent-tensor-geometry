import FlagField

/-!
# The fourth flag has a unique contributing jump

The rank of the first three forms is monotone under enlargement of the
fibre. Positive first homology forces this rank to jump from one on the
fourth predecessor to two on the fibre.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

open scoped Classical

def restrictForms (p : I → Dual K E) (U : Submodule K E) : I → Dual K U :=
  fun i => (p i).domRestrict U

def addFourth (f : Fin 3 → Dual K E) (g : Dual K E) : Fin 4 → Dual K E :=
  ![f 0, f 1, f 2, g]

def contribution (p : Fin 4 → Dual K E) (U : Submodule K E) : ℕ :=
  finrank K (Homology (walls (restrictForms p U)))

theorem restrict_core (p : I → Dual K E) (U : Submodule K E) :
    core (walls (restrictForms p U)) = (U ⊓ core (walls p)).submoduleOf U := by
  ext x
  change x ∈ core (walls (restrictForms p U)) ↔ (x : E) ∈ U ⊓ core (walls p)
  simp only [core, Submodule.mem_iInf, walls, restrictForms, mem_ker, domRestrict_apply,
    Submodule.mem_inf, x.property, true_and]

theorem restrict_ker (g : Dual K E) (U : Submodule K E) :
    ker (g.domRestrict U) = (U ⊓ ker g).submoduleOf U := by
  ext x
  change g x = 0 ↔ (x : E) ∈ U ⊓ ker g
  exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩

theorem core_addFourth (f : Fin 3 → Dual K E) (g : Dual K E) :
    core (walls (addFourth f g)) = core (walls f) ⊓ ker g := by
  ext x
  rw [core, core, Submodule.mem_iInf, Submodule.mem_inf, Submodule.mem_iInf]
  constructor
  · intro h
    refine ⟨?_, h 3⟩
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
  rintro ⟨h, hg⟩ i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact hg

variable [FiniteDimensional K E]

theorem rankOn_dim (p : I → Dual K E) (U : Submodule K E) :
    finrank K (U ⊓ core (walls p) : Submodule K E) + normalRank (restrictForms p U) =
      finrank K U := by
  have h := core_dim (restrictForms p U)
  have hle : U ⊓ core (walls p) ≤ U := inf_le_left
  rw [restrict_core, (submoduleOfEquivOfLe hle).finrank_eq] at h
  exact h

theorem rankOn_sup (p : I → Dual K E) (U : Submodule K E) :
    normalRank (restrictForms p U) + finrank K (core (walls p)) =
      finrank K (U ⊔ core (walls p) : Submodule K E) := by
  have := rankOn_dim p U
  have := finrank_sup_add_finrank_inf_eq U (core (walls p))
  omega

theorem rankOn_mono (p : I → Dual K E) {U V : Submodule K E} (h : U ≤ V) :
    normalRank (restrictForms p U) ≤ normalRank (restrictForms p V) := by
  have hs := finrank_mono (sup_le_sup_right h (core (walls p)))
  have := rankOn_sup p U
  have := rankOn_sup p V
  omega

theorem ker_step {g : Dual K E} {U : Submodule K E} (hg : g.domRestrict U ≠ 0) :
    finrank K (U ⊓ ker g : Submodule K E) + 1 = finrank K U := by
  have h := Dual.finrank_ker_add_one_of_ne_zero hg
  have hle : U ⊓ ker g ≤ U := inf_le_left
  rw [restrict_ker, (submoduleOfEquivOfLe hle).finrank_eq] at h
  exact h

omit [FiniteDimensional K E] in
theorem distinct_first_three (f : Fin 3 → Dual K E) (g : Dual K E)
    (h : 3 ≤ countWalls (addFourth f g)) : ∃ i j, walls f i ≠ walls f j := by
  by_contra hn
  have he : ∀ i, walls f i = walls f 0 := fun i => by
    by_contra hi
    exact hn ⟨i, 0, hi⟩
  have hs : Finset.univ.image (walls (addFourth f g)) ⊆ {walls f 0, ker g} := by
    intro V hV
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    rw [Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inl (he 1)
    · exact Or.inl (he 2)
    · exact Or.inr rfl
  have hle := Finset.card_le_card hs
  have hc := Finset.card_insert_le (walls f 0) ({ker g} : Finset (Submodule K E))
  rw [Finset.card_singleton] at hc
  unfold countWalls at h
  omega

theorem first_rank (f : Fin 3 → Dual K E) (g : Dual K E)
    (h : 0 < finrank K (Homology (walls (addFourth f g)))) :
    normalRank f = 2 ∧ g ∈ span K (Set.range f) ∧ g ≠ 0 := by
  obtain ⟨hp, hr, hq⟩ := (homology_pos_iff _).mp h
  obtain ⟨i, j, hij⟩ := distinct_first_three f g hq
  have hf : ∀ k, f k ≠ 0 := by
    intro k
    fin_cases k
    · exact hp 0
    · exact hp 1
    · exact hp 2
  have hi := (walls_codimOne f hf).inf_dim hij
  have hle : core (walls f) ≤ walls f i ⊓ walls f j :=
    le_inf (core_le _ _) (core_le _ _)
  have hdim := finrank_mono hle
  have hd := core_dim f
  have hfull := core_dim (addFourth f g)
  rw [core_addFourth] at hfull
  have hc := finrank_mono (show core (walls f) ⊓ ker g ≤ core (walls f) from inf_le_left)
  have he : core (walls (addFourth f g)) = core (walls f) := by
    rw [core_addFourth]
    exact eq_of_le_of_finrank_le inf_le_left (by omega)
  rw [core_eq, core_eq] at he
  have hs := congrArg Submodule.dualAnnihilator he
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq] at hs
  refine ⟨by omega, ?_, hp 3⟩
  rw [← hs]
  exact subset_span ⟨3, rfl⟩

theorem fourth_jump (f : Fin 3 → Dual K E) (g : Dual K E) (U : Submodule K E)
    (h : 0 < contribution (addFourth f g) U) :
    normalRank (restrictForms f (U ⊓ ker g)) = 1 ∧
      normalRank (restrictForms f U) = 2 ∧
      g.domRestrict U ∈ span K (Set.range (restrictForms f U)) ∧ g.domRestrict U ≠ 0 := by
  have he : restrictForms (addFourth f g) U =
      addFourth (restrictForms f U) (g.domRestrict U) := by
    funext i
    fin_cases i <;> rfl
  have hh := h
  unfold contribution at hh
  rw [he] at hh
  obtain ⟨hr, hm, hn⟩ := first_rank _ _ hh
  have hp := ((homology_pos_iff _).mp h).2.1
  have hdim := rankOn_dim (addFourth f g) U
  rw [core_addFourth, inf_comm (core (walls f)) (ker g), ← inf_assoc] at hdim
  have hpre := rankOn_dim f (U ⊓ ker g)
  have hstep := ker_step hn
  refine ⟨?_, hr, hm, hn⟩
  omega

#print axioms first_rank
#print axioms rankOn_mono
#print axioms fourth_jump

end
end TensorTDA.Flag
