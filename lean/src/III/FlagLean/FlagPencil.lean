import FlagGeometry

/-!
# Exact computation for a pencil of hyperplanes

In rank two the intersection of any distinct pair is the common kernel.
For a fixed hyperplane we sum all its copies, reducing modulo that kernel.
This gives a detector on the quotient by the actual pairwise boundaries.
It proves that adding a new distinct slot contributes exactly one dimension.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

open scoped Classical

def Pencil (H : I → Submodule K E) : Prop :=
  ∀ ⦃i j⦄, H i ≠ H j → H i ⊓ H j = core H

variable [DecidableEq I] (H : I → Submodule K E)

def shared (a : I) : core H →ₗ[K] Glued H :=
  (slot H a).comp (Submodule.inclusion (core_le H a))

theorem shared_slot (a i : I) (x : core H) :
    shared H a x = slot H i ⟨x, core_le H i x.property⟩ :=
  slot_eq H a i x _ _

theorem shared_le (a i : I) : range (shared H a) ≤ range (slot H i) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (shared_slot H a i x).symm⟩

/-- During the induction we keep one copy of the common kernel even at the empty set. -/
def portion (a : I) (s : Finset I) : Submodule K (Glued H) :=
  range (shared H a) ⊔ ⨆ i ∈ s, range (slot H i)

theorem slot_le_portion (a : I) {s : Finset I} {i : I} (hi : i ∈ s) :
    range (slot H i) ≤ portion H a s :=
  by
    unfold portion
    refine le_trans ?_ le_sup_right
    exact le_iSup₂_of_le i hi le_rfl

theorem portion_insert (a i : I) (s : Finset I) :
    portion H a (insert i s) = range (slot H i) ⊔ portion H a s := by
  simp only [portion, Finset.iSup_insert, sup_left_comm (range (shared H a))]

variable [Fintype I]

theorem portion_all (a : I) : portion H a Finset.univ = ⊤ :=
  slots_generate H fun i => slot_le_portion H a (Finset.mem_univ i)

theorem shared_injective (a : I) : Function.Injective (shared H a) :=
  (slot_injective H a).comp (Submodule.inclusion_injective (core_le H a))

def detectAt (i j : I) : E →ₗ[K] E ⧸ core H :=
  if H j = H i then (core H).mkQ else 0

variable {H}

omit [Fintype I] [DecidableEq I] in
theorem Pencil.compatible (h : Pencil H) (i j k : I) (x : E)
    (hj : x ∈ H j) (hk : x ∈ H k) : detectAt H i j x = detectAt H i k x := by
  by_cases he : H j = H k
  · simp only [detectAt, he]
  have hc : x ∈ core H := (h he) ▸ (show x ∈ H j ⊓ H k from ⟨hj, hk⟩)
  have hz : (core H).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hc
  unfold detectAt
  split <;> split <;> simp only [hz, zero_apply]

def detector (h : Pencil H) (i : I) : Glued H →ₗ[K] E ⧸ core H :=
  (boundaries H).liftQ (combine H (detectAt H i)) (boundaries_le H _ (h.compatible i))

theorem detector_slot (h : Pencil H) (i j : I) (x : H j) :
    detector h i (slot H j x) = detectAt H i j x :=
  combine_unitAt H _ j x

theorem portion_detect (h : Pencil H) (a i : I) (s : Finset I)
    (hi : H i ∉ s.image H) :
    portion H a s ≤ ker (detector h i) := by
  refine sup_le ?_ (iSup₂_le fun j hj => ?_)
  · rintro _ ⟨x, rfl⟩
    rw [mem_ker, shared_slot H a i, detector_slot, detectAt, if_pos rfl]
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.property
  · rintro _ ⟨x, rfl⟩
    have hn : H j ≠ H i := fun he => hi (Finset.mem_image.mpr ⟨j, hj, he⟩)
    rw [mem_ker, detector_slot, detectAt, if_neg hn, zero_apply]

theorem portion_inf (h : Pencil H) (a i : I) (s : Finset I)
    (hi : H i ∉ s.image H) :
    range (slot H i) ⊓ portion H a s = range (shared H a) := by
  apply le_antisymm _ (le_inf (shared_le H a i) le_sup_left)
  rintro _ ⟨⟨⟨x, hx⟩, rfl⟩, hz⟩
  have he := portion_detect h a i s hi hz
  rw [mem_ker, detector_slot, detectAt, if_pos rfl, mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at he
  exact ⟨⟨x, he⟩, shared_slot H a i ⟨x, he⟩⟩

variable [FiniteDimensional K E]

theorem portion_dim (h : Pencil H) (h1 : ∀ i, finrank K (H i) = finrank K (core H) + 1)
    (a : I) (s : Finset I) :
    finrank K (portion H a s) = finrank K (core H) + (s.image H).card := by
  have hs := LinearMap.finrank_range_of_inj (shared_injective H a)
  induction s using Finset.induction_on with
  | empty =>
    have hz : (⨆ i ∈ (∅ : Finset I), range (slot H i)) = ⊥ :=
      eq_bot_iff.mpr (iSup₂_le fun i hi => False.elim (Finset.notMem_empty i hi))
    rw [portion, hz, sup_bot_eq, hs, Finset.image_empty, Finset.card_empty, add_zero]
  | @insert i s _ ih =>
    rw [portion_insert, Finset.image_insert]
    by_cases hi : H i ∈ s.image H
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      have hle := (range_slot_le H he.ge).trans (slot_le_portion H a hj)
      rw [sup_eq_right.mpr hle, Finset.insert_eq_of_mem hi]
      exact ih
    rw [Finset.card_insert_of_notMem hi]
    have hd := finrank_sup_add_finrank_inf_eq (range (slot H i)) (portion H a s)
    rw [portion_inf h a i s hi, hs, LinearMap.finrank_range_of_inj (slot_injective H i),
      h1, ih] at hd
    omega

/-- Count distinct kernels, so proportional nonzero forms count once. -/
def countWalls (p : I → Dual K E) := (Finset.univ.image (walls p)).card

omit [DecidableEq I] [Fintype I] in
theorem pencil_of_rank_two (p : I → Dual K E) (hp : ∀ i, p i ≠ 0)
    (hr : normalRank p = 2) : Pencil (walls p) := by
  have h := core_dim p
  rw [hr] at h
  exact fun _ _ hij => (walls_codimOne p hp).inf_eq_core (by omega) hij

variable [Nonempty I]

theorem homology_rank_two (p : I → Dual K E) (hp : ∀ i, p i ≠ 0)
    (hr : normalRank p = 2) :
    finrank K (Homology (walls p)) + 2 = countWalls p := by
  obtain ⟨a, b, hab⟩ := distinct_walls p hp hr.ge
  have h := pencil_of_rank_two p hp hr
  have hH := walls_codimOne p hp
  have hd := core_dim p
  have h1 : ∀ i, finrank K (walls p i) = finrank K (core (walls p)) + 1 :=
    fun i => by have := hH i; omega
  have hq := portion_dim h h1 a Finset.univ
  rw [portion_all, finrank_top] at hq
  have ha : range (augment (walls p)) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hH.sup_eq hab]
    exact sup_le (le_range_augment _ _) (le_range_augment _ _)
  have hx := (augment (walls p)).finrank_range_add_finrank_ker
  rw [ha, finrank_top] at hx
  rw [(homologyEquiv _).finrank_eq]
  unfold countWalls
  omega

theorem homology_formula (p : I → Dual K E) :
    finrank K (Homology (walls p)) =
      if (∀ i, p i ≠ 0) ∧ normalRank p = 2 then countWalls p - 2 else 0 := by
  split
  · rename_i h
    have := homology_rank_two p h.1 h.2
    omega
  rename_i h
  by_cases hp : ∀ i, p i ≠ 0
  · have hr : normalRank p ≠ 2 := fun he => h ⟨hp, he⟩
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · exact zero_of_rank_le_one p (by omega)
    exact zero_of_rank_ge_three p (by omega)
  obtain ⟨i, hi⟩ := not_forall.mp hp
  exact zero_of_zero_form p (not_not.mp hi)

theorem homology_pos_iff (p : I → Dual K E) :
    0 < finrank K (Homology (walls p)) ↔
      (∀ i, p i ≠ 0) ∧ normalRank p = 2 ∧ 3 ≤ countWalls p := by
  rw [homology_formula]
  split
  · rename_i h
    constructor
    · exact fun hpos => ⟨h.1, h.2, by omega⟩
    exact fun hh => by have := hh.2.2; omega
  rename_i h
  exact iff_of_false (by omega) fun hh => h ⟨hh.1, hh.2.1⟩

#print axioms portion_inf
#print axioms portion_dim
#print axioms homology_rank_two
#print axioms homology_formula
#print axioms homology_pos_iff

end
end TensorTDA.Flag
