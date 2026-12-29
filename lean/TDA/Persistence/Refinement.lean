import TDA.Persistence.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Common refinements for finite sums of planar upset indicators

We prove the special case of Bjerkevik's Theorem 4.23 used by Ren.
At shift zero, invertibility gives two permutations, each witnessing
containments in one direction. On the labels present at any fixed grade,
the composite is an injective self-map of a finite set. This upgrades
the first permutation to an equality of supports, including multiplicity.
-/

namespace TDA

noncomputable section

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {𝕜 : Type u} [Field 𝕜]

/-- A nonzero determinant term selects one nonzero entry in every column,
with distinct rows. -/
private theorem perm_of_inverse {A B : Matrix I I 𝕜} (h : A * B = 1) :
    ∃ e : Equiv.Perm I, ∀ i, A (e i) i ≠ 0 := by
  have hd : A.det ≠ 0 := by
    intro hzero
    have hprod := congrArg Matrix.det h
    rw [Matrix.det_mul, hzero, zero_mul, Matrix.det_one] at hprod
    exact zero_ne_one hprod
  rw [Matrix.det_apply'] at hd
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hprod := right_ne_zero_of_mul he
  exact ⟨e, fun i => Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ _)⟩

private theorem covers_zero_mem {U V : Upset} (h : Covers U V 0)
    {p : Plane} (hp : p ∈ U) : p ∈ V := by
  simpa only [shift_zero] using h p hp

/-- A zero-shift isomorphism between finite sums identifies the multisets
of supporting upsets. The permutation is chosen once for all grades. -/
theorem Interleaved.zero_perm {U V : I → Upset} (h : Interleaved 𝕜 U V 0) :
    ∃ e : Equiv.Perm I, ∀ i, U i = V (e i) := by
  obtain ⟨A, B, hab, hba, ha, hb⟩ := h
  obtain ⟨e, he⟩ := perm_of_inverse hab
  obtain ⟨f, hf⟩ := perm_of_inverse hba
  have huv (i : I) {p : Plane} (hp : p ∈ U i) : p ∈ V (e i) :=
    covers_zero_mem (ha i _ (he i)) hp
  have hvu (j : I) {p : Plane} (hp : p ∈ V j) : p ∈ U (f j) :=
    covers_zero_mem (hb j _ (hf j)) hp
  refine ⟨e, fun i => Upset.ext fun p => ⟨huv i, ?_⟩⟩
  intro hp
  let S := {j : I // p ∈ V (e j)}
  let φ : S → S := fun j => ⟨f (e j.val), huv _ (hvu _ j.property)⟩
  have hinj : Function.Injective φ := by
    intro j k hjk
    exact Subtype.ext (e.injective (f.injective (congrArg Subtype.val hjk)))
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨i, hp⟩
  have hji : f (e j.val) = i := congrArg Subtype.val hj
  rw [← hji]
  exact hvu _ j.property

/-- Column i represents the source label i. -/
private def relabel (𝕜 : Type u) [Field 𝕜] (e : Equiv.Perm I) : Matrix I I 𝕜 :=
  Matrix.of fun j i => if j = e i then 1 else 0

private theorem relabel_inverse (e : Equiv.Perm I) :
    relabel 𝕜 e * relabel 𝕜 e.symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, relabel, mul_ite, Matrix.one_apply]

omit [Fintype I] in
private theorem relabel_respects {U V : I → Upset} {t : ℝ} (e : Equiv.Perm I)
    (h : ∀ i, Covers (U i) (V (e i)) t) : Respects U V t (relabel 𝕜 e) := by
  intro i j hij
  by_cases hji : j = e i
  · exact hji.symm ▸ h i
  · exact (hij (if_neg hji)).elim

/-- Any matching yields a pair of mutually inverse permutation matrices. -/
theorem Matched.interleaved {U V : I → Upset} {t : ℝ} (h : Matched U V t)
    (𝕜 : Type u) [Field 𝕜] : Interleaved 𝕜 U V t := by
  obtain ⟨e, he⟩ := h
  refine ⟨relabel 𝕜 e, relabel 𝕜 e.symm, relabel_inverse e, relabel_inverse e.symm,
    relabel_respects e (fun i => (he i).1), relabel_respects e.symm ?_⟩
  intro j
  simpa only [Equiv.apply_symm_apply] using (he (e.symm j)).2

/-- Classification of zero-shift isomorphisms within the finite upset model. -/
theorem interleaved_zero_iff_perm (𝕜 : Type u) [Field 𝕜] (U V : I → Upset) :
    Interleaved 𝕜 U V 0 ↔ ∃ e : Equiv.Perm I, ∀ i, U i = V (e i) := by
  refine ⟨Interleaved.zero_perm, ?_⟩
  rintro ⟨e, he⟩
  apply Matched.interleaved
  refine ⟨e, fun i => ?_⟩
  rw [he i]
  exact ⟨Covers.self _ le_rfl, Covers.self _ le_rfl⟩

/-- Two nonempty upsets meet at a common upper bound. -/
private def meetUpset (U V : Upset) : Upset where
  carrier := U.carrier ∩ V.carrier
  upper := U.upper.inter V.upper
  nonempty := by
    obtain ⟨p, hp⟩ := U.nonempty
    obtain ⟨q, hq⟩ := V.nonempty
    exact ⟨p ⊔ q, U.upper le_sup_left hp, V.upper le_sup_right hq⟩

/-- Existence of a common refinement is equivalent to matching at every
nonnegative scale. Each paired intersection realizes the refinement. -/
theorem common_iff_matched (𝕜 : Type u) [Field 𝕜] (U V : I → Upset)
    {t : ℝ} (ht : 0 ≤ t) : Common 𝕜 U V t ↔ Matched U V t := by
  constructor
  · rintro ⟨Z, W, hz, hw, hiso⟩
    obtain ⟨e, he⟩ := hiso.zero_perm
    refine ⟨e, fun i => ⟨?_, ?_⟩⟩
    · intro p hp
      apply covers_zero_mem (hw (e i)).2
      rw [← he i]
      exact (hz i).1 p hp
    · intro p hp
      apply covers_zero_mem (hz i).2
      rw [he i]
      exact (hw (e i)).1 p hp
  · rintro ⟨e, he⟩
    let Z := fun i => meetUpset (U i) (V (e i))
    refine ⟨Z, fun j => Z (e.symm j), ?_, ?_, ?_⟩
    · intro i
      refine ⟨fun p hp => ⟨Covers.self _ ht p hp, (he i).1 p hp⟩, ?_⟩
      intro p hp
      rw [shift_zero]
      exact hp.1
    · intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      change Refines (Z (e.symm (e i))) (V (e i)) t
      rw [Equiv.symm_apply_apply]
      refine ⟨fun p hp => ⟨(he i).2 p hp, Covers.self _ ht p hp⟩, ?_⟩
      intro p hp
      rw [shift_zero]
      exact hp.2
    · apply (interleaved_zero_iff_perm 𝕜 _ _).2
      exact ⟨e, fun i => by rw [Equiv.symm_apply_apply]⟩

/-- The two infima are taken over equal sets of scales. -/
theorem fR_eq_dB (𝕜 : Type u) [Field 𝕜] (U V : I → Upset) :
    fR 𝕜 U V = dB U V := by
  unfold fR dB distance
  apply congrArg sInf
  ext t
  exact ⟨fun h => ⟨h.1, (common_iff_matched 𝕜 U V h.1).mp h.2⟩,
    fun h => ⟨h.1, (common_iff_matched 𝕜 U V h.1).mpr h.2⟩⟩

end
end TDA
