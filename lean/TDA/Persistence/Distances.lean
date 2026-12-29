import TDA.Persistence.IndicatorSummands
import TDA.CI.Main
import TDA.Persistence.Geometry
import TDA.Persistence.Refinement

/-!
# Turning a strict Hall deficit into a gap in persistence distances

The upper witness at Δ and the lower bound at c are separate. In particular,
absence of a match at c is used only to conclude that the infimum is at least c.
-/
namespace TDA
noncomputable section
universe u

/-- An admissible nonnegative scale bounds the infimum from above. -/
theorem distance_le {P : ℝ → Prop} {t : ℝ} (ht : 0 ≤ t) (hp : P t) :
    distance P ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, hp⟩

/-- A lower bound on all admissible scales bounds their infimum when one such scale exists. -/
theorem le_distance {P : ℝ → Prop} {a t : ℝ} (ht : 0 ≤ t) (hp : P t)
    (h : ∀ r, 0 ≤ r → P r → a ≤ r) : a ≤ distance P :=
  le_csInf ⟨t, ht, hp⟩ fun r hr => h r hr.1 hr.2

variable {𝕜 : Type u} [Field 𝕜] {I : Type} [Fintype I] [DecidableEq I]

/-- Admissible scales and their obstructions, before taking infima. -/
structure Gap (𝕜 : Type u) [Field 𝕜] (c : ℕ) (U V : I → Upset) : Prop where
  /-- The two families have a unit interleaving. -/
  unit : Interleaved 𝕜 U V 1
  /-- Every interleaving has scale at least one. -/
  floor : ∀ t : ℝ, Interleaved 𝕜 U V t → 1 ≤ t
  /-- No matching exists at any scale up to and including the cutoff `c`. -/
  obstruction : ∀ t : ℝ, t ≤ (c : ℝ) → ¬ Matched U V t
  /-- A matching exists at the explicit finite scale `Δ = c + |I ⊕ I|`. -/
  finite : Matched U V ((c + Fintype.card (I ⊕ I) : ℕ) : ℝ)
  /-- In the first family, inclusion of supports forces the two indices to coincide. -/
  sepU : Summand.Separated U
  /-- In the second family, inclusion of supports forces the two indices to coincide. -/
  sepV : Summand.Separated V
  /-- Each support in the first family has generators indexed by the vertices on both sides. -/
  generatedU : ∀ i, ∃ g : I ⊕ I → Plane, GeneratedBy (U i) g
  /-- Each support in the second family has generators indexed by the vertices on both sides. -/
  generatedV : ∀ i, ∃ g : I ⊕ I → Plane, GeneratedBy (V i) g

namespace Gap

variable {c : ℕ} {U V : I → Upset} (h : Gap 𝕜 c U V)

include h

/-- The interleaving distance is exactly one. -/
theorem interleaving : dI 𝕜 U V = 1 :=
  le_antisymm (distance_le zero_le_one h.unit)
    (le_distance zero_le_one h.unit fun r _ => h.floor r)

/-- The bottleneck distance lies between the cutoff `c` and the finite scale `Δ`, inclusively. -/
theorem bottleneck : (c : ℝ) ≤ dB U V ∧
    dB U V ≤ ((c + Fintype.card (I ⊕ I) : ℕ) : ℝ) :=
  ⟨le_distance (Nat.cast_nonneg _) h.finite
    (fun t _ ht => le_of_not_gt fun htc => h.obstruction t htc.le ht),
    distance_le (Nat.cast_nonneg _) h.finite⟩

/-- A common refinement cannot exist at any nonnegative scale through the cutoff. -/
theorem no_common {t : ℝ} (ht : 0 ≤ t) (htc : t ≤ (c : ℝ)) : ¬ Common 𝕜 U V t :=
  fun ha => h.obstruction t htc ((common_iff_matched 𝕜 U V ht).mp ha)

/-- The matching at `Δ` yields a common refinement at that same scale. -/
theorem finite_common : Common 𝕜 U V ((c + Fintype.card (I ⊕ I) : ℕ) : ℝ) :=
  (common_iff_matched 𝕜 U V (Nat.cast_nonneg _)).mpr h.finite

end Gap

namespace Planar

variable (A B : Matrix I I 𝕜) (c : ℕ)
/-- Upsets assigned to the left vertices of the directed support graph. -/
abbrev leftFamily (i : I) := upset (support A B) c (.inl i)
/-- Upsets assigned to the right vertices of the directed support graph. -/
abbrev rightFamily (j : I) := upset (support A B) c (.inr j)

/-- The two inverse matrices give a unit interleaving via the directed support edges. -/
theorem unit_interleaving (hab : A * B = 1) (hba : B * A = 1) :
    Interleaved 𝕜 (leftFamily A B c) (rightFamily A B c) 1 := by
  refine ⟨A, B, hab, hba, ?_, ?_⟩
  · intro i j h
    exact covers_of_steps _ _ (n := 1) (by simp) (.single h)
  · intro j i h
    exact covers_of_steps _ _ (n := 1) (by simp) (.single h)

/-- A positive dimension somewhere rules out the zero interleaving maps.
Equivalently, a matrix inverse must have a nonzero coefficient. -/
theorem interleaving_floor [Nonempty I] (hc : 0 < c) (t : ℝ)
    (h : Interleaved 𝕜 (leftFamily A B c) (rightFamily A B c) t) : 1 ≤ t := by
  by_contra! ht
  obtain ⟨F, G, _, hgf, hf, _⟩ := h
  obtain ⟨i⟩ := ‹Nonempty I›
  have hnz : (∑ j, G i j * F j i) ≠ 0 := by
    rw [← Matrix.mul_apply, hgf, Matrix.one_apply_eq]
    exact one_ne_zero
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have htc : t ≤ (c : ℝ) := ht.le.trans (by exact_mod_cast (show 1 ≤ c from hc))
  obtain ⟨d, hd, p⟩ :=
    (covers_iff_steps (support A B) c (.inl i) (.inr j) t htc).mp
      (hf i j (right_ne_zero_of_mul hj))
  have hlt : d < 1 := by exact_mod_cast hd.trans_lt ht
  have hz : d = 0 := by omega
  subst d
  cases p

omit [DecidableEq I] in
/-- A matching through the cutoff pairs vertices reachable in both directions within `c` steps. -/
theorem matching_to_mutual {t : ℝ} (ht : t ≤ (c : ℝ))
    (h : Matched (leftFamily A B c) (rightFamily A B c) t) :
    ∃ e : Equiv.Perm I, ∀ i, Mutual (support A B) c i (e i) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun i => ?_⟩
  have go {v w : I ⊕ I} (p : Covers (upset (support A B) c v) (upset (support A B) c w) t) :
      Reach (support A B) c v w := by
    obtain ⟨d, hd, q⟩ := (covers_iff_steps _ _ _ _ _ ht).mp p
    exact ⟨d, by exact_mod_cast hd.trans ht, q⟩
  exact ⟨go (he i).1, go (he i).2⟩

/-- A strict Hall deficit for the support of inverse matrices gives a gap in the planar
realization. -/
theorem gap_of_defect [Nonempty I] (hc : 0 < c) (hab : A * B = 1) (hba : B * A = 1)
    (S : Set I) (hS : (neighbors (support A B) c S).ncard < S.ncard) :
    Gap 𝕜 c (leftFamily A B c) (rightFamily A B c) where
  unit := unit_interleaving A B c hab hba
  floor := interleaving_floor A B c hc
  obstruction := by
    intro t htc hM
    obtain ⟨e, he⟩ := matching_to_mutual A B c htc hM
    exact hS.not_ge (hall_necessary S e he)
  finite := ⟨Equiv.refl I, fun i => ⟨covers_bound _ _ _ _, covers_bound _ _ _ _⟩⟩
  sepU := fun i j h => Sum.inl.inj ((covers_zero_iff _ _ _ _).mp h)
  sepV := fun i j h => Sum.inr.inj ((covers_zero_iff _ _ _ _).mp h)
  generatedU := fun _ => ⟨_, generated _ _ _⟩
  generatedV := fun _ => ⟨_, generated _ _ _⟩

end Planar

/-- The distance obstruction is attained by finite planar families, at each odd cutoff. -/
theorem gap_at_cutoff (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ n : ℕ, 0 < n ∧ ∃ U V : Fin n → Upset, Gap 𝕜 c U V := by
  obtain ⟨n, hn, A, B, S, hab, hba, hS⟩ := inverse_counterexample 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc' : 0 < c := by obtain ⟨l, rfl⟩ := hc; omega
  exact ⟨n, hn, _, _, Planar.gap_of_defect A B c hc' hab hba S hS⟩

end
end TDA
