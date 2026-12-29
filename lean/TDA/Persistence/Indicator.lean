import TDA.Persistence.ModulesBasic

/-!
# Nonempty upset indicators and their matches

Each one-summand indicator has a unit section on its support. Comparing
sections at a common upper bound gives scalar rigidity. The proofs use
grade-wise maps and naturality, including interleavings with zero.
-/

namespace TDA
noncomputable section
universe u

variable (𝕜 : Type u) [Field 𝕜]

/-- A singleton family represents exactly one copy of an upset indicator. -/
abbrev indicator (U : Upset) : Unit → Upset := fun _ => U

/-- The empty direct sum models the zero module. -/
abbrev emptyFamily : Empty → Upset := fun i => nomatch i

/-- The vector with value one in the indicator fiber at a grade of its support. -/
def unitSection {U : Upset} {p : Plane} (hp : p ∈ U) : Fiber 𝕜 (indicator U) p :=
  ⟨fun _ => 1, fun _ h => (h hp).elim⟩

/-- The precise dimensions on and off the support. -/
theorem indicator_finrank (U : Upset) (p : Plane) [Decidable (p ∈ U)] :
    Module.finrank 𝕜 (Fiber 𝕜 (indicator U) p) = if p ∈ U then 1 else 0 := by
  by_cases hp : p ∈ U
  · have h : Fiber 𝕜 (indicator U) p = ⊤ :=
      top_unique (fun _ _ _ h => (h hp).elim)
    rw [if_pos hp, h, finrank_top, Module.finrank_pi, Fintype.card_unit]
  · have h : Fiber 𝕜 (indicator U) p = ⊥ := by
      apply bot_unique
      intro x hx
      change x = 0
      exact funext fun i => hx i hp
    rw [if_neg hp, h, finrank_bot]

/-- Every fiber of an upset indicator has dimension at most one. -/
theorem indicator_finrank_le (U : Upset) (p : Plane) :
    Module.finrank 𝕜 (Fiber 𝕜 (indicator U) p) ≤ 1 := by
  simpa only [Fintype.card_unit] using fiber_finrank_le 𝕜 (indicator U) p

/-- A nonempty upset indicator attains fiber dimension one. -/
theorem indicator_finrank_one (U : Upset) :
    ∃ p, Module.finrank 𝕜 (Fiber 𝕜 (indicator U) p) = 1 := by
  classical
  obtain ⟨p, hp⟩ := U.nonempty
  exact ⟨p, (indicator_finrank 𝕜 U p).trans (if_pos hp)⟩

/-- Any morphism of shifted indicators is scalar multiplication where defined.
The scalar is forced to vanish when the shifted inclusion fails. -/
theorem indicator_scalar {U V : Upset} {t : ℝ}
    (f : Natural 𝕜 (indicator U) (indicator V) t) :
    ∃ a : 𝕜, (∀ p x, (f.app p x).val = a • x.val) ∧ (a ≠ 0 → Covers U V t) := by
  obtain ⟨p, hp⟩ := U.nonempty
  let x := unitSection 𝕜 (U := U) (p := p) hp
  let a := (f.app p x).val ()
  have heq : ∀ q y, (f.app q y).val = a • y.val := by
    intro q y
    have h₁ : p ≤ p ⊔ q := le_sup_left
    have h₂ : q ≤ p ⊔ q := le_sup_right
    have he : fiberMap 𝕜 (indicator U) h₂ y =
        y.val () • fiberMap 𝕜 (indicator U) h₁ x := by
      apply Subtype.ext
      funext i
      change y.val i = y.val () * 1
      rw [mul_one]
    rw [← f.comm h₂ y, he, map_smul, Submodule.coe_smul_of_tower, f.comm h₁ x]
    funext i
    exact mul_comm _ _
  refine ⟨a, heq, ?_⟩
  intro ha q hq
  by_contra hn
  let y := unitSection 𝕜 (U := U) (p := q) hq
  have bad := (f.app q y).property () hn
  rw [heq] at bad
  exact ha ((mul_one a).symm.trans bad)

/-- A single scalar, uniquely determined on the source support, represents the morphism. -/
theorem indicator_scalar_unique {U V : Upset} {t : ℝ}
    (f : Natural 𝕜 (indicator U) (indicator V) t) :
    ∃! a : 𝕜, ∀ p x, (f.app p x).val = a • x.val := by
  obtain ⟨a, ha, _⟩ := indicator_scalar 𝕜 f
  refine ⟨a, ha, ?_⟩
  intro b hb
  obtain ⟨p, hp⟩ := U.nonempty
  let x := unitSection 𝕜 (U := U) (p := p) hp
  have he : b * 1 = a * 1 := congrFun ((hb p x).symm.trans (ha p x)) ()
  simpa only [mul_one] using he

/-- If the shifted source is not contained in the target, every component vanishes. -/
theorem indicator_zero_of_not_covers {U V : Upset} {t : ℝ}
    (f : Natural 𝕜 (indicator U) (indicator V) t) (h : ¬ Covers U V t) :
    ∀ p x, (f.app p x).val = 0 := by
  obtain ⟨a, ha, hc⟩ := indicator_scalar 𝕜 f
  have hz : a = 0 := Classical.byContradiction fun hn => h (hc hn)
  intro p x
  rw [ha, hz, zero_smul]

/-- A nonzero module with no projection except zero and identity.
Equalities compare ambient vectors after the zero shift. -/
def Indecomposable {I : Type} (U : I → Upset) : Prop :=
  (∃ p, ∃ x : Fiber 𝕜 U p, x.val ≠ 0) ∧
    ∀ f : Natural 𝕜 U U 0,
      (∀ p x, (f.app (shift p 0) (f.app p x)).val = (f.app p x).val) →
      (∀ p x, (f.app p x).val = 0) ∨ (∀ p x, (f.app p x).val = x.val)

/-- A nonempty upset indicator is indecomposable over any field. -/
theorem indicator_indecomposable (U : Upset) : Indecomposable 𝕜 (indicator U) := by
  obtain ⟨p, hp⟩ := U.nonempty
  let x := unitSection 𝕜 (U := U) (p := p) hp
  refine ⟨⟨p, x, fun h => one_ne_zero (congrFun h ())⟩, ?_⟩
  intro f hf
  obtain ⟨a, ha, _⟩ := indicator_scalar 𝕜 f
  have h := hf p x
  rw [ha, ha] at h
  have hid : a * (a * 1) = a * 1 := congrFun h ()
  rw [mul_one] at hid
  by_cases hz : a = 0
  · left
    intro q y
    rw [ha, hz, zero_smul]
  · right
    have ho : a = 1 := mul_left_cancel₀ hz (hid.trans (mul_one a).symm)
    intro q y
    rw [ha, ho, one_smul]

/-- Canonical inclusion into a shifted indicator, with the scalar one. -/
def indicatorInclusion {U V : Upset} {t : ℝ} (h : Covers U V t) :
    Natural 𝕜 (indicator U) (indicator V) t where
  app p := Submodule.inclusion (fun _ hx i hi => hx i (fun hp => hi (h p hp)))
  comm _ _ := rfl

private theorem indicator_covers {U V : Upset} {t : ℝ}
    (f : Natural 𝕜 (indicator U) (indicator V) t)
    (g : Natural 𝕜 (indicator V) (indicator U) t)
    (h : ∀ p x, (g.app (shift p t) (f.app p x)).val = x.val) :
    Covers U V t := by
  intro p hp
  by_contra hn
  let x := unitSection 𝕜 hp
  have hz : f.app p x = 0 := Subtype.ext (funext fun i => (f.app p x).property i hn)
  have he := h p x
  rw [hz, map_zero] at he
  exact one_ne_zero (congrFun he.symm ())

/-- Two indicators are interleaved at a nonnegative scale exactly when each support
translates into the other at that scale. -/
theorem indicator_iff (U V : Upset) {t : ℝ} (_ht : 0 ≤ t) :
    GradeInterleaved 𝕜 (indicator U) (indicator V) t ↔ Covers U V t ∧ Covers V U t := by
  constructor
  · rintro ⟨f, g, h, k⟩
    exact ⟨indicator_covers 𝕜 f g h, indicator_covers 𝕜 g f k⟩
  · rintro ⟨h, k⟩
    exact ⟨indicatorInclusion 𝕜 h, indicatorInclusion 𝕜 k, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A nonempty upset indicator cannot be interleaved with zero at any finite scale. -/
theorem indicator_not_zero (U : Upset) (t : ℝ) :
    ¬ GradeInterleaved 𝕜 (indicator U) emptyFamily t := by
  rintro ⟨f, g, h, _⟩
  obtain ⟨p, hp⟩ := U.nonempty
  let x := unitSection 𝕜 (U := U) (p := p) hp
  have hz : f.app p x = 0 := Subtype.ext (funext fun i => nomatch i)
  have he := h p x
  rw [hz, map_zero] at he
  exact one_ne_zero (congrFun he.symm ())

/-- Matching on summand labels, allowing a genuinely partial bijection.
Omitted summands must be interleaved with zero. -/
def GradeMatched {I J : Type} (U : I → Upset) (V : J → Upset) (t : ℝ) : Prop :=
  ∃ R : I → J → Prop,
    (∀ i j k, R i j → R i k → j = k) ∧
    (∀ i k j, R i j → R k j → i = k) ∧
    (∀ i j, R i j → GradeInterleaved 𝕜 (indicator (U i)) (indicator (V j)) t) ∧
    (∀ i, (¬ ∃ j, R i j) → GradeInterleaved 𝕜 (indicator (U i)) emptyFamily t) ∧
    (∀ j, (¬ ∃ i, R i j) → GradeInterleaved 𝕜 (indicator (V j)) emptyFamily t)

/-- Every admissible partial matching of nonempty upset indicators is total.
Repeated equal upsets still count as distinct labels. -/
theorem gradeMatched_iff {I : Type} (U V : I → Upset) {t : ℝ} (ht : 0 ≤ t) :
    GradeMatched 𝕜 U V t ↔ Matched U V t := by
  constructor
  · rintro ⟨R, hL, hR, hp, hl, hr⟩
    have total : ∀ i, ∃ j, R i j := fun i =>
      Classical.byContradiction (fun h => indicator_not_zero 𝕜 (U i) t (hl i h))
    have onto : ∀ j, ∃ i, R i j := fun j =>
      Classical.byContradiction (fun h => indicator_not_zero 𝕜 (V j) t (hr j h))
    choose f hf using total
    have inj : Function.Injective f := by
      intro i k he
      exact hR i k (f k) (he ▸ hf i) (hf k)
    have surj : Function.Surjective f := by
      intro j
      obtain ⟨i, hij⟩ := onto j
      exact ⟨i, hL i _ _ (hf i) hij⟩
    exact ⟨Equiv.ofBijective f ⟨inj, surj⟩,
      fun i => (indicator_iff 𝕜 (U i) (V (f i)) ht).mp (hp i _ (hf i))⟩
  · rintro ⟨e, h⟩
    refine ⟨fun i j => e i = j, fun _ _ _ h₁ h₂ => h₁.symm.trans h₂,
      fun _ _ _ h₁ h₂ => e.injective (h₁.trans h₂.symm), ?_, ?_, ?_⟩
    · rintro i _ rfl
      exact (indicator_iff 𝕜 _ _ ht).mpr (h i)
    · exact fun i hi => (hi ⟨e i, rfl⟩).elim
    · exact fun j hj => (hj (e.surjective j)).elim

/-- Taking infima preserves the exact partial-matching criterion at
nonnegative scales. -/
theorem gradeMatched_distance {I : Type} (U V : I → Upset) :
    distance (GradeMatched 𝕜 U V) = dB U V := by
  unfold dB distance
  apply congrArg sInf
  ext t
  exact and_congr_right (fun ht => gradeMatched_iff 𝕜 U V ht)

end
end TDA
