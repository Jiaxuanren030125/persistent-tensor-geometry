import TDA.Persistence.Indicator
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Erosion subquotients of a planar upset indicator

Bjerkevik, *Stabilizing decomposition of multiparameter persistence modules*,
[Definitions 3.2, 3.8 and Lemma 6.3](https://arxiv.org/pdf/2305.15550).

We place both subfunctors in the same ambient one-dimensional coordinate
space. The structure maps are inclusions, so the subfunctor condition
is precisely monotonicity. We take the actual quotient in each grade.
-/

namespace TDA.Erosion
noncomputable section

universe u

variable (𝕜 : Type u) [Field 𝕜] (U : Upset) {t : ℝ} (ht : 0 ≤ t)

include ht in
/-- Shifting a grade back by a nonnegative scale gives a lower or equal grade. -/
theorem shift_neg_le (p : Plane) : shift p (-t) ≤ p :=
  ⟨add_le_of_nonpos_right (neg_nonpos.mpr ht), add_le_of_nonpos_right (neg_nonpos.mpr ht)⟩

/-- Shifting by `a` and then by `-a` recovers the original grade. -/
theorem shift_cancel (p : Plane) (a : ℝ) : shift (shift p a) (-a) = p := by
  simp [shift]

/-- The image of the incoming structure map, recorded in ambient coordinates. -/
def imageAt (p : Plane) : Submodule 𝕜 (Unit → 𝕜) :=
  (LinearMap.range (fiberMap 𝕜 (indicator U) (shift_neg_le ht p))).map
    (Fiber 𝕜 (indicator U) p).subtype

/-- The kernel of the outgoing structure map in the same coordinates. -/
def kernelAt (p : Plane) : Submodule 𝕜 (Unit → 𝕜) :=
  (LinearMap.ker (fiberMap 𝕜 (indicator U) (le_shift p ht))).map
    (Fiber 𝕜 (indicator U) p).subtype

/-- In ambient coordinates the incoming image is the fiber at the earlier grade. -/
theorem imageAt_eq (p : Plane) :
    imageAt 𝕜 U ht p = Fiber 𝕜 (indicator U) (shift p (-t)) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact z.property
  · intro hx
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

/-- Every outgoing structure map of an upset indicator has trivial kernel. -/
theorem kernelAt_eq (p : Plane) : kernelAt 𝕜 U ht p = ⊥ := by
  apply bot_unique
  rintro _ ⟨x, hx, rfl⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)

/-- The data of M₁ and M₂ in Definition 3.8, before taking the quotient. -/
structure Piece where
  /-- The numerator subspace in the ambient coordinate line at each grade. -/
  upper : Plane → Submodule 𝕜 (Unit → 𝕜)
  /-- The denominator subspace in the same coordinate line at each grade. -/
  lower : Plane → Submodule 𝕜 (Unit → 𝕜)
  /-- The numerator subspaces increase with the grade. -/
  upper_mono : Monotone upper
  /-- The denominator subspaces increase with the grade. -/
  lower_mono : Monotone lower
  /-- Each denominator lies in the corresponding numerator. -/
  nested : ∀ p, lower p ≤ upper p
  /-- Each numerator lies in the corresponding indicator fiber. -/
  inside : ∀ p, upper p ≤ Fiber 𝕜 (indicator U) p
  /-- The numerator contains the image from the grade shifted back by `t`. -/
  contains : ∀ p, imageAt 𝕜 U ht p ≤ upper p
  /-- The map to the grade shifted forward by `t` kills the denominator. -/
  killed : ∀ p, lower p ≤ kernelAt 𝕜 U ht p

/-- The unit vector belongs to the indicator fiber exactly on `U`. -/
theorem section_iff (p : Plane) :
    (fun _ => (1 : 𝕜)) ∈ Fiber 𝕜 (indicator U) p ↔ p ∈ U :=
  ⟨fun h => Classical.byContradiction (fun h' => one_ne_zero (h () h')),
    fun hp _ hn => (hn hp).elim⟩

namespace Piece

variable {𝕜 U ht} (D : Piece 𝕜 U ht)

/-- The quotient's denominator vanishes because the shift is injective. -/
theorem lower_eq_bot (p : Plane) : D.lower p = ⊥ :=
  bot_unique ((D.killed p).trans (kernelAt_eq 𝕜 U ht p).le)

/-- Shifting any grade in `U` forward by `t` puts the unit vector in the numerator. -/
theorem contains_section {p : Plane} (hp : p ∈ U) :
    (fun _ => (1 : 𝕜)) ∈ D.upper (shift p t) := by
  apply D.contains
  rw [imageAt_eq, shift_cancel, section_iff]
  exact hp

/-- The grades at which the numerator contains the unit coordinate vector. -/
def upset : Upset where
  carrier := {p | (fun _ => (1 : 𝕜)) ∈ D.upper p}
  upper := fun _ _ h hx => D.upper_mono h hx
  nonempty := by
    obtain ⟨p, hp⟩ := U.nonempty
    exact ⟨shift p t, D.contains_section hp⟩

/-- The numerator support lies in `U` and contains the forward translate of `U` by `t`. -/
theorem refines : Refines D.upset U t := by
  refine ⟨fun _ hp => D.contains_section hp, ?_⟩
  intro p hp
  rw [shift_zero]
  exact (section_iff 𝕜 U p).mp (D.inside p hp)

/-- A nonzero scalar in a subspace forces the unit to belong to it.
The support determines the entire numerator, including all boundary grades. -/
theorem upper_eq (p : Plane) : D.upper p = Fiber 𝕜 (indicator D.upset) p := by
  ext x
  constructor
  · intro hx i hi
    by_contra hne
    have hv : (x i)⁻¹ • x = fun _ => (1 : 𝕜) := by
      funext j
      exact inv_mul_cancel₀ hne
    exact hi (show (fun _ => (1 : 𝕜)) ∈ D.upper p from
      hv ▸ (D.upper p).smul_mem (x i)⁻¹ hx)
  · intro hx
    by_cases h : p ∈ D.upset
    · have hunit : (fun _ => (1 : 𝕜)) ∈ D.upper p := h
      have hv : x () • (fun _ : Unit => (1 : 𝕜)) = x := by
        funext j
        exact mul_one (x ())
      exact hv ▸ (D.upper p).smul_mem (x ()) hunit
    · have hz : x = 0 := funext fun i => hx i h
      rw [hz]
      exact (D.upper p).zero_mem

/-- Every upset in the stated interval gives a valid numerator and zero denominator. -/
def ofRefines (𝕜 : Type u) [Field 𝕜] (ht : 0 ≤ t) {Z : Upset} (h : Refines Z U t) :
    Piece 𝕜 U ht where
  upper p := Fiber 𝕜 (indicator Z) p
  lower _ := ⊥
  upper_mono := fun _ _ hp => fiber_mono 𝕜 (indicator Z) hp
  lower_mono := monotone_const
  nested _ := bot_le
  inside p := by
    intro x hx i hi
    exact hx i (fun hz => hi (by simpa only [shift_zero] using h.2 p hz))
  contains p := by
    rw [imageAt_eq]
    intro x hx i hi
    apply hx i
    intro hu
    have hz := h.1 (shift p (-t)) hu
    have e : shift (shift p (-t)) t = p := by simpa only [neg_neg] using shift_cancel p (-t)
    rw [e] at hz
    exact hi hz
  killed _ := bot_le

/-- The numerator constructed from a refinement has exactly the prescribed support. -/
@[simp] theorem upset_ofRefines (𝕜 : Type u) [Field 𝕜] (ht : 0 ≤ t)
    {Z : Upset} (h : Refines Z U t) : (ofRefines 𝕜 ht h).upset = Z :=
  Upset.ext fun p => section_iff 𝕜 Z p

/-- The lower subspace viewed as a subspace of the numerator. -/
def denominator (p : Plane) : Submodule 𝕜 (D.upper p) :=
  (D.lower p).comap (D.upper p).subtype

/-- The denominator is zero as a subspace of the numerator. -/
theorem denominator_eq_bot (p : Plane) : D.denominator p = ⊥ := by
  apply bot_unique
  intro x hx
  change x.val ∈ D.lower p at hx
  rw [D.lower_eq_bot] at hx
  exact Subtype.ext hx

/-- The literal subquotient in one grade. -/
abbrev space (p : Plane) := (D.upper p) ⧸ (D.denominator p)

/-- The structure map induced on numerator modulo denominator. -/
def map {p q : Plane} (h : p ≤ q) : D.space p →ₗ[𝕜] D.space q :=
  (D.denominator p).mapQ (D.denominator q) (Submodule.inclusion (D.upper_mono h))
    (fun _ hx => D.lower_mono h hx)

/-- The induced map from a quotient fiber to itself is the identity. -/
theorem map_id (p : Plane) : D.map (le_refl p) = LinearMap.id :=
  LinearMap.ext fun x => Submodule.Quotient.induction_on _ x (fun _ => rfl)

/-- The induced quotient maps compose along chains of grades. -/
theorem map_comp {p q r : Plane} (h : p ≤ q) (k : q ≤ r) :
    (D.map k).comp (D.map h) = D.map (h.trans k) :=
  LinearMap.ext fun x => Submodule.Quotient.induction_on _ x (fun _ => rfl)

/-- The canonical linear equivalence at each grade of the subquotient. -/
def equiv (p : Plane) : D.space p ≃ₗ[𝕜] Fiber 𝕜 (indicator D.upset) p :=
  ((D.denominator p).quotEquivOfEqBot (D.denominator_eq_bot p)).trans
    (LinearEquiv.ofEq _ _ (D.upper_eq p))

/-- The fiber equivalences commute with the quotient and indicator structure maps. -/
theorem equiv_natural {p q : Plane} (h : p ≤ q) (x : D.space p) :
    D.equiv q (D.map h x) = fiberMap 𝕜 (indicator D.upset) h (D.equiv p x) :=
  Submodule.Quotient.induction_on _ x (fun _ => rfl)

end Piece
end
end TDA.Erosion
