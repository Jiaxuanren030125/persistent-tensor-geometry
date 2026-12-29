import TDA.General.Main
import ConvexEmbedding

/-!
# Interval decompositions and the planar Botnan–Lesnick statement

An interval is order-convex and connected by chains of comparable points.
Geometric convexity is imposed separately. A choice of linear coordinates
identifies an interval module on the support with the constant field and
identifies each exterior fiber with zero. These data imply indecomposability.
-/
namespace TDA.ConvexPlanar
noncomputable section
open Erosion Erosion.Diagram General
open scoped ENNReal
universe u

/-- A nonempty order-convex subset connected in the comparability graph. -/
structure IsInterval (s : Set Plane) : Prop where
  nonempty : s.Nonempty
  between : s.OrdConnected
  linked : ∀ p q : s, Relation.ReflTransGen (fun a b : s => a.val ≤ b.val ∨ b.val ≤ a.val) p q

/-- Any nonempty upset is an interval. The join gives a chain of length two. -/
theorem upset_interval (U : Upset) : IsInterval U.carrier where
  nonempty := U.nonempty
  between := ⟨fun _ hp _ _ _ h => U.upper h.1 hp⟩
  linked p q := by
    let r : U.carrier := ⟨p.val ⊔ q.val, U.upper le_sup_left p.property⟩
    have h : Relation.ReflTransGen
        (fun a b : U.carrier => a.val ≤ b.val ∨ b.val ≤ a.val) p r :=
      .single (.inl le_sup_left)
    exact h.tail (.inr le_sup_right)

variable {𝕜 : Type u} [Field 𝕜] {M N : Diagram.{u,u} 𝕜} {s : Set Plane}

/-- A faithful scalar coordinate on every fiber. The image is the field
on the support and zero elsewhere. The maps within the support are identities. -/
structure IntervalCoordinates (M : Diagram.{u,u} 𝕜) (s : Set Plane) where
  eval : ∀ p, M.obj p →ₗ[𝕜] 𝕜
  injective : ∀ p, Function.Injective (eval p)
  onto : ∀ p ∈ s, Function.Surjective (eval p)
  outside : ∀ p ∉ s, ∀ x, eval p x = 0
  natural : ∀ {p q} (h : p ≤ q), q ∈ s → ∀ x, eval q (M.map h x) = eval p x

namespace IntervalCoordinates
variable (E : IntervalCoordinates M s)

/-- A coordinate system pulls back along a natural isomorphism. -/
theorem of_iso (h : Iso N M) (E : IntervalCoordinates M s) :
    Nonempty (IntervalCoordinates N s) := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨fun p => (E.eval p).comp (e p).toLinearMap,
    fun p => (E.injective p).comp (e p).injective,
    fun p hp => (E.onto p hp).comp (e p).surjective,
    fun p hp x => E.outside p hp (e p x), ?_⟩⟩
  intro p q h hp x
  change E.eval q (e q (N.map h x)) = E.eval p (e p x)
  rw [he, E.natural h hp]

/-- The support is intrinsic to the diagram. -/
theorem support_iff (E : IntervalCoordinates M s) (p : Plane) :
    p ∈ s ↔ ∃ x : M.obj p, x ≠ 0 := by
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := E.onto p hp 1
    refine ⟨x, fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) ?_⟩
    rw [← hx, h, map_zero]
  · rintro ⟨x, hx⟩
    by_contra hp
    exact hx (E.injective p ((E.outside p hp x).trans (map_zero _).symm))

/-- Every endomorphism of an interval module has a single scalar on its support. -/
theorem scalar (E : IntervalCoordinates M s) (hs : IsInterval s) (f : General.Map M M) :
    ∃ a : 𝕜, ∀ p x, E.eval p (f.app p x) = E.eval p x * a := by
  choose v hv using fun p : s => E.onto p.val p.property 1
  let r (p : s) := E.eval p.val (f.app p.val (v p))
  have local_eq (p : s) (x : M.obj p.val) :
      E.eval p.val (f.app p.val x) = E.eval p.val x * r p := by
    have hx : E.eval p.val x • v p = x := by
      apply E.injective
      rw [map_smul, hv, smul_eq_mul, mul_one]
    calc
      _ = E.eval p.val (f.app p.val (E.eval p.val x • v p)) := by rw [hx]
      _ = _ := by rw [map_smul, map_smul, smul_eq_mul]
  have comparable (p q : s) (h : p.val ≤ q.val) : r p = r q := by
    have h' := local_eq q (M.map h (v p))
    rw [f.comm, E.natural h q.property, E.natural h q.property, hv, one_mul] at h'
    exact h'
  have same (p q : s) : r p = r q := by
    have h := hs.linked p q
    induction h with
    | refl => rfl
    | tail _ h ih =>
      exact ih.trans (h.elim (comparable _ _) (fun k => (comparable _ _ k).symm))
  obtain ⟨p, hp⟩ := hs.nonempty
  refine ⟨r ⟨p, hp⟩, fun q x => ?_⟩
  by_cases hq : q ∈ s
  · rw [← same ⟨q, hq⟩ ⟨p, hp⟩]
    exact local_eq ⟨q, hq⟩ x
  · rw [E.outside q hq, E.outside q hq, zero_mul]

/-- Every interval represented by these coordinates is a nonzero indecomposable diagram. -/
theorem indecomp (E : IntervalCoordinates M s) (hs : IsInterval s) : Indecomp M := by
  obtain ⟨p, hp⟩ := hs.nonempty
  refine ⟨⟨p, (E.support_iff p).mp hp⟩, ?_⟩
  intro f hf
  obtain ⟨a, ha⟩ := E.scalar hs f
  obtain ⟨v, hv⟩ := E.onto p hp 1
  have he := congrArg (E.eval p) (hf p v)
  rw [ha, ha, hv, one_mul] at he
  have hz : a * (a - 1) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · left
    intro q x
    exact E.injective q (by rw [ha, h, mul_zero, map_zero])
  · right
    intro q x
    exact E.injective q (by rw [ha, sub_eq_zero.mp h, mul_one])

/-- The scalar coordinate of the public indicator model is evaluation at its sole label. -/
def indicatorCoord (𝕜 : Type u) [Field 𝕜] (U : Upset) :
    IntervalCoordinates (family 𝕜 (indicator U)) U.carrier where
  eval p := {
    toFun := fun x => x.val ()
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  injective _ := by
    intro x y h
    exact Subtype.ext (funext fun _ => h)
  onto p hp a := ⟨⟨fun _ => a, fun _ h => (h hp).elim⟩, rfl⟩
  outside _ hp x := x.property () hp
  natural _ _ _ := rfl

end IntervalCoordinates

/-- A bar whose support meets an additional geometric condition P. -/
def Bar (P : Set Plane → Prop) (M : Diagram.{u,u} 𝕜) : Prop :=
  ∃ s : Set Plane, IsInterval s ∧ P s ∧ Nonempty (IntervalCoordinates M s)

/-- Decomposition indexed by arbitrary labels. No finiteness or
indecomposability assumption is imposed on a presentation. -/
def Presentation (P : Set Plane → Prop) {J : Type} (M : Diagram.{u,u} 𝕜)
    (X : J → Diagram.{u,u} 𝕜) : Prop :=
  Iso M (sum X) ∧ ∀ j, Bar P (X j)

variable {P Q : Set Plane → Prop} {J K : Type} {X : J → Diagram.{u,u} 𝕜}
  {Y : K → Diagram.{u,u} 𝕜}

theorem Bar.of_iso (h : Bar P M) (e : Iso N M) : Bar P N := by
  obtain ⟨s, hs, hp, ⟨E⟩⟩ := h
  exact ⟨s, hs, hp, E.of_iso e⟩

theorem Presentation.mono (h : Presentation P M X) (hq : ∀ s, P s → Q s) :
    Presentation Q M X := by
  refine ⟨h.1, fun j => ?_⟩
  obtain ⟨s, hs, hp, he⟩ := h.2 j
  exact ⟨s, hs, hq s hp, he⟩

theorem Presentation.barcode (h : Presentation P M X) : Barcode M X := by
  refine ⟨fun j => ?_, h.1⟩
  obtain ⟨s, hs, _, ⟨E⟩⟩ := h.2 j
  exact E.indecomp hs

/-- Bottleneck distance of two specified, labelled barcodes. The underlying
pairing is partial and tests all unmatched labels against the zero module. -/
def barcodeDist (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜) : ℝ≥0∞ :=
  infScale fun t => ∃ ht : 0 ≤ t, Pairing X Y ht

/-- Generalized algebraic stability, planar instance of Botnan–Lesnick, Conjecture 9.2.
The field is fixed before choosing the constant. -/
def Conjecture92Plane (𝕜 : Type u) [Field 𝕜] : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ (M N : Diagram.{u,u} 𝕜) (J K : Type)
    (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜),
    Presentation (Convex ℝ) M X → Presentation (Convex ℝ) N Y →
      barcodeDist X Y ≤ ENNReal.ofReal a * interleavingDist M N

#print axioms IntervalCoordinates.scalar
#print axioms Presentation.barcode
#print axioms IntervalCoordinates.indicatorCoord

end
end TDA.ConvexPlanar
