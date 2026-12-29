import ConvexExtension
import Mathlib.Topology.Order.Compact

/-!
# Compact interval sums and recovery of their arbitrary barcodes

Truncation at b has a common top grade. Pulling it back along the meet
retraction gives a new family of upper sets. Separation for that family
is the only extra hypothesis needed for arbitrary barcode recovery.
-/
namespace TDA.ConvexPlanar
noncomputable section
open Erosion Erosion.Diagram General
universe u

/-- Compactness in the ordinary real topology and convexity over the reals. -/
def CompactConvex (s : Set Plane) : Prop := IsCompact s ∧ Convex ℝ s

namespace Corner
variable {𝕜 : Type u} [Field 𝕜] (b : Plane) {I J : Type}

/-- Upward extension of an upset restricted below b. -/
def pulled (U : Upset) (hb : b ∈ U) : Upset where
  carrier := {p | p ⊓ b ∈ U}
  upper := fun _ _ h hp => U.upper (inf_le_inf h le_rfl) hp
  nonempty := ⟨b, by simpa using hb⟩

/-- The truncated interval stays an interval whenever b belongs to the original upset. -/
theorem interval (U : Upset) (hb : b ∈ U) : IsInterval (U.carrier ∩ Set.Iic b) where
  nonempty := ⟨b, hb, Set.mem_Iic.mpr le_rfl⟩
  between := ⟨fun _ hp _ hq _ h => ⟨U.upper h.1 hp.1, h.2.trans hq.2⟩⟩
  linked p q := by
    let r : ↥(U.carrier ∩ Set.Iic b) := ⟨b, hb, Set.mem_Iic.mpr le_rfl⟩
    have h : Relation.ReflTransGen
        (fun a c : ↥(U.carrier ∩ Set.Iic b) => a.val ≤ c.val ∨ c.val ≤ a.val) p r :=
      .single (.inl p.property.2)
    exact h.tail (.inr q.property.2)

/-- Coordinates for the surviving part of a bar. -/
def coords {M : Diagram.{u,u} 𝕜} {s : Set Plane} (E : IntervalCoordinates M s) :
    IntervalCoordinates (cut b M) (s ∩ Set.Iic b) where
  eval p := (E.eval p).comp (part b M p).subtype
  injective p := (E.injective p).comp Subtype.val_injective
  onto p hp a := by
    obtain ⟨x, hx⟩ := E.onto p hp.1 a
    exact ⟨⟨x, .inl hp.2⟩, hx⟩
  outside p hp x := by
    by_cases h : p ≤ b
    · exact E.outside p (fun hs => hp ⟨hs, h⟩) x.val
    · rw [cut_supported b M p h x, map_zero]
  natural := by
    intro p q h hq x
    change E.eval q (((cut b M).map h x).val) = E.eval p x.val
    rw [cut_map b h hq.2, E.natural h hq.1]

variable (𝕜 : Type u) [Field 𝕜]

/-- A single truncated indicator, with arbitrary lower boundary. -/
abbrev single (U : Upset) := cut b (family 𝕜 (indicator U))

theorem single_indec (U : Upset) (hb : b ∈ U) : Indecomp (single b 𝕜 U) :=
  (coords b (IntervalCoordinates.indicatorCoord 𝕜 U)).indecomp (interval b U hb)

/-- On the extension, forgetting the outer subtype is an isomorphism to the
coordinate model of the pulled upper sets. -/
theorem extend_family_iso (U : I → Upset) (hU : ∀ i, b ∈ U i) :
    Iso (extend b (cut b (family 𝕜 U))) (family 𝕜 fun i => pulled b (U i) (hU i)) := by
  let e (p : Plane) : (extend b (cut b (family 𝕜 U))).obj p ≃ₗ[𝕜]
      (family 𝕜 fun i => pulled b (U i) (hU i)).obj p := {
    toFun := fun x => x.val
    invFun := fun x => ⟨x, .inl inf_le_right⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨e, ?_⟩
  intro p q h x
  exact cut_map b (M := family 𝕜 U) (inf_le_inf h le_rfl) inf_le_right x

theorem extend_single_iso (U : Upset) (hb : b ∈ U) :
    Iso (extend b (single b 𝕜 U)) (family 𝕜 (indicator (pulled b U hb))) :=
  extend_family_iso b 𝕜 (indicator U) (fun _ => hb)

/-- The displayed indicators really form a direct sum decomposition. -/
theorem cut_barcode [Fintype I] (U : I → Upset) (hU : ∀ i, b ∈ U i) :
    Barcode (cut b (family 𝕜 U)) (fun i => single b 𝕜 (U i)) := by
  refine ⟨fun i => single_indec b 𝕜 (U i) (hU i), ?_⟩
  apply reflect_iso b (cut_supported b _) (sum_supported b (fun _ => cut_supported b _))
  let W := fun i => pulled b (U i) (hU i)
  exact (extend_family_iso b 𝕜 U hU).trans ((sum_family_iso 𝕜 W).symm.trans
    (sum_iso (fun i => extend_single_iso b 𝕜 (U i) (hU i))).symm)

/-- The arbitrary labels are recovered by a bijection, without assuming them finite. -/
theorem cut_recovery [Fintype I] (U : I → Upset) (hU : ∀ i, b ∈ U i)
    (hs : Summand.Separated fun i => pulled b (U i) (hU i))
    (X : J → Diagram.{u,u} 𝕜) (hx : Barcode (cut b (family 𝕜 U)) X) :
    ∃ e : J ≃ I, ∀ j, Iso (X j) (single b 𝕜 (U (e j))) := by
  have he := extend_barcode b (cut_supported b _) hx
  have h' : Barcode (family 𝕜 fun i => pulled b (U i) (hU i)) (fun j => extend b (X j)) :=
    ⟨he.1, (extend_family_iso b 𝕜 U hU).symm.trans he.2⟩
  obtain ⟨e, he'⟩ := barcode_recovery 𝕜 hs _ h'
  refine ⟨e, fun j => reflect_iso b (summand_supported b (cut_supported b _) hx.2 j)
    (cut_supported b _) ?_⟩
  exact (he' j).trans (extend_single_iso b 𝕜 _ (hU (e j))).symm

end Corner

/-- Intersection with the upper cone at a common lower corner. -/
def floorAt (a : Plane) (U : Upset) : Upset where
  carrier := U.carrier ∩ Set.Ici a
  upper := fun _ _ h hp => ⟨U.upper h hp.1, le_trans hp.2 h⟩
  nonempty := by
    obtain ⟨p, hp⟩ := U.nonempty
    exact ⟨p ⊔ a, U.upper le_sup_left hp, Set.mem_Ici.mpr le_sup_right⟩

theorem floorAt_covers (a : Plane) {U V : Upset} {t : ℝ} (ht : 0 ≤ t)
    (h : Covers U V t) : Covers (floorAt a U) (floorAt a V) t :=
  fun p hp => ⟨h p hp.1, le_trans hp.2 (le_shift p ht)⟩

/-- With both corners imposed, the support is the intersection with a closed box. -/
theorem box_shape (a b : Plane) (U : Upset) (hc : IsClosed U.carrier)
    (hv : Convex ℝ U.carrier) : CompactConvex ((floorAt a U).carrier ∩ Set.Iic b) := by
  have he : (floorAt a U).carrier ∩ Set.Iic b = Set.Icc a b ∩ U.carrier := by
    ext p
    exact ⟨fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩⟩
  rw [he]
  refine ⟨isCompact_Icc.inter_right hc, Convex.inter ?_ hv⟩
  rw [Set.Icc_prod_eq]
  exact (convex_Icc a.1 b.1).prod (convex_Icc a.2 b.2)

theorem box_bar (𝕜 : Type u) [Field 𝕜] (a b : Plane) (U : Upset)
    (hb : b ∈ floorAt a U) (hc : IsClosed U.carrier) (hv : Convex ℝ U.carrier) :
    Bar CompactConvex (Corner.single b 𝕜 (floorAt a U)) :=
  ⟨_, Corner.interval b _ hb, box_shape a b U hc hv,
    ⟨Corner.coords b (IntervalCoordinates.indicatorCoord 𝕜 (floorAt a U))⟩⟩

#print axioms Corner.cut_barcode
#print axioms Corner.cut_recovery
#print axioms box_bar

end
end TDA.ConvexPlanar
