import ConvexGraph
import ConvexBarcodes

/-!
# Failure of planar generalized algebraic stability

The pointwise finite-dimensional examples have exact, attained thresholds
at 1 and C. The barcode assertions quantify over all indecomposable
decompositions, with no prior restriction on their label sets.
-/
namespace TDA.ConvexPlanar
noncomputable section
open Erosion Erosion.Diagram General
open scoped ENNReal
universe u

/-- A pair with geometric property P, a finite presentation on each side
and exact interleaving and pairing tests for all real nonnegative scales. -/
structure Example {𝕜 : Type u} [Field 𝕜] (P : Set Plane → Prop) (C n : ℕ)
    (M N : Diagram.{u,u} 𝕜) : Prop where
  pfdM : PFD M
  pfdN : PFD N
  finiteM : ∃ X : Fin n → Diagram.{u,u} 𝕜, Presentation P M X
  finiteN : ∃ Y : Fin n → Diagram.{u,u} 𝕜, Presentation P N Y
  allM : ∀ {J : Type} (X : J → Diagram.{u,u} 𝕜), Barcode M X → Presentation P M X
  allN : ∀ {K : Type} (Y : K → Diagram.{u,u} 𝕜), Barcode N Y → Presentation P N Y
  inter : ∀ (t : ℝ) (ht : 0 ≤ t), Interleaving M N ht ↔ 1 ≤ t
  pair : ∀ {J K : Type} (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜),
    Barcode M X → Barcode N Y → ∀ (t : ℝ) (ht : 0 ≤ t), Pairing X Y ht ↔ (C : ℝ) ≤ t

theorem infScale_threshold {a : ℝ} {Q : ℝ → Prop} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t → (Q t ↔ a ≤ t)) : infScale Q = ENNReal.ofReal a := by
  unfold infScale
  apply le_antisymm
  · exact iInf_le_of_le ⟨a, ha, (h a ha).mpr le_rfl⟩ le_rfl
  · exact le_iInf fun t => ENNReal.ofReal_le_ofReal ((h t.val t.property.1).mp t.property.2)

variable {𝕜 : Type u} [Field 𝕜] {M N : Diagram.{u,u} 𝕜}
  {J K : Type} {X : J → Diagram.{u,u} 𝕜} {Y : K → Diagram.{u,u} 𝕜}
  {P : Set Plane → Prop} {C n : ℕ}

namespace Example
variable (h : Example P C n M N)
include h

/-- The same threshold holds when the decompositions can be chosen freely. -/
theorem matching (t : ℝ) (ht : 0 ≤ t) : Matching M N ht ↔ (C : ℝ) ≤ t := by
  constructor
  · rintro ⟨_, _, X, Y, hx, hy, hp⟩
    exact (h.pair X Y hx hy t ht).mp hp
  · intro hc
    obtain ⟨X, hx⟩ := h.finiteM
    obtain ⟨Y, hy⟩ := h.finiteN
    exact ⟨_, _, X, Y, hx.barcode, hy.barcode, (h.pair X Y hx.barcode hy.barcode t ht).mpr hc⟩

theorem unit : Interleaving M N (zero_le_one : (0 : ℝ) ≤ 1) :=
  (h.inter 1 zero_le_one).mpr le_rfl

theorem interleaving : interleavingDist M N = 1 := by
  rw [interleavingDist, ← ENNReal.ofReal_one]
  apply infScale_threshold zero_le_one
  intro t ht
  exact ⟨fun ⟨_, p⟩ => (h.inter t ht).mp p, fun p => ⟨ht, (h.inter t ht).mpr p⟩⟩

theorem bottleneck : bottleneckDist M N = (C : ℝ≥0∞) := by
  rw [bottleneckDist, ← ENNReal.ofReal_natCast]
  apply infScale_threshold (Nat.cast_nonneg _)
  intro t ht
  exact ⟨fun ⟨_, p⟩ => (h.matching t ht).mp p, fun p => ⟨ht, (h.matching t ht).mpr p⟩⟩

theorem on_barcodes (hx : Barcode M X) (hy : Barcode N Y) :
    barcodeDist X Y = (C : ℝ≥0∞) := by
  rw [barcodeDist, ← ENNReal.ofReal_natCast]
  apply infScale_threshold (Nat.cast_nonneg _)
  intro t ht
  exact ⟨fun ⟨_, p⟩ => (h.pair X Y hx hy t ht).mp p, fun p =>
    ⟨ht, (h.pair X Y hx hy t ht).mpr p⟩⟩

/-- Every interval presentation, even if it starts with a different shape
hypothesis, is included in the preceding quantifier. -/
theorem on_presentations {Q R : Set Plane → Prop} (hx : Presentation Q M X)
    (hy : Presentation R N Y) :
    Presentation P M X ∧ Presentation P N Y ∧ barcodeDist X Y = (C : ℝ≥0∞) :=
  ⟨h.allM X hx.barcode, h.allN Y hy.barcode, h.on_barcodes hx.barcode hy.barcode⟩

end Example

/-- The first examples have closed, geometrically convex upper supports. -/
def ClosedConvexUpper (s : Set Plane) : Prop := IsClosed s ∧ Convex ℝ s ∧ IsUpperSet s

/-- All possible decompositions of the separated families have these same shapes. -/
theorem upper_presentation {I : Type} [Fintype I] {U : I → Upset}
    (hs : Summand.Separated U) (hc : ∀ i, IsClosed (U i).carrier)
    (hv : ∀ i, Convex ℝ (U i).carrier)
    (hx : Barcode (family 𝕜 U) X) : Presentation ClosedConvexUpper (family 𝕜 U) X := by
  obtain ⟨e, he⟩ := barcode_recovery 𝕜 hs X hx
  refine ⟨hx.2, fun i => ?_⟩
  apply Bar.of_iso _ (he i)
  exact ⟨_, upset_interval (U (e i)), ⟨hc _, hv _, (U (e i)).upper⟩,
    ⟨IntervalCoordinates.indicatorCoord 𝕜 (U (e i))⟩⟩

/-- The public diagram and barcode comparison theorems convert both
matrix thresholds to exact tests of natural maps and partial matchings. -/
theorem Thresholds.example_upper {U V : Fin n → Upset} (h : Thresholds 𝕜 C U V) :
    Example ClosedConvexUpper C n (family 𝕜 U) (family 𝕜 V) where
  pfdM := fiber_finiteDimensional 𝕜 U
  pfdN := fiber_finiteDimensional 𝕜 V
  finiteM := ⟨_, upper_presentation h.sepU h.closedU h.convexU (barcode_family 𝕜 U)⟩
  finiteN := ⟨_, upper_presentation h.sepV h.closedV h.convexV (barcode_family 𝕜 V)⟩
  allM _ hx := upper_presentation h.sepU h.closedU h.convexU hx
  allN _ hy := upper_presentation h.sepV h.closedV h.convexV hy
  inter t ht := (interleaving_family_iff 𝕜 U V ht).trans
    ((grade_iff_matrix 𝕜 U V ht).trans (h.inter t))
  pair _ _ hx hy t ht := (pairing_iff 𝕜 h.sepU h.sepV hx hy ht).trans
    ((gradeMatched_iff 𝕜 U V ht).trans (h.matchAt t))

/-- Exact thresholds, including attainment, for each prescribed odd radius c. -/
theorem closed_convex_examples (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ n : ℕ, 0 < n ∧ ∃ M N : Diagram.{u,u} 𝕜, Example ClosedConvexUpper (c+2) n M N := by
  obtain ⟨n, hn, U, V, h⟩ := thresholds 𝕜 c hc
  exact ⟨n, hn, _, _, h.example_upper⟩

/-- Both versions of bottleneck distance are c+2, including on *any*
pair of barcodes. In particular these distances are finite. -/
theorem exact_convex_gap (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ n : ℕ, 0 < n ∧ ∃ M N : Diagram.{u,u} 𝕜,
      PFD M ∧ PFD N ∧
      (∃ X : Fin n → Diagram.{u,u} 𝕜, Presentation ClosedConvexUpper M X) ∧
      (∃ Y : Fin n → Diagram.{u,u} 𝕜, Presentation ClosedConvexUpper N Y) ∧
      Interleaving M N (zero_le_one : (0 : ℝ) ≤ 1) ∧
      interleavingDist M N = 1 ∧ bottleneckDist M N = ((c+2 : ℕ) : ℝ≥0∞) ∧
      ∀ (J K : Type) (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜),
        Barcode M X → Barcode N Y →
          Presentation ClosedConvexUpper M X ∧ Presentation ClosedConvexUpper N Y ∧
          barcodeDist X Y = ((c+2 : ℕ) : ℝ≥0∞) := by
  obtain ⟨n, hn, M, N, h⟩ := closed_convex_examples 𝕜 c hc
  exact ⟨n, hn, M, N, h.pfdM, h.pfdN, h.finiteM, h.finiteN, h.unit,
    h.interleaving, h.bottleneck, fun _ _ X Y hx hy =>
      ⟨h.allM X hx, h.allN Y hy, h.on_barcodes hx hy⟩⟩

/-- The finite constant for dimension two cannot exist, over any fixed field. -/
theorem botnan_lesnick_9_2_false (𝕜 : Type u) [Field 𝕜] : ¬ Conjecture92Plane 𝕜 := by
  rintro ⟨a, ha, bound⟩
  obtain ⟨c, hc, hac⟩ := cutoff_above a
  obtain ⟨n, _, M, N, h⟩ := closed_convex_examples 𝕜 c hc
  obtain ⟨X, hx⟩ := h.finiteM
  obtain ⟨Y, hy⟩ := h.finiteN
  have hq := bound M N _ _ X Y (hx.mono fun _ hs => hs.2.1) (hy.mono fun _ hs => hs.2.1)
  rw [h.on_barcodes hx.barcode hy.barcode, h.interleaving, mul_one, ← ENNReal.ofReal_natCast] at hq
  have hlt : a < ((c+2 : ℕ) : ℝ) := hac.trans_le (by exact_mod_cast Nat.le_add_right c 2)
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr hlt).not_ge hq

#print axioms Example.on_presentations
#print axioms closed_convex_examples
#print axioms exact_convex_gap
#print axioms botnan_lesnick_9_2_false

end
end TDA.ConvexPlanar
