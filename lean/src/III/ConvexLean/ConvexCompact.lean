import ConvexProbes
import ConvexStability

/-!
# Exact gaps for compact convex planar intervals

For each odd c, the same examples may be intersected with a single closed
rectangle, simultaneously preserving both exact distance thresholds.
-/
namespace TDA.ConvexPlanar
noncomputable section
open Erosion Erosion.Diagram General
open scoped ENNReal
universe u

namespace Box
variable {S : Type} [Fintype S] {D : Cost S} (W : Box D)
  (𝕜 : Type u) [Field 𝕜] {I : Type} {t : ℝ}

/-- The inverse matrices still define an interleaving after imposing both corners. -/
theorem upper_inter [Fintype I] [DecidableEq I] (e g : I → S) (ht : 0 ≤ t)
    (h : Interleaved 𝕜 (fun i => D.upset (e i)) (fun i => D.upset (g i)) t) :
    Interleaving (W.moduleOf 𝕜 e) (W.moduleOf 𝕜 g) ht := by
  obtain ⟨A, B, hab, hba, hf, hg⟩ := h
  apply Corner.cut_inter
  apply (interleaving_family_iff 𝕜 _ _ ht).mpr
  apply (grade_iff_matrix 𝕜 _ _ ht).mpr
  exact ⟨A, B, hab, hba, fun i j h => floorAt_covers _ ht (hf i j h),
    fun i j h => floorAt_covers _ ht (hg i j h)⟩

/-- A permutation of the original upper sets provides a pairing of the clipped bars. -/
theorem upper_pair (e g : I → S) (ht : 0 ≤ t)
    (h : Matched (fun i => D.upset (e i)) (fun i => D.upset (g i)) t) :
    Pairing (fun i => W.piece 𝕜 (e i)) (fun i => W.piece 𝕜 (g i)) ht := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i j => f i = j, fun _ _ _ a b => a.symm.trans b,
    fun _ _ _ a b => f.injective (a.trans b.symm), ?_,
    fun i hi => (hi ⟨f i, rfl⟩).elim, fun j hj => (hj (f.surjective j)).elim⟩
  rintro i _ rfl
  apply Corner.cut_inter
  apply (interleaving_family_iff 𝕜 _ _ ht).mpr
  apply (indicator_iff 𝕜 _ _ ht).mpr
  exact ⟨floorAt_covers _ ht (hf i).1, floorAt_covers _ ht (hf i).2⟩

/-- Every pairing below or at the cap lifts back to an original matching.
The tests for unmatched bars remain in force. -/
theorem lower_pair (e g : I → S) {ht : 0 ≤ t} (hc : t ≤ D.cap)
    (h : Pairing (fun i => W.piece 𝕜 (e i)) (fun i => W.piece 𝕜 (g i)) ht) :
    Matched (fun i => D.upset (e i)) (fun i => D.upset (g i)) t := by
  obtain ⟨R, hl, hr, hp, hx, hy⟩ := h
  apply (gradeMatched_iff 𝕜 _ _ ht).mp
  refine ⟨R, hl, hr, ?_, fun i hi => (W.live 𝕜 (e i) hc (hx i hi)).elim,
    fun j hj => (W.live 𝕜 (g j) hc (hy j hj)).elim⟩
  intro i j hij
  obtain ⟨_, ha⟩ := W.reaches 𝕜 (fun _ : Unit => e i) (fun _ : Unit => g j) () hc
    (hp i j hij)
  obtain ⟨_, hb⟩ := W.reaches 𝕜 (fun _ : Unit => g j) (fun _ : Unit => e i) () hc
    (hp i j hij).symm
  exact (indicator_iff 𝕜 _ _ ht).mpr ⟨(D.covers _ _ _).mpr ha, (D.covers _ _ _).mpr hb⟩

/-- Transfer both exact thresholds from a directed cost realization into its
common compact window. A single distinguished source with all crossing
costs at least one suffices for the lower interleaving bound. -/
theorem lift_thresholds {n C : ℕ} (e g : Fin n → S)
    (he : Function.Injective e) (hg : Function.Injective g)
    (hz : ∀ v w, D.d v w ≤ 0 → v = w)
    (hcap : D.cap = (C : ℝ)) (hpos : 1 ≤ D.cap)
    (i : Fin n) (hi : ∀ j, 1 ≤ D.d (e i) (g j))
    (h : Thresholds 𝕜 C (fun k => D.upset (e k)) (fun k => D.upset (g k))) :
    Example CompactConvex C n (W.moduleOf 𝕜 e) (W.moduleOf 𝕜 g) where
  pfdM := Corner.cut_pfd W.hi (fiber_finiteDimensional 𝕜 _)
  pfdN := Corner.cut_pfd W.hi (fiber_finiteDimensional 𝕜 _)
  finiteM := ⟨_, W.presentation 𝕜 hz e he _ (W.barcode 𝕜 e)⟩
  finiteN := ⟨_, W.presentation 𝕜 hz g hg _ (W.barcode 𝕜 g)⟩
  allM := W.presentation 𝕜 hz e he
  allN := W.presentation 𝕜 hz g hg
  inter := by
    intro t ht
    constructor
    · intro hint
      by_cases htc : t ≤ D.cap
      · obtain ⟨j, hj⟩ := W.reaches 𝕜 e g i htc hint
        exact (hi j).trans hj
      · exact hpos.trans (le_of_not_ge htc)
    · exact fun h1 => W.upper_inter 𝕜 e g ht ((h.inter t).mpr h1)
  pair := by
    intro J K X Y hx hy t ht
    rw [W.pairing_iff 𝕜 hz e g he hg hx hy ht]
    constructor
    · intro hp
      by_cases htc : t ≤ D.cap
      · exact (h.matchAt t).mp (W.lower_pair 𝕜 e g htc hp)
      · exact hcap.ge.trans (le_of_not_ge htc)
    · exact fun hc => W.upper_pair 𝕜 e g ht ((h.matchAt t).mpr hc)

end Box

/-- Compact convex examples with the same exact interleaving and matching scales. -/
theorem compact_convex_examples (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ n : ℕ, 0 < n ∧ ∃ M N : Diagram.{u,u} 𝕜, Example CompactConvex (c+2) n M N := by
  obtain ⟨n, hn, A, B, S, hab, hba, hS⟩ := inverse_counterexample 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D := graphCost (support A B) (c+2)
  obtain ⟨W⟩ := exists_box D
  have hz (v w) (h : D.d v w ≤ 0) : v = w :=
    zero_forces_eq (support A B) (c+2) (by omega) ((D.covers v w 0).mpr h)
  let i : Fin n := ⟨0, hn⟩
  have hi (j : Fin n) : 1 ≤ D.d (.inl i) (.inr j) := by
    have hnz : clipped (support A B) (c+2) (.inl i) (.inr j) ≠ 0 := by
      intro h
      have ha : D.d (.inl i) (.inr j) ≤ 0 := by
        change (clipped (support A B) (c+2) (.inl i) (.inr j) : ℝ) ≤ 0
        rw [h, Nat.cast_zero]
      cases hz _ _ ha
    change 1 ≤ (clipped (support A B) (c+2) (.inl i) (.inr j) : ℝ)
    exact_mod_cast (show 1 ≤ clipped (support A B) (c+2) (.inl i) (.inr j) by omega)
  have hpos : 1 ≤ D.cap := by
    change 1 ≤ ((c + 2 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ c + 2 by omega)
  exact ⟨n, hn, _, _, W.lift_thresholds 𝕜 Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    hz rfl hpos i hi (of_deficit A B c hc hab hba S hS)⟩

/-- Both bottleneck conventions give c+2 for finite sums of compact convex bars,
even with unrestricted choices of indecomposable decompositions. -/
theorem exact_compact_gap (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ n : ℕ, 0 < n ∧ ∃ M N : Diagram.{u,u} 𝕜,
      PFD M ∧ PFD N ∧
      (∃ X : Fin n → Diagram.{u,u} 𝕜, Presentation CompactConvex M X) ∧
      (∃ Y : Fin n → Diagram.{u,u} 𝕜, Presentation CompactConvex N Y) ∧
      Interleaving M N (zero_le_one : (0 : ℝ) ≤ 1) ∧
      interleavingDist M N = 1 ∧ bottleneckDist M N = ((c+2 : ℕ) : ℝ≥0∞) ∧
      ∀ (J K : Type) (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜),
        Barcode M X → Barcode N Y →
          Presentation CompactConvex M X ∧ Presentation CompactConvex N Y ∧
          barcodeDist X Y = ((c+2 : ℕ) : ℝ≥0∞) := by
  obtain ⟨n, hn, M, N, h⟩ := compact_convex_examples 𝕜 c hc
  exact ⟨n, hn, M, N, h.pfdM, h.pfdN, h.finiteM, h.finiteN, h.unit,
    h.interleaving, h.bottleneck, fun _ _ X Y hx hy =>
      ⟨h.allM X hx, h.allN Y hy, h.on_barcodes hx hy⟩⟩

/-- Even the compact convex, pointwise finite-dimensional restriction fails. -/
theorem no_compact_bound (𝕜 : Type u) [Field 𝕜] :
    ¬ ∃ a : ℝ, 0 ≤ a ∧ ∀ (M N : Diagram.{u,u} 𝕜) (J K : Type)
      (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜),
      PFD M → PFD N → Presentation CompactConvex M X → Presentation CompactConvex N Y →
        barcodeDist X Y ≤ ENNReal.ofReal a * interleavingDist M N := by
  rintro ⟨a, ha, bound⟩
  obtain ⟨c, hc, hac⟩ := cutoff_above a
  obtain ⟨n, _, M, N, h⟩ := compact_convex_examples 𝕜 c hc
  obtain ⟨X, hx⟩ := h.finiteM
  obtain ⟨Y, hy⟩ := h.finiteN
  have hq := bound M N _ _ X Y h.pfdM h.pfdN hx hy
  rw [h.on_barcodes hx.barcode hy.barcode, h.interleaving, mul_one, ← ENNReal.ofReal_natCast] at hq
  have hlt : a < ((c+2 : ℕ) : ℝ) := hac.trans_le (by exact_mod_cast Nat.le_add_right c 2)
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr hlt).not_ge hq

#print axioms Box.lift_thresholds
#print axioms compact_convex_examples
#print axioms exact_compact_gap
#print axioms no_compact_bound

end
end TDA.ConvexPlanar
