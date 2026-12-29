import TDA.General.Base

/-!
# Matchings for arbitrary planar diagrams

A matching uses arbitrary presentations as direct sums of nonzero
indecomposable diagrams. Its relation is single-valued in both directions.
Missing labels are allowed only when the corresponding diagram is
interleaved with the zero diagram.
-/

namespace TDA.General

open Erosion Erosion.Diagram

universe u
variable {𝕜 : Type u} [Field 𝕜] {M M' N N' : Diagram.{u,u} 𝕜}
  {t : ℝ} {ht : 0 ≤ t}

/-- Exchanging the two shift maps reverses an interleaving at the same scale. -/
theorem Interleaving.symm (h : Interleaving M N ht) : Interleaving N M ht := by
  obtain ⟨f, g, hf, hg⟩ := h
  exact ⟨g, f, hg, hf⟩

/-- Conjugate the two shift maps by the given isomorphism on the left. -/
theorem Interleaving.of_iso_left (h : Interleaving M N ht) (e : Iso M M') :
    Interleaving M' N ht := by
  obtain ⟨f, g, hf, hg⟩ := h
  obtain ⟨a, ha⟩ := e
  have ha' {p q : Plane} (k : p ≤ q) (x : M'.obj p) :
      (a q).symm (M'.map k x) = M.map k ((a p).symm x) := by
    apply (a q).injective
    rw [LinearEquiv.apply_symm_apply, ha, LinearEquiv.apply_symm_apply]
  let f' : ShiftMap M' N t := {
    app := fun p => (f.app p).comp (a p).symm.toLinearMap
    comm := by
      intro p q k x
      change f.app q ((a q).symm (M'.map k x)) =
        N.map (shift_mono k t) (f.app p ((a p).symm x))
      rw [ha', f.comm] }
  let g' : ShiftMap N M' t := {
    app := fun p => (a (shift p t)).toLinearMap.comp (g.app p)
    comm := by
      intro p q k y
      change a (shift q t) (g.app q (N.map k y)) =
        M'.map (shift_mono k t) (a (shift p t) (g.app p y))
      rw [g.comm, ha] }
  refine ⟨f', g', ?_, ?_⟩
  · intro p x
    change a (shift (shift p t) t) (g.app (shift p t) (f.app p ((a p).symm x))) = _
    rw [hf, ha, LinearEquiv.apply_symm_apply]
  · intro p y
    change f.app (shift p t) ((a (shift p t)).symm (a (shift p t) (g.app p y))) = _
    rw [LinearEquiv.symm_apply_apply, hg]

/-- Transport an interleaving along natural isomorphisms of both diagrams. -/
theorem Interleaving.of_iso (h : Interleaving M N ht) (e : Iso M M') (f : Iso N N') :
    Interleaving M' N' ht :=
  ((h.of_iso_left e).symm.of_iso_left f).symm

/-- The existence of an interleaving at a fixed scale depends only on the
isomorphism classes of the two diagrams. -/
theorem interleaving_iso_iff (e : Iso M M') (f : Iso N N') :
    Interleaving M N ht ↔ Interleaving M' N' ht :=
  ⟨fun h => h.of_iso e f, fun h => h.of_iso e.symm f.symm⟩

/-- A partial bijection between two presented barcodes with interleavings
on the matched pairs and interleavings with zero on each omitted summand. -/
def Pairing {J K : Type} (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜)
    {t : ℝ} (ht : 0 ≤ t) : Prop :=
  ∃ R : J → K → Prop,
    (∀ i j k, R i j → R i k → j = k) ∧
    (∀ i k j, R i j → R k j → i = k) ∧
    (∀ i j, R i j → Interleaving (X i) (Y j) ht) ∧
    (∀ i, (¬ ∃ j, R i j) → Interleaving (X i) (family 𝕜 emptyFamily) ht) ∧
    (∀ j, (¬ ∃ i, R i j) → Interleaving (Y j) (family 𝕜 emptyFamily) ht)

/-- The decompositions and their label types are existential choices.
No finiteness or support restrictions on the labels are built into the predicate. -/
def Matching (M N : Diagram.{u,u} 𝕜) {t : ℝ} (ht : 0 ≤ t) : Prop :=
  ∃ (J K : Type) (X : J → Diagram.{u,u} 𝕜) (Y : K → Diagram.{u,u} 𝕜),
    Barcode M X ∧ Barcode N Y ∧ Pairing X Y ht

variable {J K J' K' : Type} {X : J → Diagram.{u,u} 𝕜} {Y : K → Diagram.{u,u} 𝕜}
  {X' : J' → Diagram.{u,u} 𝕜} {Y' : K' → Diagram.{u,u} 𝕜}

/-- Transposing the partial bijection exchanges the two barcodes and their
unmatched summands. -/
theorem Pairing.symm (h : Pairing X Y ht) : Pairing Y X ht := by
  obtain ⟨R, hl, hr, hp, hx, hy⟩ := h
  exact ⟨fun j i => R i j, fun j i k => hr i k j, fun j k i => hl i j k,
    fun j i hij => (hp i j hij).symm, hy, hx⟩

/-- A matching of two diagrams at a given scale also works in the reverse order. -/
theorem Matching.symm (h : Matching M N ht) : Matching N M ht := by
  obtain ⟨J, K, X, Y, hx, hy, hp⟩ := h
  exact ⟨K, J, Y, X, hy, hx, hp.symm⟩

/-- Transport a matching to isomorphic diagrams using the same two barcodes. -/
theorem Matching.of_iso (h : Matching M N ht) (e : Iso M M') (f : Iso N N') :
    Matching M' N' ht := by
  obtain ⟨J, K, X, Y, hx, hy, hp⟩ := h
  exact ⟨J, K, X, Y, ⟨hx.1, e.symm.trans hx.2⟩, ⟨hy.1, f.symm.trans hy.2⟩, hp⟩

/-- Isomorphic replacements of the two diagrams preserve all matching scales. -/
theorem matching_iso_iff (e : Iso M M') (f : Iso N N') :
    Matching M N ht ↔ Matching M' N' ht :=
  ⟨fun h => h.of_iso e f, fun h => h.of_iso e.symm f.symm⟩

/-- Transport the relation on labels, including the two omitted-label tests. -/
theorem Pairing.transport (h : Pairing X Y ht) (e : J' ≃ J) (f : K' ≃ K)
    (hx : ∀ i, Iso (X (e i)) (X' i)) (hy : ∀ j, Iso (Y (f j)) (Y' j)) :
    Pairing X' Y' ht := by
  obtain ⟨R, hl, hr, hp, hu, hv⟩ := h
  refine ⟨fun i j => R (e i) (f j),
    fun i j k a b => f.injective (hl _ _ _ a b),
    fun i k j a b => e.injective (hr _ _ _ a b),
    fun i j hij => (hp _ _ hij).of_iso (hx i) (hy j), ?_, ?_⟩
  · intro i hi
    apply Interleaving.of_iso_left _ (hx i)
    apply hu
    rintro ⟨j, hij⟩
    obtain ⟨k, rfl⟩ := f.surjective j
    exact hi ⟨k, hij⟩
  · intro j hj
    apply Interleaving.of_iso_left _ (hy j)
    apply hv
    rintro ⟨i, hij⟩
    obtain ⟨k, rfl⟩ := e.surjective i
    exact hj ⟨k, hij⟩

/-- For barcodes of upset indicators, pairing the diagrams is equivalent to
testing the corresponding interleavings on fibers, including matches to zero. -/
theorem pairing_family_iff (𝕜 : Type u) [Field 𝕜] (U : J → Upset) (V : K → Upset)
    {t : ℝ} (ht : 0 ≤ t) :
    Pairing (fun i => family 𝕜 (indicator (U i))) (fun j => family 𝕜 (indicator (V j))) ht ↔
      GradeMatched 𝕜 U V t := by
  simp only [Pairing, GradeMatched, interleaving_family_iff]

end TDA.General
