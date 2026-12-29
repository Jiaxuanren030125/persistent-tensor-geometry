import ConvexTruncate

/-!
# Extending bounded diagrams along a retraction

Pullback along p ↦ p ⊓ b preserves indecomposability and reflects isomorphism
on the diagrams that vanish outside p ≤ b. This allows barcode recovery after
truncation, without any decomposition uniqueness result as an extra assumption.
-/
namespace TDA.ConvexPlanar.Corner
noncomputable section
open Erosion Erosion.Diagram General
open scoped Classical DirectSum
universe u
variable {𝕜 : Type u} [Field 𝕜] {M N : Diagram.{u,u} 𝕜} (b : Plane)

/-- Pullback along the product-order meet with the common upper corner. -/
def extend (M : Diagram.{u,u} 𝕜) : Diagram.{u,u} 𝕜 where
  obj p := M.obj (p ⊓ b)
  map h := M.map (inf_le_inf h le_rfl)
  map_id _ := M.map_id _
  map_comp _ _ := M.map_comp _ _

theorem extend_iso (h : Iso M N) : Iso (extend b M) (extend b N) := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun p => e (p ⊓ b), fun _ _ h x => he (inf_le_inf h le_rfl) x⟩

/-- Recover a map on the original diagrams by restriction to the retained grades. -/
def descend (hN : Supported b N) (f : General.Map (extend b M) (extend b N)) :
    General.Map M N where
  app p := if h : p ≤ b then
      (N.map (inf_le_left : p ⊓ b ≤ p)).comp
        ((f.app p).comp (M.map (le_inf le_rfl h)))
    else 0
  comm := by
    intro p q h x
    by_cases hq : q ≤ b
    · have hp := h.trans hq
      have e := f.comm h (M.map (le_inf le_rfl hp) x)
      change f.app q (M.map (inf_le_inf h le_rfl) (M.map (le_inf le_rfl hp) x)) =
        N.map (inf_le_inf h le_rfl) (f.app p (M.map (le_inf le_rfl hp) x)) at e
      rw [map_map] at e
      rw [dif_pos hp, dif_pos hq]
      change N.map inf_le_left (f.app q (M.map (le_inf le_rfl hq) (M.map h x))) =
        N.map h (N.map inf_le_left (f.app p (M.map (le_inf le_rfl hp) x)))
      rw [map_map, e, map_map, map_map]
    · exact (hN q hq _).trans (hN q hq _).symm

theorem descend_app (hN : Supported b N) (f : General.Map (extend b M) (extend b N))
    (p : Plane) (x : M.obj (p ⊓ b)) :
    (descend b hN f).app (p ⊓ b) x = f.app p x := by
  have h : p ⊓ b ≤ b := inf_le_right
  have e := f.comm (inf_le_left : p ⊓ b ≤ p) (M.map (le_inf le_rfl h) x)
  change f.app p (M.map (inf_le_inf (inf_le_left : p ⊓ b ≤ p) le_rfl)
      (M.map (le_inf le_rfl h) x)) = N.map _ (f.app (p ⊓ b) (M.map (le_inf le_rfl h) x)) at e
  rw [map_map, map_same] at e
  simp only [descend, dif_pos h, LinearMap.comp_apply]
  exact e.symm

theorem extend_indecomp (hM : Supported b M) (h : Indecomp M) : Indecomp (extend b M) := by
  constructor
  · obtain ⟨p, x, hx⟩ := h.1
    have hp : p ≤ b := Classical.byContradiction fun hn => hx (hM p hn x)
    refine ⟨p, ?_⟩
    change ∃ x : M.obj (p ⊓ b), x ≠ 0
    rw [inf_eq_left.mpr hp]
    exact ⟨x, hx⟩
  · intro f hf
    have h' : ∀ p x, (descend b hM f).app p ((descend b hM f).app p x) =
        (descend b hM f).app p x := by
      intro p
      by_cases hp : p ≤ b
      · rw [← inf_eq_left.mpr hp]
        intro x
        rw [descend_app, descend_app, hf]
      · exact fun x => (hM p hp _).trans (hM p hp _).symm
    rcases h.2 (descend b hM f) h' with hz | hi
    · exact .inl fun p x => (descend_app b hM f p x).symm.trans (hz _ x)
    · exact .inr fun p x => (descend_app b hM f p x).symm.trans (hi _ x)

/-- For two bounded diagrams, an isomorphism of the extensions suffices. -/
theorem reflect_iso (hM : Supported b M) (hN : Supported b N)
    (h : Iso (extend b M) (extend b N)) : Iso M N := by
  obtain ⟨e, he⟩ := h
  let f : General.Map (extend b M) (extend b N) :=
    ⟨fun p => (e p).toLinearMap, fun h x => he h x⟩
  let g : General.Map (extend b N) (extend b M) := {
    app := fun p => (e p).symm.toLinearMap
    comm := by
      intro p q h x
      apply (e q).injective
      change e q ((e q).symm _) = e q ((extend b M).map h ((e p).symm x))
      rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply] }
  have left_inv (p : Plane) : Function.LeftInverse (descend b hM g |>.app p)
      (descend b hN f |>.app p) := by
    by_cases hp : p ≤ b
    · rw [← inf_eq_left.mpr hp]
      intro x
      rw [descend_app, descend_app]
      exact (e p).symm_apply_apply x
    · exact fun x => (hM p hp _).trans (hM p hp x).symm
  have right_inv (p : Plane) : Function.RightInverse (descend b hM g |>.app p)
      (descend b hN f |>.app p) := by
    by_cases hp : p ≤ b
    · rw [← inf_eq_left.mpr hp]
      intro x
      rw [descend_app, descend_app]
      exact (e p).apply_symm_apply x
    · exact fun x => (hN p hp _).trans (hN p hp x).symm
  exact ⟨fun p => LinearEquiv.ofBijective ((descend b hN f).app p)
      ⟨(left_inv p).injective, (right_inv p).surjective⟩,
    fun _ _ h x => (descend b hN f).comm h x⟩

variable {J : Type} {X : J → Diagram.{u,u} 𝕜}

/-- Vanishing of a direct sum at a grade forces vanishing of each summand. -/
theorem summand_supported (hM : Supported b M) (h : Iso M (sum X)) (j : J) :
    Supported b (X j) := by
  obtain ⟨s, _, _⟩ := sum_splits h
  intro p hp x
  have hz := hM p hp ((s j).inc.app p x)
  exact ((s j).leftInv p x).symm.trans (by rw [hz, map_zero])

theorem sum_supported (hX : ∀ j, Supported b (X j)) : Supported b (sum X) := by
  intro p hp x
  change (⨁ j, (X j).obj p) at x
  exact DFinsupp.ext fun j => hX j p hp (x j)

/-- Pullback commutes with the arbitrary direct sum, with the same label type. -/
theorem extend_barcode (hM : Supported b M) (h : Barcode M X) :
    Barcode (extend b M) (fun j => extend b (X j)) :=
  ⟨fun j => extend_indecomp b (summand_supported b hM h.2 j) (h.1 j), extend_iso b h.2⟩

#print axioms extend_barcode
#print axioms reflect_iso

end
end TDA.ConvexPlanar.Corner
