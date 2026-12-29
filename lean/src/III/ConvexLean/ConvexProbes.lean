import ConvexWindow
import ConvexGraph

/-!
# Detecting the original cost thresholds inside a common box

A sufficiently large box contains every test grade and its diagonal translates
up to twice the cap. Hence every corresponding source coordinate survives
the double shift, even at the boundary of the admissible range.
-/
namespace TDA.ConvexPlanar
noncomputable section
open Erosion Erosion.Diagram General
universe u

/-- A common rectangle containing all the necessary tests. -/
structure Box {S : Type} [Fintype S] (D : Cost S) where
  lo : Plane
  hi : Plane
  low : ∀ v, lo ≤ D.point v
  high : ∀ v, shift (D.point v) (D.cap + D.cap) ≤ hi

theorem exists_box {S : Type} [Fintype S] (D : Cost S) : Nonempty (Box D) := by
  obtain ⟨lo, hl⟩ := Finite.exists_ge D.point
  obtain ⟨hi, hh⟩ := Finite.exists_le (fun v => shift (D.point v) (D.cap + D.cap))
  exact ⟨⟨lo, hi, hl, hh⟩⟩

namespace Box
variable {S : Type} [Fintype S] {D : Cost S} (W : Box D) {I J K : Type}

theorem twice (v : S) {t : ℝ} (h : t ≤ D.cap) :
    shift (shift (D.point v) t) t ≤ W.hi := by
  refine le_trans ?_ (W.high v)
  constructor <;> simp only [shift] <;> linarith only [h]

theorem point_le (v : S) : D.point v ≤ W.hi := by
  have hc := (D.nonneg v v).trans (D.bounded v v)
  simpa only [shift_zero] using W.twice v hc

abbrev base (v : S) : Upset := floorAt W.lo (D.upset v)

theorem point_mem (v : S) : D.point v ∈ W.base v :=
  ⟨D.point_mem v, W.low v⟩

theorem top_mem (v : S) : W.hi ∈ W.base v :=
  (W.base v).upper (W.point_le v) (W.point_mem v)

/-- The witness grades distinguish the pulled barcodes, despite the clipping. -/
theorem separated (hz : ∀ v w, D.d v w ≤ 0 → v = w) (e : I → S) (he : Function.Injective e) :
    Summand.Separated (fun i => Corner.pulled W.hi (W.base (e i)) (W.top_mem (e i))) := by
  intro i j h
  have hp : D.point (e i) ⊓ W.hi ∈ W.base (e i) := by
    rw [inf_eq_left.mpr (W.point_le _)]
    exact W.point_mem _
  have hq : shift (D.point (e i)) 0 ⊓ W.hi ∈ W.base (e j) := h _ hp
  rw [shift_zero, inf_eq_left.mpr (W.point_le _)] at hq
  apply he
  apply hz
  apply (D.probe (e i) (e j) 0).mp
  rw [shift_zero]
  exact hq.1

variable (𝕜 : Type u) [Field 𝕜]

abbrev moduleOf (e : I → S) := Corner.cut W.hi (family 𝕜 fun i => W.base (e i))
abbrev piece (v : S) := Corner.single W.hi 𝕜 (W.base v)

theorem barcode [Fintype I] (e : I → S) :
    Barcode (W.moduleOf 𝕜 e) (fun i => W.piece 𝕜 (e i)) :=
  Corner.cut_barcode W.hi 𝕜 _ (fun i => W.top_mem (e i))

theorem recover [Fintype I] (hz : ∀ v w, D.d v w ≤ 0 → v = w)
    (e : I → S) (he : Function.Injective e) (X : J → Diagram.{u,u} 𝕜)
    (hx : Barcode (W.moduleOf 𝕜 e) X) :
    ∃ f : J ≃ I, ∀ j, Iso (X j) (W.piece 𝕜 (e (f j))) :=
  Corner.cut_recovery W.hi 𝕜 _ _ (W.separated hz e he) X hx

theorem presentation [Fintype I] (hz : ∀ v w, D.d v w ≤ 0 → v = w)
    (e : I → S) (he : Function.Injective e) (X : J → Diagram.{u,u} 𝕜)
    (hx : Barcode (W.moduleOf 𝕜 e) X) : Presentation CompactConvex (W.moduleOf 𝕜 e) X := by
  obtain ⟨f, hf⟩ := W.recover 𝕜 hz e he X hx
  exact ⟨hx.2, fun j => (box_bar 𝕜 W.lo W.hi _ (W.top_mem _) (D.closed _) (D.convex _)).of_iso
    (hf j)⟩

theorem pairing_iff [Fintype I] (hz : ∀ v w, D.d v w ≤ 0 → v = w)
    (e g : I → S) (he : Function.Injective e) (hg : Function.Injective g)
    {X : J → Diagram.{u,u} 𝕜} {Y : K → Diagram.{u,u} 𝕜}
    (hx : Barcode (W.moduleOf 𝕜 e) X) (hy : Barcode (W.moduleOf 𝕜 g) Y)
    {t : ℝ} (ht : 0 ≤ t) :
    Pairing X Y ht ↔ Pairing (fun i => W.piece 𝕜 (e i)) (fun i => W.piece 𝕜 (g i)) ht := by
  obtain ⟨a, ha⟩ := W.recover 𝕜 hz e he X hx
  obtain ⟨b, hb⟩ := W.recover 𝕜 hz g hg Y hy
  constructor
  · intro hp
    refine hp.transport a.symm b.symm ?_ ?_
    · intro i
      simpa only [Equiv.apply_symm_apply] using ha (a.symm i)
    · intro j
      simpa only [Equiv.apply_symm_apply] using hb (b.symm j)
  · exact fun hp => hp.transport a b (fun i => (ha i).symm) (fun j => (hb j).symm)

/-- At any scale through the cap, a nonzero source coordinate survives
the double shift. An interleaving must pass through a nonzero target fiber. -/
theorem detects (e : I → S) (i : I) {N : Diagram.{u,u} 𝕜}
    {t : ℝ} {ht : 0 ≤ t} (hc : t ≤ D.cap) (h : Interleaving (W.moduleOf 𝕜 e) N ht) :
    ∃ x : N.obj (shift (D.point (e i)) t), x ≠ 0 := by
  classical
  obtain ⟨f, g, hf, _⟩ := h
  let p := D.point (e i)
  let U := fun j => W.base (e j)
  have hm : Pi.single i (1 : 𝕜) ∈ Fiber 𝕜 U p := by
    intro j hj
    have hne : j ≠ i := by rintro rfl; exact hj (W.point_mem _)
    exact Pi.single_eq_of_ne hne _
  let x : (W.moduleOf 𝕜 e).obj p := ⟨⟨Pi.single i 1, hm⟩, .inl (W.point_le _)⟩
  refine ⟨f.app p x, fun hz => ?_⟩
  have he := hf p x
  rw [hz, map_zero] at he
  have he' := congrArg (fun z : (W.moduleOf 𝕜 e).obj (shift (shift p t) t) => z.val) he
  rw [Corner.cut_map W.hi _ (W.twice (e i) hc)] at he'
  have hi := congrArg (fun y : (family 𝕜 U).obj (shift (shift p t) t) => y.val i) he'
  change (0 : 𝕜) = (Pi.single i (1 : 𝕜) : I → 𝕜) i at hi
  rw [Pi.single_eq_same] at hi
  exact zero_ne_one hi

/-- In particular, no clipped bar can be left unmatched through the cap. -/
theorem live (v : S) {t : ℝ} {ht : 0 ≤ t} (hc : t ≤ D.cap) :
    ¬ Interleaving (W.piece 𝕜 v) (family 𝕜 emptyFamily) ht := by
  intro h
  obtain ⟨x, hx⟩ := W.detects 𝕜 (fun _ : Unit => v) () hc h
  exact hx (Subtype.ext (funext fun i => nomatch i))

/-- A source label must reach some target label with cost at most the scale. -/
theorem reaches (e : I → S) (g : J → S) (i : I) {t : ℝ} {ht : 0 ≤ t}
    (hc : t ≤ D.cap) (h : Interleaving (W.moduleOf 𝕜 e) (W.moduleOf 𝕜 g) ht) :
    ∃ j, D.d (e i) (g j) ≤ t := by
  obtain ⟨x, hx⟩ := W.detects 𝕜 e i hc h
  by_contra hn
  apply hx
  apply Subtype.ext
  apply Subtype.ext
  funext j
  exact x.val.property j (fun hp => hn ⟨j, (D.probe _ _ _).mp hp.1⟩)

end Box

#print axioms Box.presentation
#print axioms Box.pairing_iff
#print axioms Box.live
#print axioms Box.reaches

end
end TDA.ConvexPlanar
