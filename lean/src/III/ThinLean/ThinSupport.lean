import ThinRestriction

/-!
# Comparing arrays with different supports

The target picks out its own active graph. An array detected on that graph
contains every target edge. If its support is no larger, the row and column
scalings extend to the ambient graph.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical

variable {E R C K : Type*} [Field K]

/-- The occupied edges of an ambient array. -/
def active (a : E → K) : Set E := {e | a e ≠ 0}

def extendOne (s : Set E) (x : s → K) (i : E) :=
  if hi : i ∈ s then x ⟨i, hi⟩ else 1

theorem extendOne_nonzero (s : Set E) (x : s → K) (hx : ∀ i, x i ≠ 0) (i : E) :
    extendOne s x i ≠ 0 := by
  unfold extendOne
  split
  · exact hx _
  · exact one_ne_zero

namespace Pattern

variable (G : Pattern R C E) {a h : E → K}

/-- Row and column equivalence tested just on the target's active edges. -/
def Matches (a h : E → K) : Prop :=
  (G.subpattern (active h)).Scales (trim (active h) a) (trim (active h) h)

theorem matches_self (a : E → K) : G.Matches a a := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => one_ne_zero, fun _ => one_ne_zero, ?_⟩
  intro e
  simp

theorem matches_subset (hm : G.Matches a h) : active h ⊆ active a := by
  obtain ⟨u, x, _, _, hf⟩ := hm
  intro e he
  have heq := hf ⟨e, he⟩
  change h e = _ * a e * _ at heq
  intro ha
  change a e = 0 at ha
  exact he (by rw [heq, ha, mul_zero, zero_mul])

theorem matches_scales (hm : G.Matches a h) (heq : active h = active a) :
    G.Scales a h := by
  obtain ⟨u, x, hu, hx, hf⟩ := hm
  refine ⟨extendOne _ u, extendOne _ x, extendOne_nonzero _ u hu,
    extendOne_nonzero _ x hx, ?_⟩
  intro e
  by_cases he : e ∈ active h
  · have hr : G.row e ∈ G.row '' active h := ⟨e, he, rfl⟩
    have hc : G.col e ∈ G.col '' active h := ⟨e, he, rfl⟩
    rw [extendOne, dif_pos hr, extendOne, dif_pos hc]
    exact hf ⟨e, he⟩
  · have he' : e ∉ active a := heq ▸ he
    have hzero : h e = 0 := not_ne_iff.mp he
    have azero : a e = 0 := not_ne_iff.mp he'
    rw [hzero, azero, mul_zero, zero_mul]

variable [Fintype E]

theorem matches_scales_of_size (hm : G.Matches a h)
    (hle : (active a).toFinset.card ≤ (active h).toFinset.card) : G.Scales a h := by
  apply G.matches_scales hm
  exact Set.toFinset_inj.mp (Finset.eq_of_subset_of_card_le
    (Set.toFinset_subset_toFinset.mpr (G.matches_subset hm)) hle)

/-- A row of the triangular transform on the ambient rank functions. -/
theorem support_transform [Fintype K] (hc : (G.subpattern (active h)).Connected) (a : E → K) :
    (∑ Y : active h → K, -weight (pairing (trim (active h) h) Y) *
      G.rank a (pad (active h) Y))
      ≡ (if G.Matches a h then 1 else 0) [ZMOD (Fintype.card K : ℤ) - 1] := by
  simp_rw [G.rank_padded]
  unfold Matches
  convert! (G.subpattern (active h)).rank_transform (h := trim (active h) h)
    hc (fun e => e.property) (trim (active h) a) using 1
  congr 2
  exact Subsingleton.elim _ _

end Pattern

end

#print axioms extendOne_nonzero
#print axioms Pattern.matches_self
#print axioms Pattern.matches_subset
#print axioms Pattern.matches_scales
#print axioms Pattern.matches_scales_of_size
#print axioms Pattern.support_transform

end TensorTDA.Thin

