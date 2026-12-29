import SharpThreshold
import Rectangles

/-!
# From 3-CNF to two exact interleaving distances

The distance here is the infimum over two natural transformations and
both return equations on the full real grading poset, as defined in
Rectangles.  The formulas apply over every field.
-/

namespace PTG.Coord

open PTG.Clause
open scoped ENNReal

variable {n m : ℕ} {F : Inc n m}
  {a : Inner n m → Point} {b : Out n m → Point} {l r : ℤ}

def ThreeSAT (G : Triples n m) : Prop :=
  ∃ t : Fin n → Bool, ∀ c, ∃ j, t (G c j).1 = (G c j).2

theorem source_sat (G : Triples n m) : Satisfiable (source G) ↔ ThreeSAT G := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun c => ?_⟩
    obtain ⟨u, ⟨j, hj⟩, h⟩ := ht c
    exact ⟨j, hj.symm ▸ h⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, fun c => ?_⟩
    obtain ⟨j, hj⟩ := ht c
    exact ⟨G c j, ⟨j, rfl⟩, hj⟩

/-- Two ordinary interleaving distances with the same value. -/
def Both (K : Type*) [Field K] (a : Inner n m → Point) (b : Out n m → Point)
    (r : ℤ) (v : ℝ) : Prop :=
  RectCI.dI K (fun x => RectCI.free4 (a x)) (fun y => RectCI.free4 (b y)) = ENNReal.ofReal v ∧
  RectCI.dI K (fun x => RectCI.plane r (a x)) (fun y => RectCI.plane r (b y)) = ENNReal.ofReal v

theorem exact_from_thresholds {v u : ℝ} {d : ℝ≥0∞} (hv : 0 ≤ v) (hvu : v ≤ u)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ u → (d ≤ ENNReal.ofReal t ↔ v ≤ t)) :
    d = ENNReal.ofReal v := by
  have hd := (h v hv hvu).mpr le_rfl
  have hn : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal hv] at h'
  have he := ENNReal.ofReal_toReal hn
  have hl := (h _ ENNReal.toReal_nonneg (h'.trans hvu)).mp he.ge
  exact le_antisymm hd ((ENNReal.ofReal_le_ofReal hl).trans he.le)

namespace Sharp

variable (h : Sharp F a b l r)

include h

theorem distance (K : Type*) [Field K] {v : ℝ}
    (hv : 0 ≤ v) (hu : v ≤ (r : ℝ) + 1)
    (hf : ∀ t : ℝ, Feasible K a b t ↔ v ≤ t) : Both K a b r v := by
  have hr := h.start.trans h.stop
  constructor
  · apply exact_from_thresholds hv hu
    intro t ht hhi
    exact (RectCI.free4_real K hr a b h.rangeA h.rangeB ht hhi).trans (hf t)
  · apply exact_from_thresholds hv hu
    intro t ht hhi
    exact (RectCI.plane_real K hr a b h.rangeA h.rangeB ht hhi).trans (hf t)

theorem distance_yes (K : Type*) [Field K] (hs : Satisfiable F) : Both K a b r l := by
  have hl : 0 ≤ (l : ℝ) := by exact_mod_cast h.start
  have hlr : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast h.stop
  apply h.distance K hl (by linarith)
  intro t
  rw [h.feasible_iff]
  exact ⟨fun e => e.elim And.left (fun hr => by linarith), fun ht => .inl ⟨ht, hs⟩⟩

theorem distance_no (K : Type*) [Field K] (hs : ¬ Satisfiable F) :
    Both K a b r ((r : ℝ) + 1) := by
  have hr : 0 ≤ (r : ℝ) := by exact_mod_cast h.start.trans h.stop
  apply h.distance K (by linarith) le_rfl
  intro t
  simp [h.feasible_iff, hs]

theorem at_radius (K : Type*) [Field K] :
    (RectCI.dI K (fun x => RectCI.free4 (a x)) (fun y => RectCI.free4 (b y)) ≤
      ENNReal.ofReal (r : ℝ) ↔ Satisfiable F) ∧
    (RectCI.dI K (fun x => RectCI.plane r (a x)) (fun y => RectCI.plane r (b y)) ≤
      ENNReal.ofReal (r : ℝ) ↔ Satisfiable F) := by
  have hr := h.start.trans h.stop
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have hu : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have hl : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast h.stop
  have he : Feasible K a b r ↔ Satisfiable F := by
    rw [h.feasible_iff]
    simp [hl]
  exact ⟨(RectCI.free4_real K hr a b h.rangeA h.rangeB hr' hu).trans he,
    (RectCI.plane_real K hr a b h.rangeA h.rangeB hr' hu).trans he⟩

end Sharp

abbrev vars (n m : ℕ) := n + m * 3
abbrev clauses (m : ℕ) := m + m * 3

/-- Both metric decision problems for the unmodified list of input triples. -/
theorem decision_triples (G : Triples n m) (K : Type*) [Field K] :
    let a := inner (ordered G)
    let b := (outer : Out (vars n m) (clauses m) → Point)
    let r := R (vars n m) (clauses m)
    (RectCI.dI K (fun x => RectCI.free4 (a x)) (fun y => RectCI.free4 (b y)) ≤
      ENNReal.ofReal (r : ℝ) ↔ ThreeSAT G) ∧
    (RectCI.dI K (fun x => RectCI.plane r (a x)) (fun y => RectCI.plane r (b y)) ≤
      ENNReal.ofReal (r : ℝ) ↔ ThreeSAT G) := by
  simpa only [ordered_sat, source_sat] using
    (ordinary_sharp (ordered G) (ordered_contiguous G)).at_radius K

/-- For arbitrary triples, the ordinary integer table gives exactly R or R+1.
A perfect matching of the two lists always requires R+1. -/
theorem exact_triples (G : Triples n m) (K : Type*) [Field K] :
    let a := inner (ordered G)
    let b := (outer : Out (vars n m) (clauses m) → Point)
    let r := R (vars n m) (clauses m)
    (ThreeSAT G → Both K a b r r) ∧
    (¬ ThreeSAT G → Both K a b r ((r : ℝ) + 1)) ∧
    (∀ t : ℝ, Matched a b t ↔ (r : ℝ) + 1 ≤ t) := by
  have h := ordinary_sharp (ordered G) (ordered_contiguous G)
  have hs := (ordered_sat G).trans (source_sat G)
  exact ⟨fun e => h.distance_yes K (hs.mpr e),
    fun e => h.distance_no K (fun f => e (hs.mp f)), h.matching_iff⟩

#print axioms source_sat
#print axioms exact_from_thresholds
#print axioms Sharp.distance
#print axioms Sharp.distance_yes
#print axioms Sharp.distance_no
#print axioms Sharp.at_radius
#print axioms decision_triples
#print axioms exact_triples

end PTG.Coord
