import ExactDistances

/-!
# Bottleneck distance on the supplied decompositions

Use actual singleton interleaving distances as pair costs, and distances
to the empty sum as deletion costs. A matching can initially be partial.
At the relevant thresholds every unmatched summand costs too much.
-/

noncomputable section

namespace PTG.Coord

open PTG.Clause
open scoped ENNReal

variable {D X Y : Type}

def single (b : RectCI.Box D) : Unit → RectCI.Box D := fun _ => b
def empty (D : Type) : Empty → RectCI.Box D := Empty.elim

/-- Existence of a partial matching of cost at most t with the supplied multiplicities. -/
def PartialCost (K : Type*) [Field K] (U : X → RectCI.Box D) (V : Y → RectCI.Box D)
    (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ M : X → Y → Prop,
    (∀ x y z, M x y → M x z → y = z) ∧
    (∀ x w y, M x y → M w y → x = w) ∧
    (∀ x y, M x y → RectCI.dI K (single (U x)) (single (V y)) ≤ ENNReal.ofReal t) ∧
    (∀ x, (∃ y, M x y) ∨ RectCI.dI K (single (U x)) (empty D) ≤ ENNReal.ofReal t) ∧
    (∀ y, (∃ x, M x y) ∨ RectCI.dI K (empty D) (single (V y)) ≤ ENNReal.ofReal t)

def dB (K : Type*) [Field K] (U : X → RectCI.Box D) (V : Y → RectCI.Box D) : ℝ≥0∞ :=
  ⨅ t : ℝ, ⨅ _ : PartialCost K U V t, ENNReal.ofReal t

/-- The common-grade hypothesis needed only through r+1. -/
structure Geometry (r : ℤ) (φ : Point → RectCI.Box D) : Prop where
  arrow : ∀ x y t, (φ x).Arrow (φ y) t ↔ Reach t x y
  alive : ∀ x, InRange r x → ∀ t : ℝ, 0 ≤ t → t ≤ (r : ℝ)+1 →
    (φ x).Alive (fun _ => 3*(r : ℝ)) ∧
    (φ x).Alive (RectCI.shift (RectCI.shift (fun _ => 3*(r : ℝ)) t) t)

variable {r : ℤ}

theorem free_geometry (r : ℤ) : Geometry r RectCI.free4 where
  arrow x y t := RectCI.Box.free_arrow _ _ _
  alive x hx t ht _ := by
    have h : RectCI.realGrade x ≤ (fun _ => 3*(r : ℝ)) := by
      intro k
      change (x k : ℝ) ≤ 3*(r : ℝ)
      exact_mod_cast (hx k).2
    exact ⟨(RectCI.Box.free_alive _ _).mpr h,
      (RectCI.Box.free_alive _ _).mpr (h.trans (RectCI.le_double _ ht))⟩

/-- The ordinary planar placement with a variable common upper translation. -/
def boxAt (s : ℝ) (p : Point) := RectCI.folded (n := 2) s (RectCI.realGrade p)

theorem box_geometry {s : ℝ} (hs : 5 * (r : ℝ) + 2 < s) : Geometry r (boxAt s) where
  arrow x y t := RectCI.folded_arrow (n := 2) s (RectCI.realGrade x) (RectCI.realGrade y) t
  alive x hx t ht hu := by
    have h : (boxAt s x).lo ≤ (fun _ => 3*(r : ℝ)) := by
      intro k
      change (x (Fin.castAdd 2 k) : ℝ) ≤ 3*(r : ℝ)
      exact_mod_cast (hx (Fin.castAdd 2 k)).2
    have hd := RectCI.le_double (fun _ : Fin 2 => 3*(r : ℝ)) ht
    have hi : (boxAt s x).Alive (RectCI.shift (RectCI.shift (fun _ => 3*(r : ℝ)) t) t) := by
      refine ⟨h.trans hd, ?_⟩
      intro k _
      change 3*(r : ℝ)+t+t < s + (x (Fin.natAdd 2 k) : ℝ)
      have hp : 0 ≤ (x (Fin.natAdd 2 k) : ℝ) := by exact_mod_cast (hx (Fin.natAdd 2 k)).1
      linarith
    exact ⟨hi.between h hd, hi⟩

theorem plane_geometry (hr : 0 ≤ r) : Geometry r (RectCI.plane r) := by
  have : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  exact box_geometry (s := 8*(r : ℝ)+8) (by linarith)

/-- Smaller offset used in the separated-rank table. -/
def plane8 (r : ℤ) := boxAt (8 * (r : ℝ))

theorem plane8_geometry (hr : 1 ≤ r) : Geometry r (plane8 r) := by
  have : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  exact box_geometry (s := 8*(r : ℝ)) (by linarith)

variable {φ : Point → RectCI.Box D}

namespace Geometry

variable (g : Geometry r φ) (K : Type*) [Field K] {t : ℝ}

include g

theorem full (x : Point) (hx : InRange r x) (ht : 0 ≤ t) (hu : t ≤ (r : ℝ)+1) :
    RectCI.Full (single (φ x)) (fun _ => 3*(r : ℝ)) t :=
  fun _ => g.alive x hx t ht hu

variable [Finite D]

theorem pair_cost {x y : Point} (hx : InRange r x) (hy : InRange r y)
    (ht : 0 ≤ t) (hu : t ≤ (r : ℝ)+1) :
    RectCI.dI K (single (φ x)) (single (φ y)) ≤ ENNReal.ofReal t ↔
      Reach t x y ∧ Reach t y x := by
  rw [RectCI.distance_iff_inverse K _ _ ht (g.full x hx ht hu) (g.full y hy ht hu)]
  simp only [single, g.arrow]
  constructor
  · intro h
    obtain ⟨_, he⟩ := diagonal (K := K) (X := Unit) (Y := Unit)
      (A := fun _ _ => Reach t x y) (B := fun _ _ => Reach t y x) h ()
    exact he
  · intro h
    exact permutation_pair K (Equiv.refl Unit)
      (A := fun _ _ => Reach t x y) (B := fun _ _ => Reach t y x) (fun _ => h)

theorem no_drop_right {y : Point} (hy : InRange r y)
    (ht : 0 ≤ t) (hu : t ≤ (r : ℝ)+1) :
    ¬ RectCI.dI K (empty D) (single (φ y)) ≤ ENNReal.ofReal t := by
  have hem : RectCI.Full (empty D) (fun _ => 3*(r : ℝ)) t := fun i => i.elim
  rw [RectCI.distance_iff_inverse K _ _ ht hem (g.full y hy ht hu)]
  intro h
  obtain ⟨i, _⟩ := diagonal (K := K) (X := Empty) (Y := Unit)
    (A := fun j i => ((empty D) i).Arrow (single (φ y) j) t)
    (B := fun j i => (single (φ y) j).Arrow ((empty D) i) t) h ()
  exact i.elim

end Geometry

namespace Sharp

variable [Finite D]

variable {n m : ℕ} {F : Inc n m} {a : Inner n m → Point} {b : Out n m → Point}
  {l : ℤ} (h : Sharp F a b l r) (g : Geometry r φ)

include h g

theorem under_cap (K : Type*) [Field K] {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ (r : ℝ)+1) :
    RectCI.dI K (fun x => φ (a x)) (fun y => φ (b y)) ≤ ENNReal.ofReal t ↔
      Feasible K a b t := by
  have hx : RectCI.Full (fun x => φ (a x)) (fun _ => 3*(r : ℝ)) t :=
    fun x => g.alive _ (h.rangeA x) t ht hu
  have hy : RectCI.Full (fun y => φ (b y)) (fun _ => 3*(r : ℝ)) t :=
    fun y => g.alive _ (h.rangeB y) t ht hu
  rw [RectCI.distance_iff_inverse K _ _ ht hx hy]
  simp only [g.arrow]
  exact Iff.rfl

theorem exact_yes (K : Type*) [Field K] (hs : Satisfiable F) :
    RectCI.dI K (fun x => φ (a x)) (fun y => φ (b y)) = ENNReal.ofReal (l : ℝ) := by
  have hl : 0 ≤ (l : ℝ) := by exact_mod_cast h.start
  have hlr : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast h.stop
  apply exact_from_thresholds (u := (r : ℝ)+1) hl (by linarith)
  intro t ht hu
  rw [h.under_cap g K ht hu, h.feasible_iff]
  exact ⟨fun e => e.elim And.left (fun he => by linarith), fun he => .inl ⟨he, hs⟩⟩

theorem exact_no (K : Type*) [Field K] (hs : ¬ Satisfiable F) :
    RectCI.dI K (fun x => φ (a x)) (fun y => φ (b y)) = ENNReal.ofReal ((r : ℝ)+1) := by
  have hr : 0 ≤ (r : ℝ) := by exact_mod_cast h.start.trans h.stop
  apply exact_from_thresholds (by linarith) le_rfl
  intro t ht hu
  rw [h.under_cap g K ht hu]
  simp [h.feasible_iff, hs]

theorem partial_lower (K : Type*) [Field K] {t : ℝ}
    (ht : PartialCost K (fun x => φ (a x)) (fun y => φ (b y)) t) :
    (r : ℝ) + 1 ≤ t := by
  by_contra! hu
  obtain ⟨ht, M, uniq, _, cost, _, right⟩ := ht
  have all (y : Out n m) : ∃ x, M x y :=
    (right y).resolve_right (g.no_drop_right K (h.rangeB y) ht hu.le)
  have shared (x : Inner n m) (y : Out n m) (he : M x y) : lower y x ∧ upper F y x := by
    have hc := (g.pair_cost K (h.rangeA x) (h.rangeB y) ht hu.le).mp (cost x y he)
    exact ⟨(h.right y x).1.mp (test_of_reach hc.1 hu),
      (h.right y x).2.mp (test_of_reach hc.2 hu)⟩
  obtain ⟨x, hx⟩ := all (.inl .zero)
  obtain ⟨z, hz⟩ := all (.inl .star)
  have h₀ := zero_slot (shared _ _ hx).1 (shared _ _ hx).2
  have h₁ := star_slot (shared _ _ hz).1 (shared _ _ hz).2
  subst x z
  exact (by simp : (Sum.inl Row.zero : Out n m) ≠ .inl .star) (uniq .e _ _ hx hz)

theorem partial_upper (K : Type*) [Field K] :
    PartialCost K (fun x => φ (a x)) (fun y => φ (b y)) ((r : ℝ)+1) := by
  have hr : 0 ≤ (r : ℝ) := by exact_mod_cast h.start.trans h.stop
  have ht : 0 ≤ (r : ℝ)+1 := by linarith
  obtain ⟨e, he⟩ := (h.matching_iff _).mpr le_rfl
  refine ⟨ht, fun x y => e y = x, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ h₁ h₂ => e.injective (h₁.trans h₂.symm)
  · exact fun _ _ _ h₁ h₂ => h₁.symm.trans h₂
  · rintro _ y rfl
    exact (g.pair_cost K (h.rangeA _) (h.rangeB _) ht le_rfl).mpr (he y)
  · exact fun x => .inl ⟨e.symm x, e.apply_symm_apply x⟩
  · exact fun y => .inl ⟨e y, rfl⟩

theorem bottleneck (K : Type*) [Field K] :
    dB K (fun x => φ (a x)) (fun y => φ (b y)) = ENNReal.ofReal ((r : ℝ)+1) := by
  unfold dB
  refine le_antisymm (iInf_le_of_le ((r : ℝ)+1) (iInf_le _ (h.partial_upper g K))) ?_
  exact le_iInf fun _ => le_iInf fun ht => ENNReal.ofReal_le_ofReal (h.partial_lower g K ht)

end Sharp

#print axioms free_geometry
#print axioms plane_geometry
#print axioms plane8_geometry
#print axioms Geometry.pair_cost
#print axioms Geometry.no_drop_right
#print axioms Sharp.under_cap
#print axioms Sharp.exact_yes
#print axioms Sharp.exact_no
#print axioms Sharp.bottleneck

end PTG.Coord
