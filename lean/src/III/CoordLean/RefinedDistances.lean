import RankedCells
import MatchingDistance

/-!
# Exact values and distinct endpoints for the two labelled constructions

The standard table uses upper offset 8R+8.  The ranked table uses
offset 8r and works for every r at least 2N, including r=2N.
-/

namespace PTG.Coord

open PTG.Clause
open scoped ENNReal

variable {n m : ℕ} {r l : ℤ}

/-- Interleaving and bottleneck alternatives for a given list of summands. -/
def Values (K : Type*) [Field K] {D X Y : Type}
    (U : X → RectCI.Box D) (V : Y → RectCI.Box D) (P : Prop) (l r : ℤ) : Prop :=
  (P → RectCI.dI K U V = ENNReal.ofReal (l : ℝ)) ∧
  (¬ P → RectCI.dI K U V = ENNReal.ofReal ((r : ℝ)+1)) ∧
  dB K U V = ENNReal.ofReal ((r : ℝ)+1)

theorem Sharp.values {F : Inc n m} {a : Inner n m → Point} {b : Out n m → Point}
    (h : Sharp F a b l r) {D : Type} [Finite D] {φ : Point → RectCI.Box D} (g : Geometry r φ)
    (K : Type*) [Field K] {P : Prop} (he : Satisfiable F ↔ P) :
    Values K (fun x => φ (a x)) (fun y => φ (b y)) P l r :=
  ⟨fun h₁ => h.exact_yes g K (he.mpr h₁),
   fun h₂ => h.exact_no g K (fun h₁ => h₂ (he.mp h₁)), h.bottleneck g K⟩

/-- The original table, now with genuine partial matching costs. -/
theorem ordinary_values (G : Triples n m) (K : Type*) [Field K] :
    let a := inner (ordered G)
    let b := (outer : Out (vars n m) (clauses m) → Point)
    let r := R (vars n m) (clauses m)
    Values K (fun x => RectCI.free4 (a x)) (fun y => RectCI.free4 (b y)) (ThreeSAT G) r r ∧
    Values K (fun x => RectCI.plane r (a x)) (fun y => RectCI.plane r (b y)) (ThreeSAT G) r r := by
  have h := ordinary_sharp (ordered G) (ordered_contiguous G)
  have he := (ordered_sat G).trans (source_sat G)
  exact ⟨h.values (free_geometry _) K he, h.values (plane_geometry (radius_nonneg _ _)) K he⟩

namespace Ranked

variable (cut : ℕ) (F : Inc n m) [∀ c u, Decidable (F c u)]

/-- The actual lower and upper endpoints along one physical axis.
The two choices are made across both lists together. -/
def endpoint (r : ℤ) (k : Fin 2) (e : Event n m ⊕ Event n m) : ℤ :=
  Sum.elim (fun x => value cut F r x (Fin.castAdd 2 k))
    (fun x => 8*r + value cut F r x (Fin.natAdd 2 k)) e

theorem endpoints (hr : 2*(N n m : ℤ) ≤ r) (k : Fin 2) :
    Function.Injective (endpoint cut F r k) ∧
      ∀ e, 0 ≤ endpoint cut F r k e ∧ endpoint cut F r k e < 11*r := by
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (distinct cut F (Fin.castAdd 2 k) hr h)
    · have := value_range cut F (Fin.castAdd 2 k) hr x
      have := value_range cut F (Fin.natAdd 2 k) hr y
      simp only [endpoint, Sum.elim_inl, Sum.elim_inr] at h
      omega
    · have := value_range cut F (Fin.natAdd 2 k) hr x
      have := value_range cut F (Fin.castAdd 2 k) hr y
      simp only [endpoint, Sum.elim_inl, Sum.elim_inr] at h
      omega
    · exact congrArg Sum.inr (distinct cut F (Fin.natAdd 2 k) hr (add_left_cancel h))
  · rintro (e | e)
    · have := value_range cut F (Fin.castAdd 2 k) hr e
      simp only [endpoint, Sum.elim_inl]
      omega
    · have := value_range cut F (Fin.natAdd 2 k) hr e
      simp only [endpoint, Sum.elim_inr]
      omega

theorem endpoint_count (n m : ℕ) :
    Fintype.card (Event n m ⊕ Event n m) = 4 * N n m := by
  rw [Fintype.card_sum, count]
  omega

theorem endpoint_budget (hr : 2*(N n m : ℤ) ≤ r) (hu : r < 4*(N n m : ℤ))
    (k : Fin 2) (e : Event n m ⊕ Event n m) :
    (endpoint cut F r k e).toNat < 2 ^ (Nat.log 2 (N n m) + 7) := by
  have := (endpoints cut F hr k).2 e
  have := Nat.lt_pow_succ_log_self (b := 2) (by decide) (N n m)
  rw [show Nat.log 2 (N n m) + 7 = (Nat.log 2 (N n m)).succ + 6 by omega, pow_add]
  omega

theorem plane8_endpoints (r : ℤ) (k : Fin 2) (e : Event n m) :
    (plane8 r (value cut F r e)).lo k = (endpoint cut F r k (.inl e) : ℝ) ∧
    (plane8 r (value cut F r e)).hi k = (endpoint cut F r k (.inr e) : ℝ) := by
  refine ⟨rfl, ?_⟩
  change 8 * (r : ℝ) + (value cut F r e (Fin.natAdd 2 k) : ℝ) =
    ((8 * r + value cut F r e (Fin.natAdd 2 k) : ℤ) : ℝ)
  simp

theorem common_region (hr : 2*(N n m : ℤ) ≤ r) (e : Event n m) (z : Fin 2 → ℝ)
    (hz : ∀ k, 3*(r : ℝ) ≤ z k ∧ z k < 8*(r : ℝ)) :
    (plane8 r (value cut F r e)).Alive z := by
  constructor
  · intro k
    change (value cut F r e (Fin.castAdd 2 k) : ℝ) ≤ z k
    apply le_trans _ (hz k).1
    exact_mod_cast (value_range cut F (Fin.castAdd 2 k) hr e).2.le
  · intro k _
    change z k < 8*(r : ℝ) + (value cut F r e (Fin.natAdd 2 k) : ℝ)
    have : 0 ≤ (value cut F r e (Fin.natAdd 2 k) : ℝ) :=
      by exact_mod_cast (value_range cut F (Fin.natAdd 2 k) hr e).1
    exact (hz k).2.trans_le (le_add_of_nonneg_right this)

theorem values (hf : Contiguous F) (hr : 2*(N n m : ℤ) ≤ r)
    (K : Type*) [Field K] {P : Prop} (he : Satisfiable F ↔ P) :
    Values K (fun x => RectCI.free4 (a cut F r x)) (fun y => RectCI.free4 (b cut F r y))
      P (r-1) r ∧
    Values K (fun x => plane8 r (a cut F r x)) (fun y => plane8 r (b cut F r y))
      P (r-1) r := by
  have h := sharp cut F hf hr
  have h₁ : 1 ≤ r := by unfold N at hr; omega
  exact ⟨h.values (free_geometry r) K he, h.values (plane8_geometry h₁) K he⟩

/-- Arbitrary triples with all residues separated and with exact distances. -/
theorem triples (G : Triples n m) (hr : 2*(N (vars n m) (clauses m) : ℤ) ≤ r)
    (K : Type*) [Field K] :
    let u := a n (ordered G) r
    let v := b n (ordered G) r
    Values K (fun x => RectCI.free4 (u x)) (fun y => RectCI.free4 (v y)) (ThreeSAT G) (r-1) r ∧
    Values K (fun x => plane8 r (u x)) (fun y => plane8 r (v y)) (ThreeSAT G) (r-1) r :=
  values n (ordered G) (ordered_contiguous G) hr K ((ordered_sat G).trans (source_sat G))

#print axioms endpoints
#print axioms endpoint_count
#print axioms endpoint_budget
#print axioms plane8_endpoints
#print axioms common_region
#print axioms values
#print axioms triples

end Ranked

#print axioms ordinary_values

end PTG.Coord
