import TDA.Persistence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Planar realization of a finite directed graph

Section 5 of *No uniform weakening for constrained invertibility*. The construction
retains arbitrary real translation scales, including both endpoints of the cutoff.
All finite directed distances are bounded by the number of vertices minus one.
-/

namespace TDA
namespace Planar

noncomputable section
open scoped Classical

variable {S : Type}

/-- Cut a walk after its first m edges. -/
private theorem split_walk {R : S → S → Prop} {s v : S} {n : ℕ} (p : Steps R n s v)
    (m : ℕ) (hm : m ≤ n) : ∃ w, Steps R m s w ∧ Steps R (n - m) w v := by
  induction m generalizing n s with
  | zero => exact ⟨s, .nil s, by simpa using p⟩
  | succ m ih =>
    cases p with
    | nil => omega
    | cons e q =>
      obtain ⟨w, p₁, p₂⟩ := ih q (Nat.le_of_succ_le_succ hm)
      exact ⟨w, .cons e p₁, by simpa only [Nat.succ_sub_succ_eq_sub] using p₂⟩

variable [Fintype S] (R : S → S → Prop) (c : ℕ)

/-- Repeated vertices would splice two subwalks into a shorter walk. -/
theorem shortest_lt_card {s v : S} {n : ℕ} (p : Steps R n s v)
    (hmin : ∀ m, Steps R m s v → n ≤ m) : n < Fintype.card S := by
  choose f head tail using fun i : Fin (n+1) => split_walk p i.val (by omega)
  have hinj : Function.Injective f := by
    intro i j h
    have t₁ := tail i
    have t₂ := tail j
    rw [h] at t₁
    rw [← h] at t₂
    have h₁ := hmin _ ((head j).append t₁)
    have h₂ := hmin _ ((head i).append t₂)
    apply Fin.ext
    omega
  have := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at this
  omega

/-- Finite directed distance, with a common value Δ assigned only to unreachable pairs. -/
def delta (s v : S) : ℕ :=
  if h : ∃ n, Steps R n s v then Nat.find h else c + Fintype.card S

/-- All assigned distances are at most the common bound `Δ = c + |S|`. -/
theorem delta_le_bound (s v : S) : delta R c s v ≤ c + Fintype.card S := by
  unfold delta
  split
  next h =>
    have hlt := shortest_lt_card R (Nat.find_spec h) (fun _ p => Nat.find_min' h p)
    omega
  next => exact le_rfl

/-- An assigned distance below `Δ` is realized by a directed walk of that length. -/
theorem delta_steps (s v : S) (h : delta R c s v < c + Fintype.card S) :
    Steps R (delta R c s v) s v := by
  by_cases hst : ∃ n, Steps R n s v
  · rw [delta, dif_pos hst]
    exact Nat.find_spec hst
  · rw [delta, dif_neg hst] at h
    omega

/-- The assigned distance is at most the length of any directed walk with these endpoints. -/
theorem delta_le {s v : S} {n : ℕ} (p : Steps R n s v) : delta R c s v ≤ n := by
  have h : ∃ m, Steps R m s v := ⟨n, p⟩
  rw [delta, dif_pos h]
  exact Nat.find_min' h p

/-- The empty walk gives distance zero from a vertex to itself. -/
@[simp] theorem delta_self (s : S) : delta R c s s = 0 :=
  Nat.eq_zero_of_le_zero (delta_le R c (.nil s))

/-- Appending an `n`-edge walk increases the assigned distance by at most `n`. -/
theorem delta_append {v w : S} {n : ℕ} (s : S) (p : Steps R n v w) :
    delta R c s w ≤ delta R c s v + n := by
  by_cases h : delta R c s v < c + Fintype.card S
  · exact delta_le R c ((delta_steps R c s v h).append p)
  · have := delta_le_bound R c s w
    omega

/-- The separation of consecutive centers exceeds Δ + c. -/
def gap (S : Type) [Fintype S] (c : ℕ) : ℝ :=
  ((c + Fintype.card S : ℕ) : ℝ) + (c : ℝ) + 1

/-- The position of a vertex in a fixed enumeration starting at one. -/
def index (s : S) : ℕ := (Fintype.equivFin S s).val + 1

/-- The first coordinate of the center on the line `y = -x` assigned to vertex `s`. -/
def center (s : S) : ℝ := (index s : ℝ) * gap S c

/-- Increasing the vertex index increases the first coordinate by at least one gap. -/
theorem center_step {r s : S} (h : index r < index s) :
    center c r + gap S c ≤ center c s := by
  have hi : (index r : ℝ) + 1 ≤ (index s : ℝ) := by exact_mod_cast h
  have hg : 0 ≤ gap S c := by
    unfold gap
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  simpa only [center, add_mul, one_mul] using mul_le_mul_of_nonneg_right hi hg

/-- The s-th generator of U_v. -/
def generator (v s : S) : Plane :=
  (center c s + (delta R c s v : ℝ), -center c s + (delta R c s v : ℝ))

/-- In the cutoff range only the same generator index can cover a translated point. -/
theorem same_index {v w r s : S} {t : ℝ} (ht : t ≤ (c : ℝ))
    (h : generator R c w r ≤ shift (generator R c v s) t) : r = s := by
  have hd : (delta R c s v : ℝ) ≤ ((c + Fintype.card S : ℕ) : ℝ) := by
    exact_mod_cast delta_le_bound R c s v
  have hsep : (delta R c s v : ℝ) + t < gap S c := by
    unfold gap
    linarith only [hd, ht]
  have hw := Nat.cast_nonneg (α := ℝ) (delta R c r w)
  rcases lt_trichotomy (index r) (index s) with hrs | hrs | hrs
  · have h₂ := h.2
    simp only [generator, shift] at h₂
    linarith only [center_step c hrs, hsep, hw, h₂]
  · apply (Fintype.equivFin S).injective
    exact Fin.ext (Nat.succ.inj hrs)
  · have h₁ := h.1
    simp only [generator, shift] at h₁
    linarith only [center_step c hrs, hsep, hw, h₁]

/-- For a common index, comparison after a shift reduces to a scalar distance inequality. -/
theorem generator_le_shift_iff {v w s : S} {t : ℝ} :
    generator R c w s ≤ shift (generator R c v s) t ↔
      (delta R c s w : ℝ) ≤ (delta R c s v : ℝ) + t := by
  constructor
  · intro h
    have h₁ := h.1
    simp only [generator, shift] at h₁
    linarith only [h₁]
  · intro h
    constructor <;> simp only [generator, shift] <;> linarith only [h]

/-- The union of closed upper quadrants from all graph vertices. -/
def upset (v : S) : Upset where
  carrier := {p | ∃ s, generator R c v s ≤ p}
  upper := by
    rintro _ _ hp ⟨s, hs⟩
    exact ⟨s, hs.trans hp⟩
  nonempty := ⟨generator R c v v, v, le_rfl⟩

/-- One generator per graph vertex suffices to generate the upset of `v`. -/
theorem generated (v : S) : GeneratedBy (upset R c v) (generator R c v) := fun _ => Iff.rfl

/-- The generator indexed by `s` belongs to the upset of `v`. -/
theorem generator_mem (v s : S) : generator R c v s ∈ upset R c v :=
  (generated R c v _).mpr ⟨s, le_rfl⟩

/-- The generators form an antichain, indexed without repetitions. -/
theorem generator_le_iff (v r s : S) :
    generator R c v r ≤ generator R c v s ↔ r = s := by
  constructor
  · intro h
    exact same_index R c (Nat.cast_nonneg c) (by simpa only [shift_zero] using h)
  · rintro rfl
    exact le_rfl

/-- The displayed generators are exactly the minimal grades of the upset. -/
theorem minimal_iff (v : S) (p : Plane) :
    Minimal (fun q => q ∈ upset R c v) p ↔ ∃ s, p = generator R c v s := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (generated R c v p).mp h.1
    exact ⟨s, le_antisymm (h.2 (generator_mem R c v s) hs) hs⟩
  · rintro ⟨s, rfl⟩
    refine ⟨generator_mem R c v s, ?_⟩
    intro q hq h
    obtain ⟨r, hr⟩ := (generated R c v q).mp hq
    have hrs := (generator_le_iff R c v r s).mp (hr.trans h)
    exact hrs ▸ hr

/-- The generator map identifies the graph vertices with the minimal grades of the upset of `v`. -/
def minimalEquiv (v : S) : S ≃ {p : Plane // Minimal (fun q => q ∈ upset R c v) p} :=
  Equiv.ofBijective
    (fun s => ⟨generator R c v s, (minimal_iff R c v _).mpr ⟨s, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact (generator_le_iff R c v i j).mp (le_of_eq (congrArg Subtype.val h))
      · rintro ⟨p, hp⟩
        obtain ⟨s, hs⟩ := (minimal_iff R c v p).mp hp
        exact ⟨s, Subtype.ext hs.symm⟩)

/-- Coordinatewise inequalities on distances suffice at any translation scale. -/
theorem covers_of_delta {v w : S} {t : ℝ}
    (h : ∀ s, (delta R c s w : ℝ) ≤ (delta R c s v : ℝ) + t) :
    Covers (upset R c v) (upset R c w) t := by
  intro p hp
  obtain ⟨s, hs⟩ := (generated R c v p).mp hp
  exact (generated R c w _).mpr
    ⟨s, ((generator_le_shift_iff R c).mpr (h s)).trans (shift_mono hs t)⟩

/-- Through the cutoff, shifted inclusion is equivalent to the distance inequality for every
source. -/
theorem covers_iff_delta {v w : S} {t : ℝ} (ht : t ≤ (c : ℝ)) :
    Covers (upset R c v) (upset R c w) t ↔
      ∀ s, (delta R c s w : ℝ) ≤ (delta R c s v : ℝ) + t := by
  refine ⟨?_, covers_of_delta R c⟩
  intro h s
  obtain ⟨r, hr⟩ := (generated R c w _).mp (h _ (generator_mem R c v s))
  have hrs := same_index R c ht hr
  subst r
  exact (generator_le_shift_iff R c).mp hr

/-- A path translates the whole source upset into the target upset. -/
theorem covers_of_steps {v w : S} {n : ℕ} {t : ℝ} (hnt : (n : ℝ) ≤ t)
    (p : Steps R n v w) : Covers (upset R c v) (upset R c w) t := by
  apply covers_of_delta
  intro s
  have h : (delta R c s w : ℝ) ≤ (delta R c s v : ℝ) + (n : ℝ) := by
    exact_mod_cast delta_append R c s p
  exact h.trans (add_le_add_right hnt _)

/-- For translations through c the reverse implication holds, even at equality. -/
theorem covers_iff_steps (v w : S) (t : ℝ) (ht : t ≤ (c : ℝ)) :
    Covers (upset R c v) (upset R c w) t ↔
      ∃ n : ℕ, (n : ℝ) ≤ t ∧ Steps R n v w := by
  constructor
  · intro h
    have hv := (covers_iff_delta R c ht).mp h v
    simp only [delta_self, Nat.cast_zero, zero_add] at hv
    refine ⟨delta R c v w, hv, delta_steps R c v w ?_⟩
    have hdc : delta R c v w ≤ c := by exact_mod_cast hv.trans ht
    have := Fintype.card_pos_iff.mpr (show Nonempty S from ⟨v⟩)
    omega
  · rintro ⟨n, hn, p⟩
    exact covers_of_steps R c hn p

/-- At zero scale no distinct vertex supports are comparable by inclusion. -/
@[simp] theorem covers_zero_iff (v w : S) :
    Covers (upset R c v) (upset R c w) 0 ↔ v = w := by
  constructor
  · intro h
    obtain ⟨n, hn, p⟩ := (covers_iff_steps R c v w 0 (Nat.cast_nonneg _)).mp h
    have hz : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    subst n
    cases p
    rfl
  · rintro rfl
    exact Covers.self _ le_rfl

/-- Distinct vertices yield distinct planar upsets. -/
theorem upset_injective : Function.Injective (upset R c) := by
  intro v w h
  apply (covers_zero_iff R c v w).mp
  rw [h]
  exact Covers.self _ le_rfl

/-- All pairs are covered at the finite scale Δ. -/
theorem covers_bound (v w : S) :
    Covers (upset R c v) (upset R c w) ((c + Fintype.card S : ℕ) : ℝ) := by
  apply covers_of_delta
  intro s
  have h : (delta R c s w : ℝ) ≤ ((c + Fintype.card S : ℕ) : ℝ) := by
    exact_mod_cast delta_le_bound R c s w
  exact h.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end
end Planar

/-- Every finite directed graph admits a planar upset realization up to c,
with a common finite ceiling for all ordered pairs. -/
theorem planar_realization {S : Type} [Fintype S] (R : S → S → Prop) (c : ℕ) :
    ∃ U : S → Upset, (∀ v, ∃ g : S → Plane, GeneratedBy (U v) g) ∧
      (∀ v w (t : ℝ), 0 ≤ t → t ≤ (c : ℝ) →
        (Covers (U v) (U w) t ↔ ∃ n : ℕ, (n : ℝ) ≤ t ∧ Steps R n v w)) ∧
      (∀ v w, Covers (U v) (U w) ((c + Fintype.card S : ℕ) : ℝ)) :=
  ⟨Planar.upset R c, fun v => ⟨_, Planar.generated R c v⟩,
    fun v w t _ ht => Planar.covers_iff_steps R c v w t ht, Planar.covers_bound R c⟩

end TDA
