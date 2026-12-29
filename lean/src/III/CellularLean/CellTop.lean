import CellGrid
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Option

/-!
# Adjoining a single greatest grade

The finite part of the complex at infinity is the old rectangle at its
maximum. There is one extra vertex at infinity and one extra edge from
the maximum to infinity. Each differential is a fixed ambient linear map.
-/

namespace TensorTDA.Cell

variable {K E : Type*} [Ring K] [AddCommGroup E] [Module K E] {m n : ℕ}

abbrev Grade (m n : ℕ) := WithTop (Grid m n)

def lastGrid (m n : ℕ) : Grade m n := ↑(⊤ : Grid m n)

def clip (y : Grade m n) : Grid m n := y.untopD ⊤

theorem clip_coe (p : Grid m n) : clip (↑p) = p := rfl
theorem clip_top : clip (⊤ : Grade m n) = ⊤ := rfl

theorem coe_le_iff (p : Grid m n) (y : Grade m n) :
    (↑p : Grade m n) ≤ y ↔ p ≤ clip y := by
  cases y using WithTop.recTopCoe
  · simp [clip_top]
  · exact WithTop.coe_le_coe

theorem coe_clip_le (y : Grade m n) : (↑(clip y) : Grade m n) ≤ y :=
  (coe_le_iff _ _).mpr le_rfl

theorem clip_mono : Monotone (clip (m := m) (n := n)) :=
  fun y _ h => (coe_le_iff _ _).mp ((coe_clip_le y).trans h)

theorem coe_clip {y : Grade m n} (hy : y ≤ lastGrid m n) : (↑(clip y) : Grade m n) = y := by
  cases y using WithTop.recTopCoe
  · exact False.elim (WithTop.not_top_le_coe _ hy)
  · rfl

/-- The slot carrying U is zero unless P holds. -/
def slot (P : Prop) (U : Submodule K E) : Submodule K E where
  carrier := {x | x ∈ U ∧ (¬ P → x = 0)}
  add_mem' := fun hx hy => ⟨U.add_mem hx.1 hy.1, fun h => by rw [hx.2 h, hy.2 h, add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun _ => rfl⟩
  smul_mem' := fun c _ hx => ⟨U.smul_mem c hx.1, fun h => by rw [hx.2 h, smul_zero]⟩

theorem slot_mono {P P' : Prop} {U U' : Submodule K E} (hp : P → P') (hU : U ≤ U') :
    slot P U ≤ slot P' U' :=
  fun _ hx => ⟨hU hx.1, fun h => hx.2 (mt hp h)⟩

abbrev Vert (m n : ℕ) (E : Type*) := Table m n E × E
abbrev Edge (m n : ℕ) (E : Type*) := (Table m n E × Table m n E) × E

section Chains

variable (L : Grade m n → Submodule K E) (y : Grade m n)

def inside (p : Grid m n) := L ↑p

def C₀ : Submodule K (Vert m n E) :=
  (box (inside L) (clip y) 0 0).prod (slot (⊤ ≤ y) (L ⊤))

def C₁ : Submodule K (Edge m n E) :=
  (edges (inside L) (clip y)).prod (slot (⊤ ≤ y) (L (lastGrid m n)))

def C₂ : Submodule K (Table m n E) := box (inside L) (clip y) 1 1

variable (K) in
def augment : Vert m n E →ₗ[K] E := (mass K).coprod LinearMap.id

variable (K) in
def d₁ : Edge m n E →ₗ[K] Vert m n E :=
  ((boundary K).coprod (-spike K ⊤)).prod (LinearMap.snd _ _ _)

variable (K) in
def d₂ : Table m n E →ₗ[K] Edge m n E := (square K).prod 0

theorem augment_apply (x : Table m n E) (w : E) : augment K (x,w) = mass K x + w := rfl

theorem d₁_apply (e : Table m n E × Table m n E) (w : E) :
    d₁ K (e,w) = (boundary K e - spike K ⊤ w, w) := by
  rw [sub_eq_add_neg]
  rfl

theorem d₂_apply (x : Table m n E) : d₂ K x = (square K x,0) := rfl

theorem d₁_d₂ (x : Table m n E) : d₁ K (d₂ K x) = 0 := by
  rw [d₂_apply, d₁_apply, boundary_square, map_zero, sub_zero]
  rfl

theorem d₂_injective : Function.Injective (d₂ K (E := E) (m := m) (n := n)) :=
  fun _ _ h => square_injective (congrArg Prod.fst h)

end Chains

section Inclusions

variable {L L' : Grade m n → Submodule K E} {y z : Grade m n}

theorem C₀_mono (hL : ∀ b, L b ≤ L' b) (h : y ≤ z) : C₀ L y ≤ C₀ L' z :=
  by
    have hb := box_mono (L := inside L) (L' := inside L') (r := 0) (s := 0)
      (fun p => hL ↑p) (clip_mono h)
    have ht := slot_mono (P := ⊤ ≤ y) (P' := ⊤ ≤ z) (fun e => e.trans h) (hL ⊤)
    intro x hx
    exact ⟨hb hx.1, ht hx.2⟩

theorem C₁_mono (hL : ∀ b, L b ≤ L' b) (h : y ≤ z) : C₁ L y ≤ C₁ L' z :=
  by
    have hb (r s : ℕ) := box_mono (L := inside L) (L' := inside L') (r := r) (s := s)
      (fun p => hL ↑p) (clip_mono h)
    have ht := slot_mono (P := ⊤ ≤ y) (P' := ⊤ ≤ z) (fun e => e.trans h) (hL (lastGrid m n))
    intro x hx
    exact ⟨⟨hb 1 0 hx.1.1, hb 0 1 hx.1.2⟩, ht hx.2⟩

theorem C₂_mono (hL : ∀ b, L b ≤ L' b) (h : y ≤ z) : C₂ L y ≤ C₂ L' z :=
  box_mono (fun p => hL ↑p) (clip_mono h)

theorem inside_mono (hL : Monotone L) : Monotone (inside L) := hL.comp WithTop.coe_mono

theorem spike_last_mem {w : E} (hw : w ∈ slot (⊤ ≤ y) (L (lastGrid m n))) :
    spike K ⊤ w ∈ box (inside L) (clip y) 0 0 := by
  by_cases h : ⊤ ≤ y
  · rw [top_le_iff.mp h, clip_top]
    exact spike_mem (L := inside L) hw.1
  · rw [hw.2 h, map_zero]
    exact Submodule.zero_mem _

theorem augment_mem (hL : Monotone L) {x : Vert m n E} (hx : x ∈ C₀ L y) :
    augment K x ∈ L y := by
  obtain ⟨x, w⟩ := x
  rw [augment_apply]
  refine (L y).add_mem (hL (coe_clip_le y) (mass_mem (inside_mono hL) hx.1)) ?_
  by_cases h : ⊤ ≤ y
  · exact hL h hx.2.1
  · have hw : w = 0 := hx.2.2 h
    rw [hw]
    exact Submodule.zero_mem _

theorem d₁_mem (hL : Monotone L) {x : Edge m n E} (hx : x ∈ C₁ L y) :
    d₁ K x ∈ C₀ L y := by
  obtain ⟨x,w⟩ := x
  rw [d₁_apply]
  exact ⟨Submodule.sub_mem _ (boundary_mem (inside_mono hL) hx.1) (spike_last_mem hx.2),
    slot_mono id (hL le_top) hx.2⟩

theorem d₂_mem (hL : Monotone L) {x : Table m n E} (hx : x ∈ C₂ L y) :
    d₂ K x ∈ C₁ L y :=
  ⟨square_mem (inside_mono hL) hx, Submodule.zero_mem _⟩

end Inclusions

section Exactness

variable {L : Grade m n → Submodule K E} {y : Grade m n}

theorem onto {w : E} (hw : w ∈ L y) : ∃ x ∈ C₀ L y, augment K x = w := by
  cases y using WithTop.recTopCoe with
  | top =>
    exact ⟨(0,w), ⟨Submodule.zero_mem _, hw, fun h => False.elim (h le_rfl)⟩,
      by rw [augment_apply, map_zero, zero_add]⟩
  | coe p =>
    exact ⟨(spike K p w,0), ⟨spike_mem (L := inside L) hw, Submodule.zero_mem _⟩,
      by rw [augment_apply, mass_spike, add_zero]⟩

theorem exact₀ (hL : Monotone L) {x : Vert m n E} (hx : x ∈ C₀ L y) :
    augment K x = 0 ↔ ∃ e ∈ C₁ L y, d₁ K e = x := by
  constructor
  · obtain ⟨x,w⟩ := x
    rw [augment_apply]
    intro h
    have hw : w ∈ slot (⊤ ≤ y) (L (lastGrid m n)) := by
      refine ⟨?_, hx.2.2⟩
      rw [eq_neg_of_add_eq_zero_right h]
      exact Submodule.neg_mem _ (hL (WithTop.coe_le_coe.mpr le_top)
        (mass_mem (inside_mono hL) hx.1))
    have hx' : x + spike K (⊤ : Grid m n) w ∈ box (inside L) (clip y) 0 0 :=
      Submodule.add_mem _ hx.1 (spike_last_mem hw)
    have h0 : mass K (x + spike K ⊤ w) = 0 := by rw [map_add, mass_spike, h]
    obtain ⟨e,he,hb⟩ := (rectangle_exact₀ (inside_mono hL) hx').mp h0
    exact ⟨(e,w), ⟨he, hw⟩, by rw [d₁_apply, hb, add_sub_cancel_right]⟩
  · rintro ⟨⟨e,w⟩, he, rfl⟩
    have hb : boundary K e ∈ box (inside L) (clip y) 0 0 :=
      boundary_mem (inside_mono hL) he.1
    have h0 := (rectangle_exact₀ (inside_mono hL) hb).mpr ⟨e, he.1, rfl⟩
    rw [d₁_apply, augment_apply, map_sub, h0, mass_spike, sub_add_cancel]

theorem exact₁ (hL : Monotone L) {x : Edge m n E} (hx : x ∈ C₁ L y) :
    d₁ K x = 0 ↔ ∃ w ∈ C₂ L y, d₂ K w = x := by
  constructor
  · obtain ⟨e,w⟩ := x
    rw [d₁_apply]
    intro h
    have hw : w = 0 := congrArg Prod.snd h
    subst w
    rw [map_zero, sub_zero] at h
    have he : e ∈ edges (inside L) (clip y) := hx.1
    obtain ⟨z,hz,hz'⟩ := (rectangle_exact₁ (inside_mono hL) he).mp (congrArg Prod.fst h)
    exact ⟨z,hz,by rw [d₂_apply, hz']⟩
  · rintro ⟨w, _, rfl⟩
    exact d₁_d₂ w

variable (y) (hL : Monotone L)

def A (hL : Monotone L) : C₀ L y →ₗ[K] L y :=
  (augment K).restrict (fun _ => augment_mem hL)

def D₁ (hL : Monotone L) : C₁ L y →ₗ[K] C₀ L y :=
  (d₁ K).restrict (fun _ => d₁_mem hL)

def D₂ (hL : Monotone L) : C₂ L y →ₗ[K] C₁ L y :=
  (d₂ K).restrict (fun _ => d₂_mem hL)

/-- Every fibre is exact, including an arbitrary finite down-rectangle
and the distinct extra terminal fibre. No finite-rank assumption is used. -/
theorem cellular_exact (hL : Monotone L) :
    Function.Injective (D₂ y hL) ∧ Function.Exact (D₂ y hL) (D₁ y hL) ∧
    Function.Exact (D₁ y hL) (A y hL) ∧ Function.Surjective (A y hL) := by
  refine ⟨fun _ _ h => Subtype.ext (d₂_injective (congrArg Subtype.val h)), ?_, ?_, ?_⟩
  · intro x
    rw [← Subtype.val_inj]
    change d₁ K x.val = 0 ↔ _
    rw [exact₁ hL x.property]
    exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩, Subtype.ext h⟩,
      fun ⟨w,h⟩ => ⟨w,w.property, congrArg Subtype.val h⟩⟩
  · intro x
    rw [← Subtype.val_inj]
    change augment K x.val = 0 ↔ _
    rw [exact₀ hL x.property]
    exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩, Subtype.ext h⟩,
      fun ⟨w,h⟩ => ⟨w,w.property, congrArg Subtype.val h⟩⟩
  · intro w
    obtain ⟨v,hv,h⟩ := onto w.property
    exact ⟨⟨v,hv⟩, Subtype.ext h⟩

end Exactness

#print axioms coe_le_iff
#print axioms coe_clip
#print axioms d₁_d₂
#print axioms d₂_injective
#print axioms C₀_mono
#print axioms C₁_mono
#print axioms C₂_mono
#print axioms augment_mem
#print axioms d₁_mem
#print axioms d₂_mem
#print axioms onto
#print axioms exact₀
#print axioms exact₁
#print axioms cellular_exact

end TensorTDA.Cell
