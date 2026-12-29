import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Projection and pruning of two finite bars

Real parameter, arbitrary field. The long slot is false, the short slot true.
The ambient linear space is k². Active coordinates give the actual fibres,
and arrows act by projecting a source vector to the live target coordinates.

The inequalities below on support sets are proved in Lean. In particular
we do not postulate the five-row pruning table or the interleaving criterion.
-/
noncomputable section
open scoped Classical
namespace TensorTDA.TwoBars

universe u
abbrev Bars := Bool → ℝ → Prop
def Valid (l : ℝ) : Prop := 1 ≤ l ∧ l ≤ 2

def birth : Bool → ℝ
  | false => 0
  | true => 4

def death (l : ℝ) : Bool → ℝ
  | false => 16
  | true => 4 + l

def X (l : ℝ) : Bars := fun i p => birth i ≤ p ∧ p < death l i

def ConvexBars (Y : Bars) : Prop :=
  ∀ (i : Bool) (p q r : ℝ), p ≤ q → q ≤ r → Y i p → Y i r → Y i q

theorem convex_X (l : ℝ) : ConvexBars (X l) :=
  fun _ _ _ _ h h' a b => ⟨le_trans a.1 h, lt_of_le_of_lt h' b.2⟩

def delay (b : ℝ) (Y : Bars) : Bars := fun i p => Y i (p-b)

theorem convex_delay {Y : Bars} (h : ConvexBars Y) (b : ℝ) : ConvexBars (delay b Y) :=
  fun i p q r ha hb => h i (p-b) (q-b) (r-b) (sub_le_sub_right ha b) (sub_le_sub_right hb b)

/-- Exact condition for a matrix entry of a degree-h comparison to occur
at a fixed grade p. Its interpretation is proved below. -/
def Edge (l h p : ℝ) (i j : Bool) : Prop :=
  X l i p ∧ X l j (p+h) ∧ birth j ≤ birth i + h ∧ death l j ≤ death l i + h

def U (l h : ℝ) : Bars
  | false, p => 0 ≤ p ∧ p < 16 ∧ (h < 4 ∨ 4 + l ≤ p + h)
  | true, p => 4 ≤ p ∧ p < 4 + l

/-- A candidate for the unshifted pruning quotient at shift h=2t.
The middle inequalities record the two off-diagonal effects. -/
def C (l h : ℝ) : Bars
  | false, p => 0 ≤ p ∧ p + h < 16 ∧ (h < 4 ∨ 4 + l ≤ p + h) ∧ (h < 12 - l ∨ p < 4)
  | true, p => 4 ≤ p ∧ p + h < 4 + l

def K (l h : ℝ) : Bars := fun i p => U l h i p ∧ ¬ C l h i p

section Support
variable {l m h p q : ℝ} {i j : Bool}

theorem upper_live (hx : U l h i p) : X l i p := by
  cases i
  · exact ⟨hx.1,hx.2.1⟩
  · exact hx

theorem core_upper (hh : 0 ≤ h) (hx : C l h i p) : U l h i p := by
  cases i
  · exact ⟨hx.1, by linarith [hx.2.1],hx.2.2.1⟩
  · exact ⟨hx.1, by linarith [hx.2]⟩

theorem core_future (hh : 0 ≤ h) (hx : C l h i p) : X l i (p+h) := by
  cases i
  · exact ⟨by simp only [birth]; linarith [hx.1],hx.2.1⟩
  · exact ⟨by simp only [birth]; linarith [hx.1],hx.2⟩

theorem upper_arrow (hpq : p ≤ q) (hx : U l h i p) (hy : X l i q) : U l h i q := by
  cases i
  · exact ⟨hy.1,hy.2,hx.2.2.imp_right fun h' => le_trans h' (add_le_add_left hpq h)⟩
  · exact hy

theorem core_prefix (hpq : p ≤ q) (hx : U l h i p) (hy : C l h i q) : C l h i p := by
  cases i
  · exact ⟨hx.1,by linarith [hy.2.1],hx.2.2,hy.2.2.2.imp_right (lt_of_le_of_lt hpq)⟩
  · exact ⟨hx.1,by linarith [hy.2]⟩

theorem lower_arrow (hpq : p ≤ q) (hx : K l h i p) (hy : X l i q) : K l h i q :=
  ⟨upper_arrow hpq hx.1 hy, fun hq => hx.2 (core_prefix hpq hx.1 hq)⟩

theorem convex_C (l h : ℝ) : ConvexBars (C l h) := by
  intro i p q r hf hg a b
  cases i
  · refine ⟨by linarith [a.1], by linarith [b.2.1],?_,?_⟩
    · exact a.2.2.1.imp_right fun h' => by linarith
    · exact b.2.2.2.imp_right (lt_of_le_of_lt hg)
  · exact ⟨by linarith [a.1], by linarith [b.2]⟩

/-- One deletion round already gives the largest admissible set of slots. -/
theorem first_upper (hl : Valid l) (_hh : 0 ≤ h) :
    U l h i p ↔ X l i p ∧ ∀ j, Edge l h p i j → X l j p := by
  have h2 := hl.2
  constructor
  · intro hx
    refine ⟨upper_live hx,?_⟩
    intro j e
    cases i <;> cases j
    · exact upper_live hx
    · have h4 : 4 ≤ 0 + h := e.2.2.1
      have hp : p+h < 4+l := e.2.1.2
      rcases hx.2.2 with hlt | hle <;> exfalso <;> linarith
    · have hx1 : 4 ≤ p := hx.1
      have hx2 : p < 4+l := hx.2
      simp only [X,birth,death]
      constructor <;> linarith
    · exact upper_live hx
  · rintro ⟨hx,he⟩
    cases i
    · have hp : 0 ≤ p := hx.1
      refine ⟨hx.1,hx.2,?_⟩
      by_cases hh4 : h < 4
      · exact Or.inl hh4
      right
      by_contra! hc
      have e : Edge l h p false true :=
        ⟨hx, ⟨by change (4:ℝ) ≤ p+h; linarith,hc⟩,by simp [birth]; linarith,
          by simp [death]; linarith⟩
      have hx' : 4 ≤ p := (he true e).1
      linarith
    · exact hx

theorem upper_forward (hl : Valid l) (hh : 0 ≤ h)
    (hx : U l h i p) (e : Edge l h p i j) : U l h j p := by
  have live := ((first_upper hl hh).mp hx).2 j e
  cases j
  · cases i
    · exact hx
    · have hp : 4 ≤ p := hx.1
      have hd : 16 ≤ 4+l+h := e.2.2.2
      exact ⟨live.1,live.2,Or.inr (by linarith [hl.2])⟩
  · exact live

theorem kernel_step (hl : Valid l) (hh : 0 ≤ h) (hx : K l h i p)
    (e : Edge l h p i j) : K l h j p := by
  refine ⟨upper_forward hl hh hx.1 e,?_⟩
  intro hc
  cases i <;> cases j
  · exact hx.2 hc
  · have hp : 4 ≤ p := hc.1
    have hb : 4 ≤ 0+h := e.2.2.1
    have he : p+h < 4+l := e.2.1.2
    linarith [hl.2]
  · have hp : 4 ≤ p := hx.1.1
    have hb : 16 ≤ 4+l+h := e.2.2.2
    rcases hc.2.2.2 with h0 | h1 <;> linarith
  · exact hx.2 hc

/-- At most two closure rounds for the lower part of the pruning pair. -/
theorem lower_two_rounds (hl : Valid l) (hh : 0 ≤ h) :
    K l h i p ↔ U l h i p ∧ (¬ X l i (p+h) ∨
      ∃ j, U l h j p ∧ ¬ X l j (p+h) ∧ Edge l h p j i) := by
  constructor
  · rintro ⟨hu,hc⟩
    refine ⟨hu,?_⟩
    by_cases hv : X l i (p+h)
    · right
      cases i
      · have hx : 12-l ≤ h ∧ 4 ≤ p := by
          have hf : ¬(h < 12-l ∨ p < 4) := fun h0 => hc ⟨hu.1,hv.2,hu.2.2,h0⟩
          simpa only [not_or,not_lt] using hf
        have hd : p+h < 16 := hv.2
        have hy : U l h true p := ⟨hx.2,by linarith [hx.1]⟩
        refine ⟨true,hy,?_,upper_live hy,hv,?_,?_⟩
        · intro h'
          have h'' : p+h < 4+l := h'.2
          linarith [hx.1,hx.2,hl.2]
        · simp [birth]; linarith
        · simp [death]; linarith [hx.1]
      · exact False.elim (hc ⟨hu.1,hv.2⟩)
    · exact Or.inl hv
  · rintro ⟨hu,h0|⟨j,hj,hd,e⟩⟩
    · exact ⟨hu,fun hc => h0 (core_future hh hc)⟩
    · exact kernel_step hl hh ⟨hj,fun hc => hd (core_future hh hc)⟩ e

/-- Support checks for the first off-diagonal morphism. -/
theorem long_to_short (hl : Valid l) :
    (∃ p, Edge l h p false true) ↔ 4 ≤ h ∧ h < 4+l := by
  simp only [Edge,X,birth,death]
  constructor
  · rintro ⟨p,⟨a,b⟩,⟨c,d⟩,e,f⟩
    constructor <;> linarith
  · rintro ⟨u,v⟩
    exact ⟨0,⟨le_rfl,by norm_num⟩,⟨by linarith,by linarith⟩,
      by linarith,by linarith [hl.2]⟩

theorem short_to_long (hh : 0 ≤ h) :
    (∃ p, Edge l h p true false) ↔ 12-l ≤ h ∧ h < 12 := by
  simp only [Edge,X,birth,death]
  constructor
  · rintro ⟨p,⟨a,b⟩,⟨c,d⟩,e,f⟩
    constructor <;> linarith
  · rintro ⟨u,v⟩
    exact ⟨4,⟨le_rfl,by linarith⟩,⟨by linarith only [hh],by linarith⟩,
      by linarith,by linarith⟩

end Support


/-- Row-by-row form with the death in each row excluded. -/
def Table (l h : ℝ) : Bars :=
  if h < 4 then fun i p => birth i ≤ p ∧ p < death l i - h
  else if h < 4+l then fun i p => i = false ∧ 4+l-h ≤ p ∧ p < 16-h
  else if h < 12-l then fun i p => i = false ∧ 0 ≤ p ∧ p < 16-h
  else if h < 12 then fun i p => i = false ∧ 0 ≤ p ∧ p < 4
  else fun i p => i = false ∧ 0 ≤ p ∧ p < 16-h

theorem five_rows {l h : ℝ} (hl : Valid l) (_hh : 0 ≤ h) : C l h = Table l h := by
  have h2 := hl.2
  funext i p
  apply propext
  unfold Table
  split
  · cases i <;> simp only [C,birth,death] <;> constructor
    · exact fun a => ⟨a.1,by linarith [a.2.1]⟩
    · exact fun a => ⟨a.1,by linarith [a.2],Or.inl (by assumption),Or.inl (by linarith)⟩
    · exact fun a => ⟨a.1,by linarith [a.2]⟩
    · exact fun a => ⟨a.1,by linarith [a.2]⟩
  split_ifs <;> cases i <;> simp [C] <;> grind


section Fibres

/-- Coordinates are indexed by the two labelled bars. -/
abbrev V (k : Type u) := Bool → k
variable (k : Type u) [Field k]

def e (i : Bool) : V k := Pi.single i 1

def fibre (Y : Bars) (p : ℝ) : Submodule k (V k) where
  carrier := {x | ∀ i, ¬ Y i p → x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y a b i h
    simp [a i h, b i h]
  smul_mem' := by
    intro a x h i hi
    simp [h i hi]

def cut (Y : Bars) (p : ℝ) : V k →ₗ[k] V k where
  toFun x i := if Y i p then x i else 0
  map_add' := by intro x y; ext i; split_ifs <;> simp_all
  map_smul' := by intro a x; ext i; split_ifs <;> simp_all

def cell (i j : Bool) : V k →ₗ[k] V k where
  toFun x := x i • e k j
  map_add' := by intro x y; simp [add_smul]
  map_smul' := by intro a x; simp [mul_smul]

variable {k} {Y Z : Bars} {i j : Bool} {p q r : ℝ} {x : V k}

theorem at_e (i j : Bool) : e k i j = if j = i then (1:k) else 0 :=
  Pi.single_apply i 1 j

@[simp] theorem e_self (i : Bool) : e k i i = (1:k) := by simp [at_e]

theorem coeff_mem (hx : x ∈ fibre k Y p) (hn : x i ≠ 0) : Y i p :=
  of_not_not (fun h => hn (hx i h))

theorem e_mem (k : Type u) [Field k] (hy : Y i p) : e k i ∈ fibre k Y p := by
  intro j hj
  have hne : j ≠ i := by rintro rfl; contradiction
  exact (at_e i j).trans (if_neg hne)

theorem cut_coord (Y : Bars) (p : ℝ) (x : V k) (i : Bool) :
    cut k Y p x i = if Y i p then x i else 0 := rfl

theorem cut_on (h : Y i p) (x : V k) : cut k Y p x i = x i := by
  rw [cut_coord,if_pos h]

theorem cut_off (h : ¬ Y i p) (x : V k) : cut k Y p x i = 0 := by
  rw [cut_coord,if_neg h]

theorem cut_mem (Y : Bars) (p : ℝ) (x : V k) : cut k Y p x ∈ fibre k Y p :=
  fun _ h => cut_off h x

theorem cut_fix (hx : x ∈ fibre k Y p) : cut k Y p x = x := by
  ext i
  by_cases h : Y i p
  · exact cut_on h x
  · exact (cut_off h x).trans (hx i h).symm

theorem cut_kills (k : Type u) [Field k] (h : ¬ Y i p) : cut k Y p (e k i) = 0 := by
  ext j
  by_cases he : j = i
  · subst j; exact cut_off h _
  · simp [cut_coord, at_e, he]

theorem cut_comp (hY : ConvexBars Y) (hpq : p ≤ q) (hqr : q ≤ r)
    (hx : x ∈ fibre k Y p) :
    cut k Y r (cut k Y q x) = cut k Y r x := by
  ext i
  by_cases hr : Y i r
  · rw [cut_on hr, cut_on hr]
    by_cases hp : Y i p
    · exact cut_on (hY i p q r hpq hqr hp hr) _
    · simp [cut_coord,hx i hp]
  · rw [cut_off hr,cut_off hr]

theorem by_basis {D : Submodule k (V k)} (hx : x ∈ fibre k Y p)
    (he : ∀ i, Y i p → e k i ∈ D) : x ∈ D := by
  have bit (i : Bool) : x i • e k i ∈ D := by
    by_cases hi : Y i p
    · exact D.smul_mem _ (he i hi)
    · rw [hx i hi,zero_smul]; exact D.zero_mem
  have sum : x false • e k false + x true • e k true = x := by
    ext i; cases i <;> simp [at_e]
  exact sum ▸ D.add_mem (bit false) (bit true)

theorem basis_sum (x : V k) : x false • e k false + x true • e k true = x := by
  ext i; cases i <;> simp [at_e]

end Fibres

/-- Linear maps at real grades. On the unused complementary directions
the ambient extensions are immaterial. Every linear map on a fibre extends
by precomposing with the coordinate projection. -/
structure Comparison (k : Type u) [Field k] (Y Z : Bars) (h : ℝ) where
  app : ℝ → V k →ₗ[k] V k
  active : ∀ {p x}, x ∈ fibre k Y p → app p x ∈ fibre k Z (p+h)
  natural : ∀ {p q x}, p ≤ q → x ∈ fibre k Y p →
    app q (cut k Y q x) = cut k Z (q+h) (app p x)

section Entry

variable {k : Type u} [Field k] {l h p q : ℝ} {i j : Bool}

def unitArrow (k : Type u) [Field k] (e0 : Edge l h p i j) :
    Comparison k (X l) (X l) h where
  app a := (cut k (X l) (a+h)).comp (cell k i j)
  active := fun _ => cut_mem _ _ _
  natural := by
    intro a b x hab hx
    simp only [LinearMap.comp_apply]
    ext u
    by_cases hu : u = j
    · subst u
      by_cases hv : X l j (b+h)
      · rw [cut_on hv,cut_on hv]
        by_cases hx' : x i = 0
        · simp [cell,cut_coord,hx']
        have ha : X l i a := coeff_mem hx hx'
        have hb : X l i b := by
          refine ⟨ha.1.trans hab,?_⟩
          linarith [hv.2,e0.2.2.2]
        have hac : X l j (a+h) := by
          refine ⟨?_,?_⟩
          · linarith [e0.2.2.1,ha.1]
          · linarith [hv.2]
        rw [cut_on hac]
        simp [cell,cut_on hb]
      · rw [cut_off hv,cut_off hv]
    · by_cases hbi : X l i b <;> simp [cut_coord,cell,at_e,hu,hbi]

theorem unit_arrow_entry (k : Type u) [Field k] (e0 : Edge l h p i j) (x : V k) :
    (unitArrow k e0).app p x = x i • e k j := by
  change cut k (X l) (p+h) (x i • e k j) = _
  rw [map_smul,cut_fix (e_mem k e0.2.1)]

/-- A nonzero entry forces the shifted interval Hom inequalities. -/
theorem entry_forced (f : Comparison k (X l) (X l) h) (hi : X l i p)
    (hc : f.app p (e k i) j ≠ 0) : Edge l h p i j := by
  have hj := coeff_mem (f.active (e_mem k hi)) hc
  refine ⟨hi,hj,?_,?_⟩
  · have hb : X l i (birth i) := ⟨le_rfl, lt_of_le_of_lt hi.1 hi.2⟩
    have eq := f.natural hi.1 (e_mem k hb)
    rw [cut_fix (e_mem k hi)] at eq
    by_contra! hf
    have zero := f.active (e_mem k hb) j (fun h' => (not_le.mpr hf) h'.1)
    apply hc
    rw [eq,cut_on hj,zero]
  · by_contra! hf
    have dead : ¬ X l i (death l i) := fun h' => lt_irrefl _ h'.2
    have active : X l j (death l i + h) :=
      ⟨hj.1.trans (by linarith [hi.2]),hf⟩
    have eq := f.natural (le_of_lt hi.2) (e_mem k hi)
    rw [cut_kills k dead,map_zero] at eq
    apply hc
    have z := congrFun eq j
    rw [cut_on active] at z
    exact z.symm

theorem entry_iff (k : Type u) [Field k] :
    Edge l h p i j ↔ X l i p ∧
      ∃ f : Comparison k (X l) (X l) h, f.app p (e k i) j ≠ 0 := by
  constructor
  · intro h0
    exact ⟨h0.1,unitArrow k h0,by simp [unit_arrow_entry]⟩
  · rintro ⟨a,f,b⟩
    exact entry_forced f a b

theorem contributor (f : Comparison k (X l) (X l) h) {x : V k}
    (hx : x ∈ fibre k (X l) p) (hn : f.app p x j ≠ 0) :
    ∃ i, x i ≠ 0 ∧ Edge l h p i j := by
  by_contra! no
  have aux (i : Bool) : x i * f.app p (e k i) j = 0 := by
    by_cases z : x i = 0
    · rw [z,zero_mul]
    · have ht : f.app p (e k i) j = 0 := by
        by_contra h'
        exact no i z (entry_forced f (coeff_mem hx z) h')
      rw [ht,mul_zero]
  apply hn
  rw [← basis_sum x,map_add,map_smul,map_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,aux,zero_add]

end Entry


/-- A subdiagram is tested against all arrows, not just adjacent cells. -/
abbrev Family (k : Type u) [Field k] := ℝ → Submodule k (V k)

def Subdiagram {k : Type u} [Field k] (Y : Bars) (D : Family k) : Prop :=
  (∀ p, D p ≤ fibre k Y p) ∧
  ∀ {p q x}, p ≤ q → x ∈ D p → cut k Y q x ∈ D q

def Upper {k : Type u} [Field k] (Y : Bars) (h : ℝ) (I : Family k) : Prop :=
  Subdiagram Y I ∧ ∀ f : Comparison k Y Y h, ∀ {p x}, x ∈ I p →
    ∃ y ∈ I p, cut k Y (p+h) y = f.app p x

def Lower {k : Type u} [Field k] (Y : Bars) (h : ℝ) (I D : Family k) : Prop :=
  Subdiagram Y D ∧ (∀ p, D p ≤ I p) ∧
  ∀ f : Comparison k Y Y h, ∀ {p x y}, x ∈ I p → y ∈ D p →
      cut k Y (p+h) x = f.app p y → x ∈ D p

/-- Definition 4.15, with h the full shift 2t. -/
def PruningPair {k : Type u} [Field k] (Y : Bars) (h : ℝ) (I D : Family k) : Prop :=
  Upper Y h I ∧ (∀ I' : Family k, Upper Y h I' → ∀ p, I' p ≤ I p) ∧
  Lower Y h I D ∧ (∀ D' : Family k, Lower Y h I D' → ∀ p, D p ≤ D' p)

section Prune
variable {k : Type u} [Field k] {l h p : ℝ}

theorem upper_subdiagram (k : Type u) [Field k] (l h : ℝ) :
    Subdiagram (X l) (fibre k (U l h)) := by
  refine ⟨fun p x hx i hi => hx i (fun h0 => hi (upper_live h0)),?_⟩
  intro p q x hpq hx i hn
  by_cases hy : X l i q
  · rw [cut_on hy]
    exact hx i (fun h0 => hn (upper_arrow hpq h0 hy))
  · exact cut_off hy x

theorem lower_subdiagram (k : Type u) [Field k] (l h : ℝ) :
    Subdiagram (X l) (fibre k (K l h)) := by
  refine ⟨fun p x hx i hi => hx i (fun h0 => hi (upper_live h0.1)),?_⟩
  intro p q x hpq hx i hn
  by_cases hy : X l i q
  · rw [cut_on hy]
    exact hx i (fun h0 => hn (lower_arrow hpq h0 hy))
  · exact cut_off hy x

theorem upper_admissible (k : Type u) [Field k] (hl : Valid l) (hh : 0 ≤ h) :
    Upper (X l) h (fibre k (U l h)) := by
  refine ⟨upper_subdiagram k l h, ?_⟩
  intro f p x hx
  have hx' := (upper_subdiagram k l h).1 p hx
  refine ⟨f.app p x,?_,cut_fix (f.active hx')⟩
  intro j hn
  by_contra hne
  obtain ⟨i,hi,he⟩ := contributor f hx' hne
  exact hn (upper_forward hl hh (coeff_mem hx hi) he)

theorem upper_maximal {I : Family k} (hl : Valid l) (hh : 0 ≤ h) (hI : Upper (X l) h I) :
    ∀ p, I p ≤ fibre k (U l h) p := by
  intro p x hx i hn
  by_contra hne
  refine hn ((first_upper hl hh).mpr ⟨coeff_mem (hI.1.1 p hx) hne,?_⟩)
  intro j he
  obtain ⟨y,hy,eq⟩ := hI.2 (unitArrow k he) hx
  rw [unit_arrow_entry] at eq
  have hit := congrFun eq j
  rw [cut_on he.2.1] at hit
  have hy' : y j = x i := by simpa using hit
  exact coeff_mem (hI.1.1 p hy) (hy'.symm ▸ hne)

theorem kernel_admissible (k : Type u) [Field k] (hl : Valid l) (hh : 0 ≤ h) :
    Lower (X l) h (fibre k (U l h)) (fibre k (K l h)) := by
  refine ⟨lower_subdiagram k l h,fun p x hx i hi => hx i (fun h0 => hi h0.1),?_⟩
  intro f p x y hx hy eq i hn
  by_contra hi
  have hu := coeff_mem hx hi
  have hc : C l h i p := of_not_not fun h0 => hn ⟨hu,h0⟩
  have hne : f.app p y i ≠ 0 := by
    rw [←eq,cut_on (core_future hh hc)]
    exact hi
  obtain ⟨j,hj,he⟩ := contributor f ((lower_subdiagram k l h).1 p hy) hne
  exact hn (kernel_step hl hh (coeff_mem hy hj) he)

def zeroComparison (k : Type u) [Field k] (Y : Bars) (s : ℝ) : Comparison k Y Y s where
  app := fun _ => 0
  active := by intro p x _; exact (fibre k Y (p+s)).zero_mem
  natural := by intro p q x _ _; simp

theorem kernel_forced {D : Family k} {i : Bool} (hD : Lower (X l) h (fibre k (U l h)) D)
    (hu : U l h i p) (hf : ¬ X l i (p+h)) : e k i ∈ D p :=
  hD.2.2 (zeroComparison k (X l) h) (e_mem k hu) (D p).zero_mem (cut_kills k hf)

theorem kernel_minimal {D : Family k} (hl : Valid l) (hh : 0 ≤ h)
    (hD : Lower (X l) h (fibre k (U l h)) D) :
    ∀ p, fibre k (K l h) p ≤ D p := by
  intro p x hx
  refine by_basis hx ?_
  intro i hk
  rcases (lower_two_rounds hl hh).mp hk with ⟨hu,hd|⟨j,hj,hf,he⟩⟩
  · exact kernel_forced hD hu hd
  · refine hD.2.2 (unitArrow k he) (e_mem k hu) (kernel_forced hD hj hf) ?_
    rw [unit_arrow_entry, e_self,one_smul,cut_fix (e_mem k he.2.1)]

theorem pruning_pair (k : Type u) [Field k] (hl : Valid l) (hh : 0 ≤ h) :
    PruningPair (X l) h (fibre k (U l h)) (fibre k (K l h)) :=
  ⟨upper_admissible k hl hh, fun _ hi => upper_maximal hl hh hi,
   kernel_admissible k hl hh, fun _ hd => kernel_minimal hl hh hd⟩

theorem pruning_pair_unique {I D : Family k} (hl : Valid l) (hh : 0 ≤ h)
    (ha : PruningPair (X l) h I D) :
    I = fibre k (U l h) ∧ D = fibre k (K l h) := by
  have hI : I = fibre k (U l h) := by
    funext p
    exact le_antisymm (upper_maximal hl hh ha.1 p) (ha.2.1 _ (upper_admissible k hl hh) p)
  subst I
  refine ⟨rfl,?_⟩
  funext p
  exact le_antisymm (ha.2.2.2 _ (kernel_admissible k hl hh) p)
    (kernel_minimal hl hh ha.2.2.1 p)
end Prune


/-- An explicit natural quotient on a subdiagram. We require fibrewise
surjectivity, but nothing on vectors outside the actual submodule. -/
def Epi {k : Type u} [Field k] (Y Z : Bars) (D : Family k)
    (a : ℝ → V k →ₗ[k] V k) : Prop :=
  (∀ p x, x ∈ D p → a p x ∈ fibre k Z p) ∧
  (∀ p y, y ∈ fibre k Z p → ∃ x ∈ D p, a p x = y) ∧
  (∀ p q, p ≤ q → ∀ x ∈ D p, a q (cut k Y q x) = cut k Z q (a p x))

/-- The quotient diagram Z has a natural surjection from the maximal
submodule I, with precisely the minimal K as kernel. -/
def RealizesCore (k : Type u) [Field k] (Y : Bars) (h : ℝ) (Z : Bars) : Prop :=
  ConvexBars Z ∧ ∃ (I D : Family k) (a : ℝ → V k →ₗ[k] V k),
    PruningPair Y h I D ∧ Epi Y Z I a ∧
      ∀ p x, x ∈ I p → (x ∈ D p ↔ a p x = 0)

section Quotient
variable {k : Type u} [Field k] {l h p : ℝ} {I J Y Z : Bars}

theorem project_epi (k : Type u) [Field k]
    (hYZ : ∀ i p, Z i p → Y i p)
    (hZI : ∀ i p, Z i p → I i p)
    (hprefix : ∀ i p q, p ≤ q → I i p → Z i q → Z i p) :
    Epi (k := k) Y Z (fibre k I) (cut k Z) := by
  refine ⟨fun p x _ => cut_mem Z p x, ?_,?_⟩
  · intro p y hy
    exact ⟨y,fun i hn => hy i (fun hz => hn (hZI i p hz)),cut_fix hy⟩
  intro p q hpq x hx
  ext i
  by_cases hq : Z i q
  · rw [cut_on hq,cut_on hq,cut_on (hYZ i q hq)]
    by_cases hp : I i p
    · exact (cut_on (hprefix i p q hpq hp hq) _).symm
    · simp [cut_coord,hx i hp]
  · rw [cut_off hq,cut_off hq]

theorem project_kernel {x : V k} (hx : x ∈ fibre k (U l h) p) :
    x ∈ fibre k (K l h) p ↔ cut k (C l h) p x = 0 := by
  constructor
  · intro hk
    ext i
    by_cases hc : C l h i p
    · rw [cut_on hc]; exact hk i (fun a => a.2 hc)
    · exact cut_off hc _
  intro he i hne
  by_cases hu : U l h i p
  · have hc : C l h i p := of_not_not fun h0 => hne ⟨hu,h0⟩
    have a := congrFun he i
    rw [cut_on hc] at a
    exact a
  · exact hx i hu

theorem realizes_core (k : Type u) [Field k] (hl : Valid l) (hh : 0 ≤ h) :
    RealizesCore k (X l) h (C l h) := by
  refine ⟨convex_C _ _, _, _, cut k (C l h), pruning_pair k hl hh,?_,?_⟩
  · exact project_epi k (fun _ _ hc => upper_live (core_upper hh hc))
      (fun _ _ hc => core_upper hh hc) (fun _ _ _ => core_prefix)
  · exact fun _ _ hx => project_kernel hx

theorem realizes_table (k : Type u) [Field k] (hl : Valid l) (hh : 0 ≤ h) :
    RealizesCore k (X l) h (Table l h) := by
  rw [← five_rows hl hh]
  exact realizes_core k hl hh

end Quotient


/-- The standard interval summands of Y are used in Definition 4.17.
Both the subobject and the kernel are closed under every summand projection.
Thus the represented quotient is a direct sum of one subquotient per summand.
The quotient identification with Z may mix summands by any linear map. -/
def Refines (k : Type u) [Field k] (Z Y : Bars) : Prop :=
  ∃ (D : Family k) (a : ℝ → V k →ₗ[k] V k), Subdiagram Y D ∧ Epi Y Z D a ∧
    (∀ p x, x ∈ D p → ∀ i, cell k i i x ∈ D p) ∧
    (∀ p x, x ∈ D p → a p x = 0 → ∀ i, a p (cell k i i x) = 0)

/-- Take the tail of each target interval starting wherever Z first lives.
This order-theoretic description also covers empty summands. -/
def tail (Z Y : Bars) : Bars := fun i p => Y i p ∧ ∃ a, a ≤ p ∧ Z i a

section Refinement

variable {k : Type u} [Field k] {Y Z : Bars}

theorem tail_subdiagram (k : Type u) [Field k] (Z Y : Bars) :
    Subdiagram Y (fibre k (tail Z Y)) := by
  refine ⟨fun _ _ hx i hi => hx i (fun h0 => hi h0.1),?_⟩
  intro p q x hpq hx i hn
  by_cases hq : Y i q
  · rw [cut_on hq]
    refine hx i ?_
    rintro ⟨_,a,ha,hz⟩
    exact hn ⟨hq,a,ha.trans hpq,hz⟩
  · exact cut_off hq x

theorem slot_refinement (k : Type u) [Field k] (hc : ConvexBars Z)
    (h : ∀ i p, Z i p → Y i p) : Refines k Z Y := by
  refine ⟨fibre k (tail Z Y),cut k Z,tail_subdiagram k Z Y,?_,?_,?_⟩
  · refine project_epi k h (fun i p hz => ⟨h i p hz,p,le_rfl,hz⟩) ?_
    rintro i p q hpq ⟨_,a,ha,hz⟩ hq
    exact hc i a p q ha hpq hz hq
  · intro p x hx i j hn
    by_cases he : j = i
    · subst j
      simp [cell,hx i hn]
    · simp [cell,at_e,he]
  · intro p x _ ha i
    ext j
    by_cases he : j = i
    · subst j
      have eq := congrFun ha i
      simpa [cell,cut_coord] using eq
    · simp [cell,cut_coord,at_e,he]

/-- This obstruction uses only that a subquotient cannot create
support outside the target. It is independent of a splitting choice. -/
theorem support_necessary (r : Refines k Z Y) {p : ℝ} {i : Bool}
    (hz : Z i p) : ∃ j, Y j p := by
  obtain ⟨D,a,hD,ha,_⟩ := r
  obtain ⟨x,hx,he⟩ := ha.2.1 p _ (e_mem k hz)
  by_contra! hn
  have hx0 : x = 0 := by
    ext j
    exact hD.1 p hx j (hn j)
  rw [hx0,map_zero] at he
  exact zero_ne_one (by simpa using congrFun he i : (0:k) = 1)

end Refinement

/-- Full shifted pruning, retaining the final translation in the definition. -/
def pruned (l t : ℝ) : Bars := delay t (C l (2*t))

def PFeasible (k : Type u) [Field k] (l m b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ t : ℝ, 0 ≤ t →
    Refines k (pruned l (t+b)) (pruned m t) ∧
    Refines k (pruned m (t+b)) (pruned l t)

def dP (k : Type u) [Field k] (l m : ℝ) : ℝ :=
  sInf {b : ℝ | PFeasible k l m b}

section PDistance
variable {k : Type u} [Field k] {l m b t p : ℝ}

theorem convex_pruned (l t : ℝ) : ConvexBars (pruned l t) :=
  convex_delay (convex_C _ _) _

theorem large_shift_contains (hl : Valid l) (_hm : Valid m)
    (ht : 0 ≤ t) (hb : l ≤ b) (hc : m ≤ b) :
    ∀ i p, pruned l (t+b) i p → pruned m t i p := by
  intro i p
  have h1 := hl.1
  cases i
  · simp only [pruned,delay,C]
    rintro ⟨u,v,_,_⟩
    refine ⟨by linarith,by linarith,?_ ,?_⟩
    · by_cases he : 2*t < 4
      · exact Or.inl he
      right; linarith
    · by_cases hh : 2*t < 12-m
      · exact Or.inl hh
      right; linarith
  · simp only [pruned,delay,C]
    rintro ⟨u,v⟩
    exfalso; linarith

theorem large_shift_feasible (k : Type u) [Field k] (hl : Valid l) (hm : Valid m)
    (hb : max l m ≤ b) : PFeasible k l m b := by
  have le1 := (le_max_left l m).trans hb
  have le2 := (le_max_right l m).trans hb
  refine ⟨by linarith [hl.1],?_⟩
  intro t ht
  exact ⟨slot_refinement k (convex_pruned _ _) (large_shift_contains hl hm ht le1 le2),
   slot_refinement k (convex_pruned _ _) (large_shift_contains hm hl ht le2 le1)⟩

theorem PFeasible.symm (he : PFeasible k l m b) : PFeasible k m l b :=
  ⟨he.1,fun t ht => (he.2 t ht).symm⟩

/-- For l ≤ m, even when l=m, every 0 < b < m fails at t=2.
If l < m, the zero shift fails there as well. -/
theorem failed_at_two (k : Type u) [Field k] (hl : Valid l) (hm : Valid m)
    (_hb : 0 ≤ b) (hb' : b < m) (hlb : l-b < m) :
    ¬ Refines k (pruned l (2+b)) (pruned m 2) := by
  let x := max b (l-b)
  have hx : x < m := max_lt hb' hlb
  have hxb : b ≤ x := le_max_left _ _
  have hxl : l-b ≤ x := le_max_right _ _
  have hz : pruned l (2+b) false (2+x) := by
    simp only [pruned,delay,C]
    refine ⟨by linarith,by linarith [hm.2],Or.inr (by linarith),Or.inl ?_⟩
    linarith [hl.2,hm.2]
  intro h
  obtain ⟨i,hi⟩ := support_necessary h hz
  cases i
  · simp only [pruned,delay,C] at hi
    rcases hi.2.2.1 with h0|h0 <;> linarith
  · simp only [pruned,delay,C] at hi
    linarith [hi.1,hm.2]

theorem PFeasible_iff (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    PFeasible k l m b ↔ (b = 0 ∧ l = m) ∨ max l m ≤ b := by
  constructor
  · intro hf
    by_cases hu : max l m ≤ b
    · exact Or.inr hu
    have hb := hf.1
    have h2 := hf.2 2 (by norm_num)
    left
    rcases le_total l m with he|he
    · rw [max_eq_right he] at hu
      have hw : m ≤ l-b := by
        by_contra! nh
        exact failed_at_two k hl hm hb (not_le.mp hu) nh h2.1
      constructor <;> linarith
    · rw [max_eq_left he] at hu
      have hw : l ≤ m-b := by
        by_contra! nh
        exact failed_at_two k hm hl hb (not_le.mp hu) nh h2.2
      constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|hh)
    · refine ⟨le_rfl, ?_⟩
      intro t _
      rw [add_zero]
      exact ⟨slot_refinement k (convex_pruned _ _) (fun _ _ a => a),
             slot_refinement k (convex_pruned _ _) (fun _ _ a => a)⟩
    · exact large_shift_feasible k hl hm hh

theorem P_least (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    IsLeast {b : ℝ | PFeasible k l m b} (if l = m then 0 else max l m) := by
  split_ifs with he
  · exact ⟨(PFeasible_iff k hl hm).mpr (Or.inl ⟨rfl,he⟩),fun _ hb => hb.1⟩
  · refine ⟨large_shift_feasible k hl hm le_rfl,?_⟩
    intro s hs
    rcases (PFeasible_iff k hl hm).mp hs with h0|h0
    · exact (he h0.2).elim
    · exact h0

theorem dP_formula (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    dP k l m = if l = m then 0 else max l m := (P_least k hl hm).csInf_eq

end PDistance


/-- Naturality and both composite identities at every real grade. -/
structure Interleaving (k : Type u) [Field k] (Y Z : Bars) (s : ℝ) where
  forward : Comparison k Y Z s
  back : Comparison k Z Y s
  left : ∀ {p x}, x ∈ fibre k Y p →
    back.app (p+s) (forward.app p x) = cut k Y (p+2*s) x
  right : ∀ {p x}, x ∈ fibre k Z p →
    forward.app (p+s) (back.app p x) = cut k Z (p+2*s) x

def IFeasible (k : Type u) [Field k] (l m s : ℝ) : Prop :=
  0 ≤ s ∧ Nonempty (Interleaving k (X l) (X m) s)

def dI (k : Type u) [Field k] (l m : ℝ) : ℝ :=
  sInf {s : ℝ | IFeasible k l m s}

section IDistance
variable {k : Type u} [Field k] {l m s p q : ℝ}

def Interleaving.symm {Y Z : Bars} (e : Interleaving k Y Z s) : Interleaving k Z Y s :=
  ⟨e.back,e.forward,fun hx => e.right hx,fun hx => e.left hx⟩

theorem death_le (hs : 0 ≤ s) (hm : m-l ≤ s) (i : Bool) :
    death m i ≤ death l i + s := by
  cases i <;> simp only [death] <;> linarith

def directComparison (k : Type u) [Field k] (hs : 0 ≤ s) (hm : m-l ≤ s) :
    Comparison k (X l) (X m) s where
  app p := cut k (X m) (p+s)
  active := fun _ => cut_mem _ _ _
  natural := by
    intro p q x hpq hx
    ext i
    by_cases hv : X m i (q+s)
    · rw [cut_on hv,cut_on hv]
      by_cases hu : X l i p
      · have h1 : X l i q := ⟨hu.1.trans hpq,by linarith [hv.2,death_le hs hm i]⟩
        have h2 : X m i (p+s) := ⟨by linarith [hu.1], by linarith [hv.2]⟩
        rw [cut_on h1,cut_on h2]
      · simp [cut_coord,hx i hu]
    · rw [cut_off hv,cut_off hv]

theorem direct_return (hs : 0 ≤ s) (h1 : m-l ≤ s) (h2 : l-m ≤ s)
    {x : V k} (hx : x ∈ fibre k (X l) p) :
    (directComparison k hs h2).app (p+s) ((directComparison k hs h1).app p x) =
       cut k (X l) (p+2*s) x := by
  change cut k (X l) (p+s+s) (cut k (X m) (p+s) x) = _
  rw [show p+s+s=p+2*s by ring]
  ext i
  by_cases hv : X l i (p+2*s)
  · rw [cut_on hv,cut_on hv]
    by_cases hu : X l i p
    · have ha : X m i (p+s) := ⟨by linarith [hu.1],by linarith [death_le hs h2 i,hv.2]⟩
      exact cut_on ha x
    · simp [cut_coord,hx i hu]
  · rw [cut_off hv,cut_off hv]

def directInterleaving (k : Type u) [Field k] (h : |l-m| ≤ s) :
    Interleaving k (X l) (X m) s := by
  have hs := (abs_nonneg _).trans h
  obtain ⟨a,b⟩ := abs_le.mp h
  have a' : m-l ≤ s := by linarith
  exact ⟨directComparison k hs a',directComparison k hs b,
     fun hx => direct_return hs a' b hx,fun hx => direct_return hs b a' hx⟩

/-- The intermediate space cannot be one-dimensional if the composite is
the identity on the two-dimensional ambient space. -/
theorem rank_obstruction (hl : Valid l) (hm : Valid m) (hs : 0 ≤ s)
    (e0 : Interleaving k (X l) (X m) s) : m-l ≤ s := by
  by_contra! hlt
  let p := 4+l-s
  have h1 := hl.1
  have h2 := hm.2
  have in1 (x : V k) : x ∈ fibre k (X m) p := by
    intro i hi
    exfalso
    apply hi
    dsimp [p]
    cases i <;> simp only [X,birth,death] <;> constructor <;> linarith
  have in2 (x : V k) : x ∈ fibre k (X m) (p+2*s) := by
    intro i hi
    exfalso
    apply hi
    dsimp [p]
    cases i <;> simp only [X,birth,death] <;> constructor <;> linarith
  have ret : Function.LeftInverse (e0.forward.app (p+s)) (e0.back.app p) :=
    fun x => (e0.right (in1 x)).trans (cut_fix (in2 x))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective ret.injective (e k true)
  have hactive := e0.back.active (in1 y)
  rw [hy] at hactive
  have live : X l true (p+s) := coeff_mem hactive (by simp)
  have had : p+s < 4+l := live.2
  dsimp [p] at had
  linarith

theorem IFeasible_iff (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    IFeasible k l m s ↔ |l-m| ≤ s := by
  constructor
  · rintro ⟨hs,⟨h⟩⟩
    have h1 := rank_obstruction hl hm hs h
    have h2 := rank_obstruction hm hl hs h.symm
    rw [abs_le]
    exact ⟨by linarith,h2⟩
  · intro h
    exact ⟨(abs_nonneg _).trans h,⟨directInterleaving k h⟩⟩

theorem I_least (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    IsLeast {s : ℝ | IFeasible k l m s} |l-m| :=
  ⟨(IFeasible_iff k hl hm).mpr le_rfl,fun _ hs => (IFeasible_iff k hl hm).mp hs⟩

theorem dI_formula (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    dI k l m = |l-m| := (I_least k hl hm).csInf_eq

theorem two_finite_bars (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) (hne : l ≠ m) :
    dI k l m = |l-m| ∧ dP k l m = max l m :=
  ⟨dI_formula k hl hm,(dP_formula k hl hm).trans (if_neg hne)⟩

end IDistance


/-! ## No dependence on an arbitrary basis of indecomposable summands

When both bars survive, their endpoints are strictly nested. We show
that every endomorphism of the pruned diagram is diagonal on the two
slots. In particular all primitive idempotent images are the displayed
interval summands. We also give a second formulation of refinement that
allows every idempotent of the target, without specifying the slots.
-/

section Diagonal

variable {k : Type u} [Field k] {l t p q : ℝ} {Y Z : Bars}

/-- Every active short slot is flanked by long-only grades. -/
def Flanked (Y : Bars) : Prop :=
  ∀ p, Y true p → ∃ a b, a ≤ p ∧ p ≤ b ∧ Y false a ∧ ¬ Y true a ∧
    Y false p ∧ Y false b ∧ ¬ Y true b

theorem flanked_pruned (hl : Valid l) (_ht : 0 ≤ t) : Flanked (pruned l t) := by
  intro p hp
  have lo := hl.1
  have hi := hl.2
  simp only [pruned, delay, C] at hp
  refine ⟨t,4+l-t,?_⟩
  simp only [pruned,delay,C]
  grind

theorem diagonal_entry (hf : Flanked Y) (f : Comparison k Y Y 0) {i j : Bool}
    (hi : Y i p) (hne : j ≠ i) : f.app p (e k i) j = 0 := by
  by_cases hj : Y j p
  · cases i <;> cases j
    · contradiction
    · obtain ⟨a,b,ha,_,hf',hd,_,_,_⟩ := hf p hj
      have eq := f.natural ha (e_mem k hf')
      rw [cut_fix (e_mem k hi),add_zero] at eq
      have hz := f.active (e_mem k hf')
      rw [add_zero] at hz
      rw [eq,cut_on hj]
      exact hz true hd
    · obtain ⟨a,b,_,hb,_,_,_,hc,hd⟩ := hf p hi
      have eq := f.natural hb (e_mem k hi)
      rw [cut_kills k hd,map_zero,add_zero] at eq
      have he := congrFun eq false
      rw [cut_on hc] at he
      exact he.symm
    · contradiction
  · have hx := f.active (e_mem k hi)
    rw [add_zero] at hx
    exact hx j hj

theorem diagonal_basis (hf : Flanked Y) (f : Comparison k Y Y 0) {i : Bool}
    (hi : Y i p) : f.app p (e k i) = (f.app p (e k i) i) • e k i := by
  ext j
  by_cases he : j = i
  · subst j; simp
  · rw [diagonal_entry hf f hi he]
    simp [at_e,he]

theorem constant_entry_ordered (f : Comparison k Y Y 0) {i : Bool}
    (ha : Y i p) (hb : Y i q) (hpq : p ≤ q) :
    f.app p (e k i) i = f.app q (e k i) i := by
  have he := f.natural hpq (e_mem k ha)
  rw [cut_fix (e_mem k hb),add_zero] at he
  rw [he,cut_on hb]

theorem constant_entry (f : Comparison k Y Y 0) {i : Bool}
    (ha : Y i p) (hb : Y i q) : f.app p (e k i) i = f.app q (e k i) i := by
  rcases le_total p q with h|h
  · exact constant_entry_ordered f ha hb h
  · exact (constant_entry_ordered f hb ha h).symm

theorem slot_action (hf : Flanked Y) (f : Comparison k Y Y 0) (i : Bool)
    {x : V k} (hx : x ∈ fibre k Y p) :
    f.app p (cell k i i x) = (f.app p (e k i) i) • cell k i i x := by
  change f.app p (x i • e k i) = _ • (x i • e k i)
  rw [map_smul]
  by_cases hi : Y i p
  · rw [diagonal_basis hf f hi]
    simp only [Pi.smul_apply,e_self,smul_eq_mul,mul_one,smul_comm (x i)]
  · simp [hx i hi]

theorem diagonal_action (hf : Flanked Y) (f : Comparison k Y Y 0)
    {x : V k} (hx : x ∈ fibre k Y p) :
    f.app p x = (f.app p (e k false) false) • cell k false false x +
      (f.app p (e k true) true) • cell k true true x := by
  rw [←slot_action hf f false hx,←slot_action hf f true hx,←map_add]
  exact congrArg (f.app p) (basis_sum x).symm

def Idem (f : Comparison k Y Y 0) : Prop :=
  ∀ p x, x ∈ fibre k Y p → f.app p (f.app p x) = f.app p x

def slotMap (k : Type u) [Field k] (Y : Bars) (i : Bool) : Comparison k Y Y 0 where
  app := fun _ => cell k i i
  active := by
    intro p x hx j hn
    rw [add_zero] at hn
    by_cases hji : j = i
    · subst j
      simp [cell,hx i hn]
    · simp [cell,at_e,hji]
  natural := by
    intro p q x _ _
    rw [add_zero]
    ext j
    by_cases hji : j = i
    · subst j; simp [cell,cut_coord]
    · simp [cell,cut_coord,at_e,hji]

theorem slotMap_idem (k : Type u) [Field k] (Y : Bars) (i : Bool) :
    Idem (slotMap k Y i) := by
  intro p x _
  simp [slotMap,cell]

theorem slot_range (hf : Flanked Y) (f : Comparison k Y Y 0) (he : Idem f)
    {i : Bool} (hi : Y i p) :
    f.app p (e k i) = 0 ∨ f.app p (e k i) = e k i := by
  let c := f.app p (e k i) i
  have eq : f.app p (e k i) = c • e k i := diagonal_basis hf f hi
  have hsq := he p _ (e_mem k hi)
  rw [eq,map_smul,eq] at hsq
  have hcs : c * c = c := by simpa using congrFun hsq i
  have ha : c*(c-1) = 0 := by rw [mul_sub,mul_one,hcs,sub_self]
  rcases mul_eq_zero.mp ha with h0|h0
  · left; rw [eq,h0,zero_smul]
  · right; rw [eq,sub_eq_zero.mp h0,one_smul]

def selected (f : Comparison k Y Y 0) (i : Bool) : Prop :=
  ∃ p, Y i p ∧ f.app p (e k i) = e k i

theorem selected_iff (hf : Flanked Y) (f : Comparison k Y Y 0)
    {i : Bool} (hi : Y i p) : selected f i ↔ f.app p (e k i) = e k i := by
  constructor
  · rintro ⟨q,hq,he⟩
    calc f.app p (e k i)
        = (f.app p (e k i) i) • e k i := diagonal_basis hf f hi
      _ = e k i := by rw [constant_entry f hi hq,he,e_self,one_smul]
  · exact fun he => ⟨p,hi,he⟩

theorem idempotent_slot (hf : Flanked Y) (f : Comparison k Y Y 0) (he : Idem f)
    {i : Bool} {x : V k} (hx : x ∈ fibre k Y p) :
    f.app p (cell k i i x) = if selected f i then cell k i i x else 0 := by
  by_cases hi : Y i p
  · rw [selected_iff hf f hi]
    rw [show cell k i i x = x i • e k i by rfl,map_smul]
    split_ifs with hz
    · rw [hz]
    · rw [(slot_range hf f he hi).resolve_right hz,smul_zero]
  · simp [cell,hx i hi]

/-- Every idempotent acts as an ordinary coordinate projection. -/
theorem idempotent_classification (hf : Flanked Y) (f : Comparison k Y Y 0) (he : Idem f)
    {x : V k} (hx : x ∈ fibre k Y p) :
    f.app p x = cut k (fun i _ => selected f i) p x := by
  have ex : f.app p x = f.app p (cell k false false x) +
                        f.app p (cell k true true x) := by
    rw [←map_add]
    exact congrArg (f.app p) (basis_sum x).symm
  rw [ex,idempotent_slot hf f he hx,idempotent_slot hf f he hx]
  ext i
  cases i <;> simp only [cut_coord,Pi.add_apply] <;>
    split_ifs <;> simp [cell,at_e]

/-- The coordinate-free version asks for stability under arbitrary
endomorphisms of the target. On these diagrams this agrees with the
condition on its displayed interval projections. -/
def RefinesAll (k : Type u) [Field k] (Z Y : Bars) : Prop :=
  ∃ (D : Family k) (a : ℝ → V k →ₗ[k] V k), Subdiagram Y D ∧ Epi Y Z D a ∧
    (∀ p x, x ∈ D p → ∀ f : Comparison k Y Y 0, f.app p x ∈ D p) ∧
    (∀ p x, x ∈ D p → a p x = 0 → ∀ f : Comparison k Y Y 0, a p (f.app p x) = 0)

theorem refines_iff_all (k : Type u) [Field k] (hf : Flanked Y) :
    Refines k Z Y ↔ RefinesAll k Z Y := by
  constructor
  · rintro ⟨D,a,hD,ha,hu,hk⟩
    refine ⟨D,a,hD,ha,?_,?_⟩
    · intro p x hx f
      rw [diagonal_action hf f (hD.1 p hx)]
      exact (D p).add_mem ((D p).smul_mem _ (hu p x hx false))
        ((D p).smul_mem _ (hu p x hx true))
    · intro p x hx hz f
      rw [diagonal_action hf f (hD.1 p hx),map_add,map_smul,map_smul,hk p x hx hz false,
        hk p x hx hz true,smul_zero,smul_zero,zero_add]
  · rintro ⟨D,a,hD,ha,hu,hk⟩
    exact ⟨D,a,hD,ha,fun p x hx i => hu p x hx (slotMap k Y i),
       fun p x hx hz i => hk p x hx hz (slotMap k Y i)⟩

end Diagonal


/-! ## The intrinsic predicate does not mention the five-row table

It quantifies over the actual subdiagrams in Definition 4.15, over
surjections with the specified kernel identifying a quotient with an interval
diagram, and over the actual subquotients in Definition 4.17. We prove the
same feasible-shift formula for this alternative definition. Even the weaker
test allowing arbitrary subquotients gives the same formula in this family.
-/

def AnySubquotient (k : Type u) [Field k] (Z Y : Bars) : Prop :=
  ∃ (D : Family k) (a : ℝ → V k →ₗ[k] V k), Subdiagram Y D ∧ Epi Y Z D a

def TestAt (k : Type u) [Field k] (Rel : Bars → Bars → Prop) (Y Z : Bars)
    (t b : ℝ) : Prop :=
  ∃ A B, RealizesCore k Y (2*(t+b)) A ∧ RealizesCore k Z (2*t) B ∧
    Rel (delay (t+b) A) (delay t B)

def Feasible (k : Type u) [Field k] (Rel : Bars → Bars → Prop) (Y Z : Bars) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ t : ℝ, 0 ≤ t → TestAt k Rel Y Z t b ∧ TestAt k Rel Z Y t b

def pruningDistance (k : Type u) [Field k] (Y Z : Bars) : ℝ :=
  sInf {b : ℝ | Feasible k (Refines k) Y Z b}

section Intrinsic

variable {k : Type u} [Field k] {Y Z A B : Bars} {l m h t b : ℝ}

/-- Every realization has the same nonzero grades as our computed diagram. -/
theorem any_quotient_support (hl : Valid l) (hh : 0 ≤ h) (hZ : RealizesCore k (X l) h Z)
    (p : ℝ) : (∃ i, Z i p) ↔ ∃ i, C l h i p := by
  obtain ⟨_,I,D,a,hpair,ha,hker⟩ := hZ
  obtain ⟨rfl,rfl⟩ := pruning_pair_unique hl hh hpair
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx,hxe⟩ := ha.2.1 p _ (e_mem k hi)
    by_contra! hn
    have hk : x ∈ fibre k (K l h) p :=
      fun j hj => hx j (fun hu => hj ⟨hu,hn j⟩)
    have he := (hker p x hx).mp hk
    rw [he] at hxe
    exact zero_ne_one (by simpa using congrFun hxe i : (0:k)=1)
  · rintro ⟨i,hi⟩
    have hx := e_mem k (core_upper hh hi)
    by_contra! hn
    have he : a p (e k i) = 0 := by
      ext j
      exact ha.1 _ _ hx j (hn j)
    have hk := (hker p (e k i) hx).mpr he
    have hz := hk i (fun h0 => h0.2 hi)
    exact one_ne_zero ((e_self i).symm.trans hz)

theorem subquotient_support (h : AnySubquotient k Z Y) (p : ℝ)
    (hp : ∃ i, Z i p) : ∃ j, Y j p := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨D,a,hD,ha⟩ := h
  obtain ⟨x,hx,he⟩ := ha.2.1 p _ (e_mem k hi)
  by_contra! hn
  have hx0 : x = 0 := by
    ext j
    exact hD.1 p hx j (hn j)
  rw [hx0,map_zero] at he
  exact zero_ne_one (by simpa using congrFun he i : (0:k)=1)

theorem at_two_necessary {Rel : Bars → Bars → Prop}
    (hsub : ∀ Z Y, Rel Z Y → AnySubquotient k Z Y)
    (hl : Valid l) (hm : Valid m) (hb : 0 ≤ b)
    (he : TestAt k Rel (X l) (X m) 2 b) : m ≤ max b (l-b) := by
  obtain ⟨A,B,hA,hB,r⟩ := he
  by_contra! hlt
  let x := max b (l-b)
  have hx : x < m := hlt
  have hxb : b ≤ x := le_max_left _ _
  have hxl : l-b ≤ x := le_max_right _ _
  have hz : C l (2*(2+b)) false (2+x-(2+b)) := by
    simp only [C]
    refine ⟨by linarith,by linarith [hm.2],Or.inr (by linarith),Or.inl ?_⟩
    linarith [hl.2,hm.2]
  have a : ∃ i, delay (2+b) A i (2+x) :=
    (any_quotient_support hl (by linarith) hA _).mpr ⟨false,hz⟩
  have w := subquotient_support (hsub _ _ r) _ a
  obtain ⟨i,hi⟩ := (any_quotient_support hm (by norm_num) hB (2+x-2)).mp w
  cases i
  · rcases hi.2.2.1 with h0|h0 <;> linarith
  · have ha : 4 ≤ 2+x-2 := hi.1
    linarith [hm.2]

theorem feasible_necessary {Rel : Bars → Bars → Prop}
    (hsub : ∀ Z Y, Rel Z Y → AnySubquotient k Z Y)
    (hl : Valid l) (hm : Valid m) (he : Feasible k Rel (X l) (X m) b) :
    (b = 0 ∧ l = m) ∨ max l m ≤ b := by
  have hb := he.1
  obtain ⟨hf,hg⟩ := he.2 2 (by norm_num)
  have h0 := at_two_necessary hsub hl hm hb hf
  have h1 := at_two_necessary hsub hm hl hb hg
  rcases le_max_iff.mp h0 with h' | h' <;>
    rcases le_max_iff.mp h1 with h'' | h''
  · exact Or.inr (max_le h'' h')
  · exact Or.inr (max_le (by linarith) h')
  · exact Or.inr (max_le h'' (by linarith))
  · left; constructor <;> linarith

theorem feasible_sufficient {Rel : Bars → Bars → Prop}
    (hrel : ∀ Z Y, Flanked Y → Refines k Z Y → Rel Z Y)
    (hl : Valid l) (hm : Valid m) (he : PFeasible k l m b) :
    Feasible k Rel (X l) (X m) b := by
  have hb := he.1
  refine ⟨hb,?_⟩
  intro t ht
  have ht' : 0 ≤ 2*t := by linarith
  have hbt : 0 ≤ 2*(t+b) := by linarith
  exact ⟨⟨_,_,realizes_core k hl hbt,realizes_core k hm ht',
    hrel _ _ (flanked_pruned hm ht) (he.2 t ht).1⟩,
    ⟨_,_,realizes_core k hm hbt,realizes_core k hl ht',
    hrel _ _ (flanked_pruned hl ht) (he.2 t ht).2⟩⟩

theorem refine_sub {Y Z : Bars} : Refines k Z Y → AnySubquotient k Z Y := by
  rintro ⟨D,a,hD,ha,_⟩
  exact ⟨D,a,hD,ha⟩

theorem any_feasible_iff (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    Feasible k (AnySubquotient k) (X l) (X m) b ↔ (b = 0 ∧ l = m) ∨ max l m ≤ b :=
  ⟨feasible_necessary (fun _ _ a => a) hl hm,fun h =>
    feasible_sufficient (fun _ _ _ => refine_sub) hl hm ((PFeasible_iff k hl hm).mpr h)⟩

theorem all_feasible_iff (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    Feasible k (RefinesAll k) (X l) (X m) b ↔ (b = 0 ∧ l = m) ∨ max l m ≤ b := by
  constructor
  · refine feasible_necessary ?_ hl hm
    rintro _ _ ⟨D,a,hD,ha,_⟩
    exact ⟨D,a,hD,ha⟩
  · intro h
    exact feasible_sufficient (fun _ _ hf => (refines_iff_all k hf).mp) hl hm
      ((PFeasible_iff k hl hm).mpr h)

theorem feasible_iff (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    Feasible k (Refines k) (X l) (X m) b ↔ (b = 0 ∧ l = m) ∨ max l m ≤ b :=
  ⟨feasible_necessary (fun _ _ => refine_sub) hl hm,fun h =>
    feasible_sufficient (fun _ _ _ r => r) hl hm ((PFeasible_iff k hl hm).mpr h)⟩

theorem intrinsic_pruning (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) :
    pruningDistance k (X l) (X m) = if l = m then 0 else max l m := by
  have hset : {b : ℝ | Feasible k (Refines k) (X l) (X m) b} =
      {b : ℝ | PFeasible k l m b} := by
    ext b
    exact (feasible_iff k hl hm).trans (PFeasible_iff k hl hm).symm
  unfold pruningDistance
  rw [hset]
  exact dP_formula k hl hm

/-- Main theorem with the intrinsic pruning distance rather than its
precomputed-table spelling. -/
theorem exact_distances (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) (hne : l ≠ m) :
    dI k l m = |l-m| ∧ pruningDistance k (X l) (X m) = max l m :=
  ⟨dI_formula k hl hm,(intrinsic_pruning k hl hm).trans (if_neg hne)⟩

end Intrinsic


section Metric
open Cardinal
variable {k : Type u} [Field k] {l m z : ℝ}

theorem ambient_dim (k : Type u) [Field k] : Module.finrank k (V k) = 2 := by
  rw [Module.finrank_pi]
  rfl

theorem max_dim (k : Type u) [Field k] (hl : Valid l) :
    (∀ p, Module.finrank k (fibre k (X l) p) ≤ 2) ∧
      Module.finrank k (fibre k (X l) 4) = 2 := by
  constructor
  · intro p
    exact (Submodule.finrank_le _).trans_eq (ambient_dim k)
  · have ha : fibre k (X l) 4 = ⊤ := by
      refine top_unique ?_
      intro x _ i hi
      exfalso; apply hi
      cases i <;> simp [X,birth,death] <;> linarith [hl.1]
    rw [ha,finrank_top,ambient_dim]

theorem nonmonotone_self (k : Type u) [Field k] (hl : Valid l) :
    ∀ b, Feasible k (Refines k) (X l) (X l) b ↔ b = 0 ∨ l ≤ b := by
  intro b
  rw [feasible_iff k hl hl]
  simp

theorem separated (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) (hne : l ≠ m) :
    1 ≤ pruningDistance k (X l) (X m) := by
  rw [(exact_distances k hl hm hne).2]
  exact hl.1.trans (le_max_left _ _)

theorem strong_triangle (k : Type u) [Field k] (hl : Valid l) (hm : Valid m) (hz : Valid z) :
    pruningDistance k (X l) (X z) ≤
      max (pruningDistance k (X l) (X m)) (pruningDistance k (X m) (X z)) := by
  rw [intrinsic_pruning k hl hz,intrinsic_pruning k hl hm,intrinsic_pruning k hm hz]
  have h0 := hl.1
  split_ifs <;> grind

theorem pruning_ball (k : Type u) [Field k] (hl : Valid l) :
    {m | Valid m ∧ pruningDistance k (X l) (X m) < 1} = {l} := by
  ext m
  constructor
  · rintro ⟨hm,hs⟩
    exact (Classical.byContradiction fun h => (not_le.mpr hs) (separated k hl hm (Ne.symm h)) : m = l)
  · intro h
    change m = l at h
    subst m
    refine ⟨hl,?_⟩
    rw [intrinsic_pruning k hl hl,if_pos rfl]
    norm_num

/-- Every nonempty relative open interleaving ball on this arc contains
continuum many pairwise one-separated pruning points. -/
theorem local_continuum (k : Type u) [Field k] (hl : Valid l)
    {r : ℝ} (hr : 0 < r) :
    #{m : ℝ | Valid m ∧ dI k l m < r} = 𝔠 := by
  let a := max 1 (l-r/2)
  let b := min 2 (l+r/2)
  have h1 := hl.1
  have h2 := hl.2
  have hab : a < b := by
    unfold a b
    rw [max_lt_iff]
    constructor <;> rw [lt_min_iff] <;> constructor <;> linarith
  refine le_antisymm (mk_real ▸ mk_set_le _) ?_
  rw [← mk_Icc_real hab]
  apply mk_le_mk_of_subset
  intro x h
  have hx1 := (max_le_iff.mp h.1)
  have hx2 := (le_min_iff.mp h.2)
  have hv : Valid x := ⟨hx1.1,hx2.1⟩
  refine ⟨hv,?_⟩
  rw [dI_formula k hl hv,abs_lt]
  constructor <;> linarith [hx1.2,hx2.2]

theorem nowhere_continuous (k : Type u) [Field k] (hl : Valid l) {r : ℝ}
    (hr : 0 < r) :
    ∃ m, Valid m ∧ 0 < dI k l m ∧ dI k l m < r ∧
          1 ≤ pruningDistance k (X l) (X m) := by
  have choose : ∃ m, Valid m ∧ l ≠ m ∧ |l-m| < r := by
    have h1 := hl.1
    have h2 := hl.2
    by_cases he : l < 2
    · let a := min ((2-l)/2) (r/2)
      have ha : 0 < a := lt_min (by linarith) (by linarith)
      have ha1 : a ≤ (2-l)/2 := min_le_left _ _
      have ha2 : a ≤ r/2 := min_le_right _ _
      refine ⟨l+a,⟨by linarith,by linarith⟩,by linarith,?_⟩
      rw [abs_lt]; constructor <;> linarith
    · let a := min (1/2) (r/2)
      have ha : 0 < a := lt_min (by norm_num) (by linarith)
      have ha1 : a ≤ 1/2 := min_le_left _ _
      have ha2 : a ≤ r/2 := min_le_right _ _
      refine ⟨l-a,⟨by linarith,by linarith⟩,by linarith,?_⟩
      rw [abs_lt]; constructor <;> linarith
  obtain ⟨y,hy,hn,hd⟩ := choose
  refine ⟨y,hy,?_,?_,separated k hl hy hn⟩
  · rw [dI_formula k hl hy]
    exact abs_pos.mpr (sub_ne_zero.mpr hn)
  · rwa [dI_formula k hl hy]

theorem no_uniform_factor (k : Type u) [Field k] (hl : Valid l) {A : ℝ} (ha : 0 < A) :
    ∃ m, Valid m ∧ A * dI k l m < pruningDistance k (X l) (X m) := by
  obtain ⟨m,hm,_,hr,hp⟩ := nowhere_continuous k hl (one_div_pos.mpr ha)
  exact ⟨m,hm,(by rw [mul_comm]; exact (lt_div_iff₀ ha).mp hr : A * dI k l m < 1).trans_le hp⟩

end Metric

end TensorTDA.TwoBars

#print axioms TensorTDA.TwoBars.convex_X
#print axioms TensorTDA.TwoBars.cut_comp
#print axioms TensorTDA.TwoBars.entry_iff
#print axioms TensorTDA.TwoBars.long_to_short
#print axioms TensorTDA.TwoBars.short_to_long
#print axioms TensorTDA.TwoBars.first_upper
#print axioms TensorTDA.TwoBars.lower_two_rounds
#print axioms TensorTDA.TwoBars.five_rows
#print axioms TensorTDA.TwoBars.pruning_pair
#print axioms TensorTDA.TwoBars.pruning_pair_unique
#print axioms TensorTDA.TwoBars.realizes_core
#print axioms TensorTDA.TwoBars.realizes_table
#print axioms TensorTDA.TwoBars.slot_refinement
#print axioms TensorTDA.TwoBars.support_necessary
#print axioms TensorTDA.TwoBars.flanked_pruned
#print axioms TensorTDA.TwoBars.diagonal_action
#print axioms TensorTDA.TwoBars.idempotent_classification
#print axioms TensorTDA.TwoBars.refines_iff_all
#print axioms TensorTDA.TwoBars.failed_at_two
#print axioms TensorTDA.TwoBars.PFeasible_iff
#print axioms TensorTDA.TwoBars.P_least
#print axioms TensorTDA.TwoBars.dP_formula
#print axioms TensorTDA.TwoBars.any_quotient_support
#print axioms TensorTDA.TwoBars.at_two_necessary
#print axioms TensorTDA.TwoBars.any_feasible_iff
#print axioms TensorTDA.TwoBars.all_feasible_iff
#print axioms TensorTDA.TwoBars.feasible_iff
#print axioms TensorTDA.TwoBars.intrinsic_pruning
#print axioms TensorTDA.TwoBars.directInterleaving
#print axioms TensorTDA.TwoBars.rank_obstruction
#print axioms TensorTDA.TwoBars.IFeasible_iff
#print axioms TensorTDA.TwoBars.I_least
#print axioms TensorTDA.TwoBars.dI_formula
#print axioms TensorTDA.TwoBars.exact_distances
#print axioms TensorTDA.TwoBars.max_dim
#print axioms TensorTDA.TwoBars.nonmonotone_self
#print axioms TensorTDA.TwoBars.strong_triangle
#print axioms TensorTDA.TwoBars.separated
#print axioms TensorTDA.TwoBars.pruning_ball
#print axioms TensorTDA.TwoBars.local_continuum
#print axioms TensorTDA.TwoBars.nowhere_continuous
#print axioms TensorTDA.TwoBars.no_uniform_factor
