import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace TensorTDA.R2.PhaseMarks

section
/-!
# Staggered interval comparison over the three-element field

This file treats the linear comparison problem of Sections 2 and 3
of the PTG II paper on time phases. The real-parameter filtrations
are built from interval summands and transported lines. The exact
and independently signed return equations are distinguished.
-/

abbrev K := ZMod 3

inductive Row where
  | X | Y
  deriving DecidableEq, Fintype

open Row

def Row.other : Row → Row
  | X => Y
  | Y => X

@[simp] lemma other_other (r : Row) : r.other.other = r := by cases r <;> rfl

/-- The labels on the two paths share the same two long endpoints. -/
inductive Label (k : ℕ) where
  | left | right
  | short (path : Row) (index : Fin (k+2))
  deriving DecidableEq, Fintype

open Label

/-- An ordered subdivision of [4,10]. The longest step occurs at the end.
No rationality or equal-spacing condition is imposed. -/
structure Calendar (k : ℕ) where
  z : Fin (k+2) → ℝ
  gap : ℝ
  positive : 0 < gap
  small : gap < 2
  start : z 0 = 4
  finish : z (Fin.last (k+1)) = 10
  range : ∀ i, 4 ≤ z i ∧ z i ≤ 10
  advance : ∀ i : Fin (k+1), z i.castSucc < z i.succ ∧ z i.succ ≤ z i.castSucc + gap
  finalStep : z (Fin.last k).castSucc + gap = 10

variable {k : ℕ} (C : Calendar k)

/-- Both real-time displacements of the degree-zero input step. -/
def onset : Row → ℝ
  | X => -10
  | Y => -9

def birth (r : Row) : Label k → ℝ
  | left => if r = X then 0 else 1
  | right => if r = X then 10 else 11
  | short u i => C.z i + (if r = Y then 1 else if u = X then 0 else 2)

def spanTime : Label k → ℝ
  | left => 8
  | right => 8
  | short _ _ => 2

def death (r : Row) (i : Label k) : ℝ := birth C r i + spanTime i

def live (r : Row) (t : ℝ) (i : Label k) : Prop :=
  birth C r i ≤ t ∧ t < death C r i

instance (r : Row) (t : ℝ) (i : Label k) : Decidable (live C r t i) := by
  unfold live
  infer_instance

theorem born_shift (r : Row) (i : Label k) :
    birth C r.other i ≤ birth C r i + 1 := by
  cases i with
  | left => cases r <;> simp [birth, Row.other]
  | right => cases r <;> simp [birth, Row.other] <;> norm_num
  | short u _ => cases r <;> cases u <;> simp [birth, Row.other] <;> linarith

theorem dies_shift (r : Row) (i : Label k) :
    death C r.other i ≤ death C r i + 1 := by
  unfold death
  linarith [born_shift C r i]

theorem inside {r : Row} {t u v : ℝ} {i : Label k}
    (ht : live C r t i) (hv : live C r v i) (htu : t ≤ u) (huv : u ≤ v) :
    live C r u i := ⟨ht.1.trans htu, huv.trans_lt hv.2⟩

abbrev V (k : ℕ) := Label k → K

/-- A point in the current fibre is a vector fixed by this idempotent. -/
def cut (r : Row) (t : ℝ) : V k →ₗ[K] V k where
  toFun v i := if live C r t i then v i else 0
  map_add' v w := by funext i; by_cases hi : live C r t i <;> simp [hi]
  map_smul' a v := by funext i; by_cases hi : live C r t i <;> simp [hi]

lemma cut_apply (r : Row) (t : ℝ) (v : V k) (i : Label k) :
    cut C r t v i = if live C r t i then v i else 0 := rfl

lemma cut_idem (r : Row) (t : ℝ) (v : V k) :
    cut C r t (cut C r t v) = cut C r t v := by
  funext i
  by_cases hi : live C r t i <;> simp [cut_apply, hi]

/-- The transition to a later fibre is truncation. -/
lemma cut_chain (r : Row) {t u v : ℝ} (htu : t ≤ u) (huv : u ≤ v) (w : V k) :
    cut C r v (cut C r u (cut C r t w)) = cut C r v (cut C r t w) := by
  funext i
  by_cases ht : live C r t i
  · by_cases hv : live C r v i
    · simp [cut_apply, inside C ht hv htu huv]
    · simp [cut_apply,hv]
  · simp [cut_apply,ht]

def unitVec (i : Label k) : V k := fun j => if j = i then 1 else 0

def line (r : Row) (t : ℝ) (i : Label k) : V k :=
  cut C r t (unitVec i)

lemma line_self {r : Row} {t : ℝ} {i : Label k} (hi : live C r t i) :
    line C r t i i = 1 := by simp [line, cut_apply, hi, unitVec]

lemma line_off {r : Row} {t : ℝ} {i j : Label k} (hij : i ≠ j) :
    line C r t j i = 0 := by simp [line, cut_apply, unitVec,hij]

lemma line_zero {r : Row} {t : ℝ} {i : Label k} (hi : ¬live C r t i) :
    line C r t i = 0 := by
  funext j
  by_cases h : j = i
  · subst j; simp [line,cut_apply,hi]
  · exact line_off C h

lemma cut_line {r : Row} {t : ℝ} {i : Label k} (hi : live C r t i) (u : ℝ) :
    cut C r u (line C r t i) = line C r u i := by
  have he : line C r t i = unitVec i := by
    funext j
    by_cases h : j = i
    · subst j; simp [line,cut_apply,hi]
    · simp [line,cut_apply,unitVec,h]
  rw [he]
  rfl

inductive Edge (k : ℕ) where
  | first (path : Row)
  | step (path : Row) (index : Fin (k+1))
  | last (path : Row)
  deriving DecidableEq, Fintype

def Edge.src : Edge k → Label k
  | .first _ => left
  | .step u i => short u i.castSucc
  | .last u => short u (Fin.last (k+1))

def Edge.dst : Edge k → Label k
  | .first u => short u 0
  | .step u i => short u i.succ
  | .last _ => right

lemma Edge.different (e : Edge k) : e.src ≠ e.dst := by
  cases e with
  | first _ => simp [Edge.src, Edge.dst]
  | last _ => simp [Edge.src, Edge.dst]
  | step u i =>
    intro h
    have hv : i.castSucc = i.succ := (Label.short.inj h).2
    exact (Nat.succ_ne_self i.val) (congrArg Fin.val hv).symm

def sign (r : Row) : Edge k → K
  | .last Y => if r = X then -1 else 1
  | _ => 1

def begun (r : Row) (t : ℝ) (e : Edge k) : Prop :=
  birth C r e.src ≤ t ∧ birth C r e.dst ≤ t

instance (r : Row) (t : ℝ) (e : Edge k) : Decidable (begun C r t e) := by
  unfold begun
  infer_instance

def mark (r : Row) (t : ℝ) (e : Edge k) : V k :=
  if begun C r t e then line C r t e.src + sign r e • line C r t e.dst else 0

lemma line_forward {r : Row} {t u : ℝ} (htu : t ≤ u) {i : Label k} (hi : birth C r i ≤ t) :
    cut C r u (line C r t i) = line C r u i := by
  by_cases h : live C r t i
  · exact cut_line C h u
  · have hu : ¬ live C r u i := fun k => h ⟨hi, htu.trans_lt k.2⟩
    rw [line_zero C h, line_zero C hu, map_zero]

lemma mark_forward {r : Row} {t u : ℝ} {e : Edge k} (htu : t ≤ u)
    (he : begun C r t e) : cut C r u (mark C r t e) = mark C r u e := by
  let hu : begun C r u e := ⟨he.1.trans htu,he.2.trans htu⟩
  rw [mark, if_pos he, map_add, map_smul, line_forward C htu he.1,
    line_forward C htu he.2,mark,if_pos hu]

/-- The comparison on active fibres is extended by zero on inactive coordinates.
The mark constraints apply to the labelled line generators, not to chosen signs. -/
structure Arrow (r : Row) (s : ℝ) where
  app : ℝ → V k →ₗ[K] V k
  supported : ∀ t v, app t (cut C r t v) = app t v
  lands : ∀ t v, cut C r.other (t+s) (app t v) = app t v
  natural : ∀ t u, t ≤ u → ∀ v,
    app u (cut C r u (cut C r t v)) = cut C r.other (u+s) (app t v)
  single : ∀ t i, ∃ a : K, app t (line C r t i) = a • line C r.other (t+s) i
  marked : ∀ t e, ∃ a : K, app t (mark C r t e) = a • mark C r.other (t+s) e

/-- Either a strict or independently signed return law. -/
def Returns (r : Row) (s : ℝ) (f : Arrow C r s) (g : Arrow C r.other s)
    (a : ℝ → K) : Prop :=
  ∀ t v, g.app (t+s) (f.app t v) = a t • cut C r (t+s+s) (cut C r t v)

/-- Ordinary interleavings of marked linear diagrams. -/
def Strict (s : ℝ) : Prop := 0 ≤ s ∧
  ∃ (f : Arrow C X s) (g : Arrow C Y s),
    Returns C X s f g (fun _ => 1) ∧ Returns C Y s g f (fun _ => 1)

/-- One common sign per source time on all live coordinates. -/
def Signed (s : ℝ) : Prop := 0 ≤ s ∧
  ∃ (f : Arrow C X s) (g : Arrow C Y s) (a b : ℝ → K),
    (∀ t, a t = 1 ∨ a t = -1) ∧ (∀ t, b t = 1 ∨ b t = -1) ∧
    Returns C X s f g a ∧ Returns C Y s g f b
end

section
open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {s t u : ℝ}
/-! ## Extracting constraints from arbitrary linear arrows -/

/-- Matrix coefficient at a specified coordinate of a projected unit vector. -/
def coeff (f : Arrow C r s) (t : ℝ) (j : Label k) : K :=
  f.app t (line C r t j) j

lemma coeff_apply (f : Arrow C r s) {i : Label k}
    (h : live C r.other (t+s) i) :
    f.app t (line C r t i) = coeff f t i • line C r.other (t+s) i := by
  obtain ⟨z,hz⟩ := f.single t i
  have ha : coeff f t i = z := by
    rw [coeff,hz,Pi.smul_apply,line_self C h,smul_eq_mul,mul_one]
  rw [ha,hz]

lemma coeff_move (f : Arrow C r s) {i : Label k} (h : t ≤ u)
    (hl : live C r t i) (ht : live C r.other (u+s) i) :
    coeff f u i = coeff f t i := by
  have hf := f.natural t u h (unitVec i)
  change f.app u (cut C r u (line C r t i)) =
    cut C r.other (u+s) (f.app t (unitVec i)) at hf
  rw [cut_line C hl] at hf
  unfold coeff
  rw [hf,cut_apply,if_pos ht]
  exact (congrFun (f.supported t (unitVec i)) i).symm

/-- At a joint test the coefficients must respect the actual signed line.
This implication is proved by evaluating the image of its generator twice. -/
theorem edge_equation (f : Arrow C r s) {e : Edge k}
    (he : begun C r t e)
    (hx : live C r.other (t+s) e.src) (hy : live C r.other (t+s) e.dst) :
    sign r e * coeff f t e.dst = sign r.other e * coeff f t e.src := by
  obtain ⟨a,ha⟩ := f.marked t e
  have hb : begun C r.other (t+s) e := ⟨hx.1,hy.1⟩
  rw [mark,if_pos he, map_add,map_smul, coeff_apply f hx, coeff_apply f hy,
      mark,if_pos hb] at ha
  have h1 := congrFun ha e.src
  have h2 := congrFun ha e.dst
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, line_self C hx,
    line_off C e.different, mul_zero, add_zero, mul_one] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, line_self C hy,
    line_off C e.different.symm, mul_zero, zero_add, mul_one] at h2
  exact h2.trans (by rw [h1, mul_comm])

lemma product_at_return {f : Arrow C X s} {g : Arrow C Y s} {a : ℝ → K}
    (ret : Returns C X s f g a) {i : Label k}
    (h0 : live C X t i) (h1 : live C Y (t+s) i) (h2 : live C X (t+s+s) i) :
    coeff f t i * coeff g (t+s) i = a t := by
  have e := ret t (unitVec i)
  rw [← f.supported t (unitVec i)] at e
  change g.app (t+s) (f.app t (line C X t i)) = a t • cut C X (t+s+s) (line C X t i) at e
  have h1' : live C X.other (t+s) i := h1
  rw [coeff_apply f h1', map_smul, cut_line C h0] at e
  have h := congrFun e i
  rw [Pi.smul_apply, Pi.smul_apply,line_self C h2,smul_eq_mul,smul_eq_mul,mul_one] at h
  exact h

/-- A delay less than one already fails on the left label at time zero. -/
theorem signed_lower (H : Signed C s) : 1 ≤ s := by
  obtain ⟨hs,f,g,a,b,ha,_,ret,_⟩ := H
  by_contra! hlt
  have h0 : live C X 0 left := by simp [live, birth, death, spanTime]
  have h1 : ¬live C X.other (0+s) left := by
    intro h
    have hf := h.1
    simp [Row.other,birth] at hf
    exact hlt.not_ge hf
  have h2 : live C X (0+s+s) left := by
    simp [live,birth,death,spanTime]
    constructor <;> linarith
  have e := ret 0 (unitVec left)
  rw [← f.supported 0 (unitVec left)] at e
  change g.app (0+s) (f.app 0 (line C X 0 left)) = a 0 • cut C X (0+s+s) (line C X 0 left) at e
  obtain ⟨v,hv⟩ := f.single 0 left
  rw [hv,line_zero C h1, smul_zero,map_zero,cut_line C h0] at e
  have h := congrFun e left
  rw [Pi.zero_apply,Pi.smul_apply,line_self C h2,smul_eq_mul,mul_one] at h
  rcases ha 0 with h'|h'
  · exact zero_ne_one (h.trans h')
  · exact neg_ne_zero.mpr one_ne_zero (h'.symm.trans h.symm)

lemma strict_signed (h : Strict C s) : Signed C s := by
  obtain ⟨hs,f,g,r₁,r₂⟩ := h
  exact ⟨hs,f,g,fun _ => 1,fun _ => 1,fun _ => .inl rfl,fun _ => .inl rfl,r₁,r₂⟩

/-! ## Propagation along the two paths -/

def offset : Row → ℝ
  | X => 0
  | Y => 1

def testAt (C : Calendar k) (r : Row) (i : Fin (k+2)) := C.z i + offset r

lemma born_at (r : Row) (i : Fin (k+2)) :
    birth C r (.short r i) = testAt C r i := by
  cases r <;> simp [birth,testAt,offset]

lemma born_after (r : Row) (i : Fin (k+2)) :
    birth C r.other (.short r i) = testAt C r i + 1 := by
  cases r <;> simp [birth,testAt,offset,Row.other]
  linarith

lemma short_start (r : Row) (i : Fin (k+2)) :
    live C r (testAt C r i) (.short r i) := by
  simp [live,death,spanTime,born_at]

lemma short_lands (r : Row) (i : Fin (k+2)) (hs : 1 ≤ s) (hu : s < 3) :
    live C r.other (testAt C r i + s) (.short r i) := by
  simp only [live,death,spanTime,born_after]
  constructor <;> linarith

lemma prev_lands (r : Row) (i : Fin (k+1)) (hs : 1 ≤ s) (hu : s < 3 - C.gap) :
    live C r.other (testAt C r i.succ + s) (.short r i.castSucc) := by
  simp only [live,death,spanTime,born_after,testAt]
  constructor <;> linarith [(C.advance i).1,(C.advance i).2]

theorem path_constant (f : Arrow C r s) (hs : 1 ≤ s) (hu : s < 3 - C.gap)
    (i : Fin (k+2)) :
    coeff f (testAt C r i) (.short r i) = coeff f (4+offset r) left := by
  induction i using Fin.induction with
  | zero =>
    have hi : testAt C r 0 = 4 + offset r := by rw [testAt,C.start]
    have hb : begun C r (testAt C r 0) (.first r) := by
      change birth C r left ≤ _ ∧ birth C r (short r 0) ≤ _
      rw [born_at,hi]
      cases r <;> simp [birth,offset]
    have hl : live C r.other (testAt C r 0 + s) left := by
      rw [hi]
      cases r <;> simp [live,birth,death,spanTime,offset,Row.other] <;>
        constructor <;> linarith [C.positive]
    have hr := short_lands (C:=C) r 0 hs (by linarith [C.positive])
    have e := edge_equation f (e:=.first r) hb hl hr
    simpa [Edge.src,Edge.dst,sign,hi] using e
  | succ i ih =>
    have hi : testAt C r i.castSucc ≤ testAt C r i.succ :=
      add_le_add_left (C.advance i).1.le _
    have hb : begun C r (testAt C r i.succ) (.step r i) := by
      change birth C r (short r i.castSucc) ≤ _ ∧ birth C r (short r i.succ) ≤ _
      rw [born_at,born_at]
      exact ⟨hi,le_rfl⟩
    have hl := prev_lands r i hs hu
    have hr := short_lands (C:=C) r i.succ hs (by linarith [C.positive])
    have e := edge_equation f (e:=.step r i) hb hl hr
    have e' : coeff f (testAt C r i.succ) (short r i.succ) =
        coeff f (testAt C r i.succ) (short r i.castSucc) := by
      simpa [Edge.src,Edge.dst,sign] using e
    exact e'.trans ((coeff_move f hi (short_start r i.castSucc) hl).trans ih)

theorem path_sign (f : Arrow C r s) (hs : 1 ≤ s) (hu : s < 3 - C.gap) :
    coeff f (10+offset r) right = sign r.other (.last r : Edge k) * coeff f (4+offset r) left := by
  let j := Fin.last (k+1)
  have hi : testAt C r j = 10 + offset r := by rw [testAt,show C.z j = 10 from C.finish]
  have hb : begun C r (testAt C r j) (.last r) := by
    change birth C r (short r j) ≤ _ ∧ birth C r right ≤ _
    rw [born_at,hi]
    cases r <;> simp [birth,offset]
    norm_num
  have hl := short_lands (C:=C) r j hs (by linarith [C.positive])
  have hr : live C r.other (testAt C r j + s) right := by
    rw [hi]
    cases r <;> simp [live,death,birth,spanTime,Row.other,offset] <;>
      constructor <;> linarith [C.positive]
  have e := edge_equation f (e:=.last r) hb hl hr
  have one : sign r (.last r : Edge k) = 1 := by cases r <;> simp [sign]
  change sign r _ * coeff f (testAt C r j) right =
    sign r.other _ * coeff f (testAt C r j) (short r j) at e
  rwa [one,one_mul,path_constant f hs hu j,hi] at e

/-- No strict interleaving exists at any real shift below three minus the gap. -/
theorem strict_lower (H : Strict C s) : 3 - C.gap ≤ s := by
  have hs := signed_lower (strict_signed H)
  by_contra! hu
  have hs' : s < 3 := by linarith [C.positive]
  obtain ⟨_,f,g,ret,_⟩ := H
  have hx : coeff f 10 right = coeff f 4 left := by
    simpa [offset,sign,Row.other] using path_sign f hs hu
  have hy : coeff g 11 right = - coeff g 5 left := by
    have e := path_sign g hs hu
    simp [offset,sign,Row.other] at e
    norm_num at e
    exact e
  have h0 : live C X 0 left := by simp [live,birth,death,spanTime]
  have h1 : live C Y (0+s) left := by
    simp [live,birth,death,spanTime]; constructor <;> linarith
  have h2 : live C X (0+s+s) left := by
    simp [live,birth,death,spanTime]; constructor <;> linarith
  have h10 : live C X 10 right := by norm_num [live,birth,death,spanTime]
  have h11 : live C Y (10+s) right := by
    simp [live,birth,death,spanTime]; constructor <;> linarith
  have h12 : live C X (10+s+s) right := by
    simp [live,birth,death,spanTime]; constructor <;> linarith
  have h4 : live C X.other (4+s) left := by
    simp [live,birth,death,spanTime,Row.other]; constructor <;> linarith
  have h5 : live C Y.other (5+s) left := by
    simp [live,birth,death,spanTime,Row.other]; constructor <;> linarith
  have hR : live C Y 11 right := by
    simp [live,birth,death,spanTime]
  have u := coeff_move f (by norm_num : (0:ℝ) ≤ 4) h0 h4
  have v := coeff_move g (by linarith : 0+s ≤ 5) h1 h5
  have w := coeff_move g (by linarith : 11 ≤ 10+s) hR h12
  have lret : coeff f 0 left * coeff g (0+s) left = 1 :=
    product_at_return ret h0 h1 h2
  have rret : coeff f 10 right * coeff g (10+s) right = 1 :=
    product_at_return ret h10 h11 h12
  rw [hx,u,w,hy,v,mul_neg,lret] at rret
  exact (by decide : (-1:K) ≠ 1) rret
end

section
open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {s t u : ℝ}
/-! ## Natural comparisons by scaling the transmitted coordinates -/

def diagonal (d : V k) : V k →ₗ[K] V k where
  toFun v i := d i * v i
  map_add' v w := by funext i; exact mul_add (d i) (v i) (w i)
  map_smul' a v := by
    funext i
    change d i * (a * v i) = a * (d i * v i)
    exact mul_left_comm _ _ _

def cross (C : Calendar k) (r : Row) (s : ℝ) (d : V k) (t : ℝ) : V k →ₗ[K] V k :=
  (cut C r.other (t+s)).comp ((diagonal d).comp (cut C r t))

theorem cross_apply (d v : V k) (i : Label k) :
    cross C r s d t v i =
      if live C r.other (t+s) i then d i * (if live C r t i then v i else 0) else 0 := rfl

lemma cross_natural (r : Row) (hs : 1 ≤ s) (d : V k) (htu : t ≤ u) (v : V k) :
    cross C r s d u (cut C r u (cut C r t v)) =
      cut C r.other (u+s) (cross C r s d t v) := by
  funext i
  by_cases ht : live C r t i
  · by_cases hv : live C r.other (u+s) i
    · have hu : live C r u i :=
        ⟨ht.1.trans htu, by linarith [hv.2,dies_shift C r i]⟩
      have hz : live C r.other (t+s) i :=
        ⟨by linarith [ht.1, born_shift C r i], by linarith [hv.2]⟩
      simp [cut_apply,cross_apply,ht,hu,hv,hz]
    · simp [cut_apply,cross_apply,hv]
  · simp [cut_apply,cross_apply,ht]

lemma cross_line (r : Row) (hs : 1 ≤ s) (d : V k) (i : Label k) (hh : birth C r i ≤ t) :
    cross C r s d t (line C r t i) = d i • line C r.other (t+s) i := by
  funext j
  by_cases hij : j = i
  · subst j
    by_cases hz : live C r.other (t+s) i
    · have ht : live C r t i := ⟨hh,by linarith [hz.2,dies_shift C r i]⟩
      simp [cross_apply,ht,hz,line_self C ht,line_self C hz]
    · simp [cross_apply,hz,line_zero C hz]
  · simp [cross_apply,line_off C hij]

lemma sign_unit (r : Row) (e : Edge k) : sign r e ≠ 0 := by
  cases e with
  | first _ | step _ _ => simp [sign]
  | last c => cases c <;> cases r <;> simp [sign]

def Respects (C : Calendar k) (r : Row) (s : ℝ) (d : V k) : Prop :=
  ∀ (t : ℝ) (e : Edge k), begun C r t e →
  live C r.other (t+s) e.src → live C r.other (t+s) e.dst →
    sign r e * d e.dst = sign r.other e * d e.src

/-- When a marked line loses one of its two coordinates, its surviving
projection imposes no equation on the remaining coefficient. -/
lemma cross_mark (r : Row) (hs : 1 ≤ s) (d : V k) (h : Respects C r s d)
    (t : ℝ) (e : Edge k) :
    ∃ a : K, cross C r s d t (mark C r t e) = a • mark C r.other (t+s) e := by
  by_cases he : begun C r t e
  · have hh : begun C r.other (t+s) e :=
      ⟨by linarith [he.1,born_shift C r e.src],by linarith [he.2,born_shift C r e.dst]⟩
    rw [mark,if_pos he,map_add,map_smul,cross_line r hs d e.src he.1,
      cross_line r hs d e.dst he.2,smul_smul,mark,if_pos hh]
    by_cases hx : live C r.other (t+s) e.src
    · refine ⟨d e.src, ?_⟩
      by_cases hy : live C r.other (t+s) e.dst
      · rw [smul_add,smul_smul,h t e he hx hy,mul_comm]
      · simp [line_zero C hy]
    · refine ⟨sign r e * d e.dst / sign r.other e, ?_⟩
      rw [line_zero C hx,smul_zero,zero_add,zero_add,smul_smul,
        div_mul_cancel₀ _ (sign_unit r.other e)]
  · exact ⟨0,by rw [mark,if_neg he,map_zero,zero_smul]⟩

def crossing (C : Calendar k) (r : Row) (s : ℝ) (d : V k)
    (hs : 1 ≤ s) (h : Respects C r s d) : Arrow C r s where
  app := cross C r s d
  supported t v := by simp [cross,cut_idem]
  lands t v := by simp [cross,cut_idem]
  natural _ _ htu v := cross_natural r hs d htu v
  single t i := by
    by_cases hb : birth C r i ≤ t
    · exact ⟨_,cross_line r hs d i hb⟩
    · exact ⟨0,by rw [line_zero C (show ¬live C r t i from fun ht => hb ht.1),
                          map_zero,zero_smul]⟩
  marked := cross_mark r hs d h

lemma diagonal_return (hs : 1 ≤ s) (d₁ d₂ : V k)
    (h₁ : Respects C r s d₁) (h₂ : Respects C r.other s d₂)
    (a : ℝ → K)
    (h : ∀ (t : ℝ) (i : Label k), live C r t i → live C r (t+s+s) i →
          d₂ i * d₁ i = a t) :
    Returns C r s (crossing C r s d₁ hs h₁) (crossing C r.other s d₂ hs h₂) a := by
  intro t v
  funext i
  change cross C r.other s d₂ (t+s) (cross C r s d₁ t v) i = _
  rw [cross_apply,cross_apply,other_other, Pi.smul_apply,smul_eq_mul,cut_apply,cut_apply]
  by_cases h0 : live C r t i
  · by_cases h2 : live C r (t+s+s) i
    · have h1 : live C r.other (t+s) i :=
        ⟨by linarith [h0.1,born_shift C r i],
          by have hb := dies_shift C r.other i
             rw [other_other] at hb
             linarith [h2.2]⟩
      simp [h0,h1,h2,← mul_assoc,h t i h0 h2]
    · simp [h2]
  · simp [h0]
end

section
open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {s t u : ℝ}
/-! ## Attaining the two bounds -/

/-- In signed mode the reverse map changes the right long sign. At
strict delays the sign change is moved to the last short coordinate. -/
def weights (r : Row) (strict : Bool) : V k
  | left => 1
  | right => if r = Y ∧ strict = false then -1 else 1
  | short p i =>
    if p = r then
      if r = Y ∧ strict = true ∧ i = Fin.last (k+1) then -1 else 1
    else 0

lemma opposite_path {p : Row} {j : Fin (k+2)} (hs : 1 ≤ s)
    (h0 : birth C r (short p j) ≤ t) (h1 : live C r.other (t+s) (short p j)) : p = r := by
  have H := h1.2
  cases r <;> cases p
  · rfl
  · simp [death,birth,spanTime,Row.other] at h0 H
    linarith
  · simp [death,birth,spanTime,Row.other] at h0 H
    linarith
  · rfl

lemma final_separation {i : Fin (k+1)} (h : i.succ = Fin.last (k+1)) :
    C.z i.castSucc + C.gap = C.z i.succ := by
  have e : i = Fin.last k := by
    apply Fin.ext
    exact Nat.succ.inj (congrArg Fin.val h)
  rw [h,e,C.finish,C.finalStep]

theorem weights_respect (C : Calendar k) (r : Row) (s : ℝ) (strong : Bool)
    (hs : 1 ≤ s) (h : strong = true → 3-C.gap ≤ s) :
    Respects C r s (weights r strong) := by
  intro t e hb hsrc hdst
  cases e with
  | first p =>
    have he : p = r := opposite_path (C:=C) (r:=r) (j:=0) hs hb.2 hdst
    subst p
    cases r <;> simp [sign,Edge.src,Edge.dst,weights]
  | step p i =>
    have he : p = r := opposite_path (C:=C) (r:=r) (j:=i.succ) hs hb.2 hdst
    subst p
    have hstep : strong = true → i.succ ≠ Fin.last (k+1) := by
      intro ht hi
      have hbefore : C.z i.succ + offset r ≤ t := by
        have hb' : birth C r (short r i.succ) ≤ t := hb.2
        rw [born_at] at hb'
        exact hb'
      have hafter : t+s < C.z i.castSucc + offset r + 1 + 2 := by
        have hsrc' : t+s < death C r.other (short r i.castSucc) := hsrc.2
        rw [death,born_after,spanTime] at hsrc'
        exact hsrc'
      linarith [final_separation (C:=C) hi,h ht]
    have hj : i.castSucc ≠ Fin.last (k+1) := Fin.castSucc_ne_last i
    cases strong
    · simp [sign,Edge.src,Edge.dst,weights]
    · simp [sign,Edge.src,Edge.dst,weights,hstep rfl,hj]
  | last p =>
    have he : p = r := opposite_path (C:=C) (r:=r) (j:=Fin.last (k+1)) hs hb.1 hsrc
    subst p
    cases r <;> cases strong <;> simp [sign,Row.other,Edge.src,Edge.dst,weights]

def temporalSign (C : Calendar k) (r : Row) (strong : Bool) (t : ℝ) : K :=
  if strong = false ∧ live C r t right then -1 else 1

lemma time_sign_cases (C : Calendar k) (r : Row) (strong : Bool) (t : ℝ) :
    temporalSign C r strong t = 1 ∨ temporalSign C r strong t = -1 := by
  unfold temporalSign
  split <;> simp

lemma long_disjoint (r : Row) {t : ℝ} (hl : live C r t left) :
    ¬live C r t right := by
  intro hr
  have h1 := hl.2
  have h2 := hr.1
  cases r <;> simp [death,birth,spanTime] at h1 h2 <;> linarith

lemma short_no_return (r p : Row) (hs : 1 ≤ s) (i : Fin (k+2)) (h : live C r t (short p i)) :
    ¬live C r (t+s+s) (short p i) := by
  intro he
  have hh := he.2
  rw [death,spanTime] at hh
  linarith [h.1]

lemma weights_time_sign (C : Calendar k) (r : Row) (strong : Bool) (hs : 1 ≤ s)
    (t : ℝ) (i : Label k) (h0 : live C r t i) (h2 : live C r (t+s+s) i) :
    weights r.other strong i * weights r strong i = temporalSign C r strong t := by
  cases i with
  | left => simp [temporalSign,weights,long_disjoint r h0]
  | right => cases r <;> cases strong <;> simp [temporalSign,weights,Row.other,h0]
  | short p j => exact (short_no_return r p hs j h0 h2).elim

def witness (C : Calendar k) (r : Row) (s : ℝ) (strong : Bool)
    (hs : 1 ≤ s) (h : strong = true → 3-C.gap ≤ s) : Arrow C r s :=
  crossing C r s (weights r strong) hs (weights_respect C r s strong hs h)

theorem witness_returns (C : Calendar k) (r : Row) (s : ℝ) (strong : Bool)
    (hs : 1 ≤ s) (h : strong = true → 3-C.gap ≤ s) :
    Returns C r s (witness C r s strong hs h) (witness C r.other s strong hs h)
      (temporalSign C r strong) :=
  diagonal_return hs _ _ _ _ _ (weights_time_sign C r strong hs)

theorem strict_upper (hs : 3-C.gap ≤ s) : Strict C s := by
  have h : 1 ≤ s := by linarith [C.small]
  have rX := witness_returns C X s true h (fun _ => hs)
  have rY := witness_returns C Y s true h (fun _ => hs)
  have idt (a : Row) : temporalSign C a true = fun _ => 1 := by
    funext u
    simp [temporalSign]
  rw [idt] at rX rY
  exact ⟨by linarith,_,_,rX,rY⟩

theorem signed_upper (hs : 1 ≤ s) : Signed C s := by
  have h : false = true → 3-C.gap ≤ s := by simp
  exact ⟨by linarith, _, _, _, _, time_sign_cases C X false, time_sign_cases C Y false,
    witness_returns C X s false hs h,witness_returns C Y s false hs h⟩
end

section
open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {s t u : ℝ}
/-! ## Exact feasibility and uniform time phases -/

theorem signed_iff (C : Calendar k) (s : ℝ) : Signed C s ↔ 1 ≤ s :=
  ⟨signed_lower,signed_upper⟩

theorem strict_iff (C : Calendar k) (s : ℝ) : Strict C s ↔ 3-C.gap ≤ s :=
  ⟨strict_lower,strict_upper⟩

theorem signed_least (C : Calendar k) : IsLeast {s | Signed C s} 1 :=
  ⟨signed_upper le_rfl,fun _ h => signed_lower h⟩

theorem strict_least (C : Calendar k) : IsLeast {s | Strict C s} (3-C.gap) :=
  ⟨strict_upper le_rfl,fun _ h => strict_lower h⟩

theorem signed_inf (C : Calendar k) : sInf {s | Signed C s} = 1 :=
  (signed_least C).csInf_eq

theorem strict_inf (C : Calendar k) : sInf {s | Strict C s} = 3-C.gap :=
  (strict_least C).csInf_eq

variable {n : ℕ}

def mesh (n : ℕ) : ℝ := 2/(n:ℝ)

lemma mesh_pos (hn : 2 ≤ n) : 0 < mesh n := by
  have : 0 < n := by omega
  unfold mesh
  positivity

lemma mesh_small (hn : 2 ≤ n) : mesh n < 2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [mesh,div_lt_iff₀ (by linarith : 0 < (n:ℝ))]
  linarith

lemma mesh_span (hn : 2 ≤ n) :
    ((3*n:ℕ):ℝ)*mesh n = 6 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mesh]
  push_cast
  field_simp
  norm_num

def uniform (n : ℕ) (hn : 2 ≤ n) : Calendar (3*n-1) where
  z i := 4 + (i.val:ℝ) * mesh n
  gap := mesh n
  positive := mesh_pos hn
  small := mesh_small hn
  start := by simp
  finish := by
    rw [Fin.val_last,show 3*n-1+1=3*n by omega,mesh_span hn]
    norm_num
  range i := by
    have hi : i.val ≤ 3*n := by omega
    have hi' : (i.val:ℝ) ≤ (↑(3*n:ℕ):ℝ) := by exact_mod_cast hi
    have hpos : 0 ≤ (i.val:ℝ)*mesh n := mul_nonneg (Nat.cast_nonneg _) (mesh_pos hn).le
    have hle := mul_le_mul_of_nonneg_right hi' (mesh_pos hn).le
    constructor <;> linarith [mesh_span hn]
  advance i := by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
    constructor <;> linarith [mesh_pos hn]
  finalStep := by
    rw [Fin.val_castSucc,Fin.val_last]
    have h := mesh_span hn
    have h1 : 3*n = (3*n-1)+1 := by omega
    rw [h1,Nat.cast_succ] at h
    linarith

theorem uniform_shift (n : ℕ) (hn : 2 ≤ n) (s : ℝ) :
    (Signed (uniform n hn) s ↔ 1 ≤ s) ∧
    (Strict (uniform n hn) s ↔ 3 - 2/(n:ℝ) ≤ s) :=
  ⟨signed_iff _ _,strict_iff _ _⟩

theorem uniform_distance (n : ℕ) (hn : 2 ≤ n) :
    sInf {s | Signed (uniform n hn) s} = 1 ∧
    sInf {s | Strict (uniform n hn) s} = 3 - 2/(n:ℝ) :=
  ⟨signed_inf _,strict_inf _⟩

theorem three_phase :
    Signed (uniform 3 (by decide)) 1 ∧
    ∀ s : ℝ, Strict (uniform 3 (by decide)) s ↔ 7/3 ≤ s := by
  refine ⟨signed_upper le_rfl,fun s => ?_⟩
  rw [(uniform_shift 3 (by decide) s).2]
  norm_num

theorem four_phase :
    Signed (uniform 4 (by decide)) 1 ∧
    ∀ s : ℝ, Strict (uniform 4 (by decide)) s ↔ 5/2 ≤ s := by
  refine ⟨signed_upper le_rfl,fun s => ?_⟩
  rw [(uniform_shift 4 (by decide) s).2]
  norm_num

theorem exceeds_two : ¬ Strict (uniform 3 (by decide)) 2 :=
  fun h => (by norm_num : ¬ (2:ℝ) ≥ 7/3) ((three_phase.2 2).mp h)
end

section
open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {s t u : ℝ}
/-! ## The breakpoints on the time circle -/

/-- Scheduled cuts of the input, including the entry/exit of the group
regions and the two-unit skeleton changes. The start or change of any
edge mark is a birth or a death of an individual label. -/
def BreakAt (C : Calendar k) (r : Row) (t : ℝ) : Prop :=
  t = onset r ∨ t = offset r + 20 ∨
  (∃ j : ℕ, j ≤ 10 ∧ t = offset r + 2*(j:ℝ)) ∨
  (∃ i : Label k, t = birth C r i ∨ t = death C r i)

def lifts (C : Calendar k) : Set ℝ :=
  {x | ∃ (r : Row) (t : ℝ) (a : ℤ), BreakAt C r t ∧ x = t - offset r + 2*(a:ℝ)}

def phaseSet (C : Calendar k) : Set ℝ := lifts C ∩ Set.Ico 0 2

def HasGap (C : Calendar k) (b : ℝ) : Prop :=
  ∃ t : ℝ, ∀ u ∈ lifts C, t < u → t+b ≤ u

variable {n : ℕ}

lemma mesh_two (hn : 2 ≤ n) : (n:ℝ) * mesh n = 2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mesh]
  field_simp

lemma break_mesh (hn : 2 ≤ n) (r : Row) (t : ℝ) (h : BreakAt (uniform n hn) r t) :
    ∃ z : ℤ, t - offset r = (z:ℝ)*mesh n := by
  have ht := mesh_two hn
  rcases h with rfl|rfl|⟨j,_,rfl⟩|⟨i,hi⟩
  · refine ⟨-5*(n:ℤ),?_⟩
    cases r <;> simp [offset,onset] <;> linarith
  · refine ⟨10*(n:ℤ),?_⟩
    push_cast; linarith
  · refine ⟨(j:ℤ)*n,?_⟩
    push_cast
    rw [mul_assoc,ht]
    ring
  · have birth_mesh : ∃ a : ℤ, birth (uniform n hn) r i - offset r = (a:ℝ)*mesh n := by
      cases i with
      | left =>
        refine ⟨0,?_⟩
        cases r <;> simp [birth,offset]
      | right =>
        refine ⟨5*n,?_⟩
        cases r <;> simp [birth,offset] <;> linarith
      | short p i =>
        cases r <;> cases p
        · refine ⟨2*n+i.val,?_⟩
          simp [birth,offset,uniform]
          linarith
        · refine ⟨3*n+i.val,?_⟩
          simp [birth,offset,uniform]
          linarith
        · refine ⟨2*n+i.val,?_⟩
          simp [birth,offset,uniform]
          linarith
        · refine ⟨2*n+i.val,?_⟩
          simp [birth,offset,uniform]
          linarith
    obtain ⟨a,ha⟩ := birth_mesh
    rcases hi with rfl | rfl
    · exact ⟨a,ha⟩
    · rw [death]
      cases i with
      | left | right =>
        refine ⟨a+4*n,?_⟩
        simp only [spanTime]
        push_cast
        linarith
      | short p i =>
        refine ⟨a+n,?_⟩
        simp only [spanTime]
        push_cast
        linarith

theorem all_lifts (hn : 2 ≤ n) (x : ℝ) :
    x ∈ lifts (uniform n hn) ↔ ∃ z : ℤ, x = (z:ℝ)*mesh n := by
  constructor
  · rintro ⟨r,t,a,h,rfl⟩
    obtain ⟨z,hz⟩ := break_mesh hn r t h
    refine ⟨z+a*n,?_⟩
    push_cast
    rw [add_mul, mul_assoc,mesh_two hn]
    linarith
  · rintro ⟨z,rfl⟩
    have hp : 0 < (n:ℤ) := by omega
    have hr := Int.emod_lt_of_pos z hp
    have hr' := Int.emod_nonneg z hp.ne'
    let i : Fin (3*n-1+2) := ⟨(z%n).toNat,by omega⟩
    refine ⟨X,birth (uniform n hn) X (short X i),z/n-2,
      Or.inr (Or.inr (Or.inr ⟨short X i,.inl rfl⟩)),?_⟩
    have hz : ((z%n:ℤ):ℝ) + (n:ℝ) * ((z/n:ℤ):ℝ) = (z:ℝ) := by
      exact_mod_cast Int.emod_add_mul_ediv z (n:ℤ)
    have hi : (i.val:ℝ) = ((z%n:ℤ):ℝ) := by
      exact_mod_cast (show (i.val:ℤ) = z%n from Int.toNat_of_nonneg hr')
    simp [birth,uniform,offset,hi]
    have h' := congrArg (fun u : ℝ => u * mesh n) hz
    have ht := congrArg (fun u : ℝ => u * ((z/n:ℤ):ℝ)) (mesh_two hn)
    linarith

def phases (n : ℕ) (i : Fin n) : ℝ := (i.val:ℝ)*mesh n

theorem no_phase_repetition (hn : 2 ≤ n) : Function.Injective (phases n) := by
  intro a b h
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ (mesh_pos hn).ne' (show (a.val:ℝ)*mesh n = (b.val:ℝ)*mesh n from h)

theorem phases_exact (hn : 2 ≤ n) :
    phaseSet (uniform n hn) = Set.range (phases n) := by
  ext x
  constructor
  · rintro ⟨hx,hlo,hhi⟩
    obtain ⟨z,rfl⟩ := (all_lifts hn x).mp hx
    have hp : (0:ℝ) ≤ z := by
      by_contra! h
      exact (mul_neg_of_neg_of_pos h (mesh_pos hn)).not_ge hlo
    have hn' : (z:ℝ) < n := by
      exact (mul_lt_mul_iff_left₀ (mesh_pos hn)).mp (by rw [mesh_two hn]; exact hhi)
    have h0 : 0 ≤ z := by exact_mod_cast hp
    have hl : z < (n:ℤ) := by exact_mod_cast hn'
    have hcast : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    exact ⟨⟨z.toNat,by omega⟩, by simp [phases,hcast]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(all_lifts hn _).mpr ⟨j.val, by simp [phases]⟩,
      mul_nonneg (Nat.cast_nonneg _) (mesh_pos hn).le,
      (mul_lt_mul_of_pos_right (show (j.val:ℝ) < n by exact_mod_cast j.isLt)
        (mesh_pos hn)).trans_eq (mesh_two hn)⟩

theorem phase_bijection (hn : 2 ≤ n) :
    Set.BijOn (phases n) Set.univ (phaseSet (uniform n hn)) := by
  rw [phases_exact hn]
  exact ⟨fun i _ => ⟨i,rfl⟩, (no_phase_repetition hn).injOn,
    by rintro _ ⟨i,rfl⟩; exact ⟨i,Set.mem_univ i,rfl⟩⟩

theorem longest_gap (hn : 2 ≤ n) :
    IsGreatest {b | HasGap (uniform n hn) b} (mesh n) := by
  have hp := mesh_pos hn
  constructor
  · refine ⟨0,?_⟩
    intro u hu h
    obtain ⟨z,rfl⟩ := (all_lifts hn u).mp hu
    have hz : (0:ℝ) < z := by
      by_contra! hz
      exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hz hp.le)
    have hz' : 0 < z := by exact_mod_cast hz
    have he : (1:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    simpa using mul_le_mul_of_nonneg_right he hp.le
  · rintro b ⟨t,ht⟩
    let j : ℤ := ⌊t / mesh n⌋
    have h0 : (j:ℝ)*mesh n ≤ t := (le_div_iff₀ hp).mp (Int.floor_le _)
    have h1 : t < ((j:ℝ)+1)*mesh n := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    have h2 := ht _ ((all_lifts hn _).mpr ⟨j+1,rfl⟩)
    push_cast at h2
    linarith [h2 h1]
end

section
namespace PacketTheory

variable {m : ℕ} {L L' L'' : Type}
    [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    [AddCommGroup L''] [Module K L'']
    {U : Fin m → Submodule K L} {U' : Fin m → Submodule K L'}
    {U'' : Fin m → Submodule K L''}

/-! ## Intrinsic recognition of arbitrary labelled subspaces

This section uses the additive notation for the (usually noncommutative)
semidirect product. The quotient is a 2-element factor times increasing
3-primary cyclic groups. We recover the individual marks from the order
filtration of the quotient rather than choosing a triangular matrix.
-/

abbrev H (m : ℕ) := ZMod 2 × ((i : Fin m) → ZMod (3^(i.val+1)))

def bitSign (z : ZMod 2) : K := if z = 0 then 1 else -1

lemma bitSign_add (x y : ZMod 2) : bitSign (x+y) = bitSign x * bitSign y := by
  revert x y
  decide

def red (i : Fin m) : ZMod (3^(i.val+1)) →+* K :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_left _ _) K

abbrev Copies (U : Fin m → Submodule K L) := (i : Fin m) → U i

abbrev D (U : Fin m → Submodule K L) := L × Copies U

def sumMarks (h : H m) (v : Copies U) : L :=
  ∑ i, red i (h.2 i) • ((v i : U i) : L)

lemma sumMarks_add (h h' : H m) (v : Copies U) :
    sumMarks (h+h') v = sumMarks h v + sumMarks h' v := by
  simp [sumMarks,add_smul,Finset.sum_add_distrib]

lemma sumMarks_add_right (h : H m) (v v' : Copies U) :
    sumMarks h (v+v') = sumMarks h v + sumMarks h v' := by
  simp [sumMarks,smul_add,Finset.sum_add_distrib]

lemma sumMarks_smul (h : H m) (v : Copies U) (a : K) :
    sumMarks h (a • v) = a • sumMarks h v := by
  simp only [sumMarks,Finset.smul_sum,Pi.smul_apply,Submodule.coe_smul_of_tower]
  exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

def act (h : H m) (v : D U) : D U :=
  bitSign h.1 • (v.1 + sumMarks h v.2, v.2)

lemma act_zero (v : D U) : act 0 v = v := by
  simp [act,bitSign,sumMarks]

lemma act_zero_right (h : H m) : act h (0 : D U) = 0 := by
  simp [act,sumMarks]

lemma act_add_right (h : H m) (x y : D U) :
    act h (x+y) = act h x + act h y := by
  unfold act
  rw [← smul_add]
  apply congrArg (fun v : D U => bitSign h.1 • v)
  simp only [Prod.fst_add,Prod.snd_add,sumMarks_add_right]
  exact Prod.ext (add_add_add_comm _ _ _ _) rfl

lemma act_add (h h' : H m) (x : D U) : act (h+h') x = act h (act h' x) := by
  simp only [act,Prod.fst_add,bitSign_add,mul_smul,sumMarks_add,
    Prod.smul_fst,Prod.smul_snd,sumMarks_smul]
  simp only [Prod.smul_mk,smul_add,add_assoc]
  rw [add_comm (bitSign h.1 • bitSign h'.1 • sumMarks h x.2)]

/-- The actual semidirect-product group in additive notation. -/
structure Gamma (U : Fin m → Submodule K L) where
  v : D U
  h : H m

namespace Gamma

@[ext] lemma ext {x y : Gamma U} (hv : x.v = y.v) (hh : x.h = y.h) : x = y := by
  cases x;cases y;congr

instance : Zero (Gamma U) := ⟨⟨0,0⟩⟩
instance : Add (Gamma U) := ⟨fun x y => ⟨x.v + act x.h y.v, x.h+y.h⟩⟩
instance : Neg (Gamma U) := ⟨fun x => ⟨-act (-x.h) x.v,-x.h⟩⟩

@[simp] lemma add_v (x y : Gamma U) : (x+y).v = x.v + act x.h y.v := rfl
@[simp] lemma add_h (x y : Gamma U) : (x+y).h = x.h + y.h := rfl
@[simp] lemma zero_v : (0:Gamma U).v = 0 := rfl
@[simp] lemma zero_h : (0:Gamma U).h = 0 := rfl

instance : AddGroup (Gamma U) := AddGroup.ofLeftAxioms
  (fun x y z => by apply ext <;> simp [act_add,act_add_right,add_assoc])
  (fun x => by apply ext <;> simp [act_zero])
  (fun x => by
    apply ext
    · exact neg_add_cancel (act (-x.h) x.v)
    · exact neg_add_cancel _)

instance [Finite L] : Finite (Gamma U) :=
  Finite.of_injective (fun x : Gamma U => (x.v,x.h)) (fun _ _ h => by
    exact ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def inc (v : D U) : Gamma U := ⟨v,0⟩

def liftH (U : Fin m → Submodule K L) (h : H m) : Gamma U := ⟨0,h⟩

lemma inc_add (v w : D U) : inc (v+w) = inc v + inc w := by
  apply ext <;> simp [inc,act_zero]

lemma liftH_add (h h' : H m) : liftH U (h+h') = liftH U h + liftH U h' := by
  apply ext <;> simp [liftH,act_zero_right]

lemma split (x : Gamma U) : x = inc x.v + liftH U x.h := by
  apply ext <;> simp [inc,liftH,act_zero_right]

lemma exchange (v : D U) (h : H m) :
    liftH U h + inc v = inc (act h v) + liftH U h := by
  apply ext <;> simp [liftH,inc,act_zero_right]

def invol (m : ℕ) : H m := (1,0)

lemma invol_act (v : D U) : act (invol m) v = v+v := by
  have h₁ : bitSign 1 = 1+1 := by decide
  have h₂ : sumMarks (invol m) v.2 = 0 := by simp [sumMarks,invol]
  unfold act
  rw [h₂,add_zero,Prod.mk.eta, show (invol m).1 = 1 from rfl,h₁,add_smul,one_smul]

lemma ker_of_inc (f : Gamma U →+ Gamma U') (x : D U) : (f (inc x)).h = 0 := by
  have h := congrArg (fun z => (f z).h) (exchange x (invol m))
  simp only [invol_act,inc_add,map_add,add_h] at h
  have ht : (f (inc x)).h = (f (inc x)).h + (f (inc x)).h :=
    add_left_cancel (h.trans (add_comm _ _))
  exact add_left_cancel ((add_zero (f (inc x)).h).trans ht).symm

def onD (f : Gamma U →+ Gamma U') : D U →+ D U' where
  toFun x := (f (inc x)).v
  map_zero' := by rw [show inc (0:D U) = 0 from rfl,map_zero,zero_v]
  map_add' x y := by rw [inc_add,map_add,add_v,ker_of_inc,act_zero]

def onH (f : Gamma U →+ Gamma U') : H m →+ H m where
  toFun x := (f (liftH U x)).h
  map_zero' := by rw [show liftH U 0 = 0 from rfl,map_zero,zero_h]
  map_add' x y := by rw [liftH_add,map_add,add_h]

lemma onH_eval (f : Gamma U →+ Gamma U') (x : Gamma U) : (f x).h = onH f x.h := by
  calc
    (f x).h = (f (inc x.v + liftH U x.h)).h := congrArg (fun z => (f z).h) (split x)
    _ = _ := by rw [map_add,add_h,ker_of_inc,zero_add];rfl

lemma onD_inc (f : Gamma U →+ Gamma U') (v : D U) : f (inc v) = inc (onD f v) := by
  exact ext rfl (ker_of_inc f v)

lemma onD_comp (g : Gamma U' →+ Gamma U'') (f : Gamma U →+ Gamma U') (v : D U) :
    onD (g.comp f) v = onD g (onD f v) := by
  change (g (f (inc v))).v = _
  rw [onD_inc f v]
  rfl

lemma equivariant (f : Gamma U →+ Gamma U') (h : H m) (v : D U) :
    onD f (act h v) = act (onH f h) (onD f v) := by
  have he := congrArg (fun z => (f z).v) (exchange v h)
  simp only [map_add,add_v,ker_of_inc,act_zero] at he
  change (f (liftH U h)).v + act (onH f h) (onD f v) =
             onD f (act h v) + (f (liftH U h)).v at he
  exact (add_left_cancel (he.trans (add_comm _ _))).symm

end Gamma

end PacketTheory
end

section
namespace PacketTheory

variable {m : ℕ} {L L' L'' : Type}
    [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    [AddCommGroup L''] [Module K L'']
    {U : Fin m → Submodule K L} {U' : Fin m → Submodule K L'}
    {U'' : Fin m → Submodule K L''}

def gen (j : Fin m) : H m := (0,Pi.single j 1)

theorem order_gen (j : Fin m) : (3^(j.val+1):ℕ) • gen j = 0 := by
  apply Prod.ext
  · simp [gen]
  · funext i
    by_cases hi : i=j
    · subst i
      change (3^(j.val+1):ℕ) • (gen j).2 j = 0
      rw [nsmul_eq_mul,gen]
      simp only [Pi.single_eq_same,mul_one]
      exact ZMod.natCast_self _
    · simp [gen,Pi.single_eq_of_ne hi]

lemma sum_gen (i : Fin m) (v : Copies U) : sumMarks (gen i) v = (v i : L) := by
  unfold sumMarks
  rw [Finset.sum_eq_single i]
  · simp [gen]
  · intro j _ h
    simp [gen,Pi.single_eq_of_ne h]
  · simp

lemma add_gen (i : Fin m) (x : D U) :
    act (gen i) x = x + ((x.2 i : L),0) := by
  rw [act,sum_gen]
  apply Prod.ext <;> simp [gen,bitSign]

lemma order_inv {h : H m} {j : ℕ} (hz : (3^j:ℕ) • h = 0) : h.1 = 0 := by
  have hh := congrArg Prod.fst hz
  change (3^j:ℕ) • h.1 = 0 at hh
  rwa [nsmul_eq_mul, Nat.cast_pow, show ((↑(3:ℕ)) : ZMod 2) = 1 from by decide,one_pow,one_mul] at hh

lemma order_exclusion (i : Fin m) {j : ℕ} (hj : j ≤ i.val) {h : H m}
    (hz : (3^j:ℕ) • h = 0) : red i (h.2 i) = 0 := by
  have he : (3^j:ℕ) • h.2 i = 0 := congrFun (congrArg Prod.snd hz) i
  have hn : ((↑((3^j:ℕ)*(h.2 i).val)) : ZMod (3^(i.val+1))) = 0 := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul,he]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hn
  have hd' : 3^j*3 ∣ (3^j:ℕ)*(h.2 i).val := by
    rw [←pow_succ]
    exact (pow_dvd_pow 3 (Nat.succ_le_succ hj)).trans hd
  have hd'' : 3 ∣ (h.2 i).val := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd'
  calc
    red i (h.2 i) = red i (↑(h.2 i).val) := by rw [ZMod.natCast_zmod_val]
    _ = ((↑(h.2 i).val):K) := map_natCast _ _
    _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd''

def isolated (i : Fin m) (v : U i) : D U := (0,Pi.single i v)

lemma isolated_fixed {i : Fin m} (v : U i) {j : ℕ} (hj : j ≤ i.val)
    {h : H m} (hz : (3^j:ℕ) • h = 0) :
    act h (isolated i v) = isolated i v := by
  have ha : sumMarks h (isolated i v).2 = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases H : a=i
    · subst a; rw [order_exclusion i hj hz,zero_smul]
    · simp [isolated,Pi.single_eq_of_ne H]
  rw [act,ha,order_inv hz]
  simp [bitSign]

namespace Gamma

theorem low_parts_vanish (f : Gamma U →+ Gamma U')
    (hf : Function.Injective (onH f)) {i : Fin m} (v : U i) :
    ∀ j : Fin m, j < i → ((onD f (isolated i v)).2 j : L') = 0 := by
  intro j hj
  obtain ⟨h,hh⟩ := Finite.surjective_of_injective hf (gen j)
  have hz : (3^(j.val+1):ℕ) • h = 0 := by
    apply hf
    rw [map_nsmul,hh,order_gen,map_zero]
  have e := equivariant f h (isolated i v)
  rw [hh,isolated_fixed v (show j.val+1 ≤ i.val from hj) hz,add_gen] at e
  have e' := congrArg Prod.fst e
  exact add_left_cancel (e'.symm.trans (add_zero _).symm)

theorem recognized_mark (f : Gamma U →+ Gamma U')
    (hf : Function.Injective (onH f)) (i : Fin m) (v : L) (vok : v ∈ U i) :
    ∃ v' : L', v' ∈ U' i ∧ onD f (v,0) = (v',0) := by
  let x : D U := isolated i ⟨v,vok⟩
  let h := onH f (gen i)
  let y := onD f x
  have hz : (3^(i.val+1):ℕ) • h = 0 := by
    rw [show h = _ from rfl,← map_nsmul,order_gen,map_zero]
  have hm : sumMarks h y.2 ∈ U' i := by
    unfold sumMarks
    rw [Finset.sum_eq_single i]
    · exact (U' i).smul_mem _ (y.2 i).property
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt|hgt
      · have hzero : (y.2 j : L') = 0 := low_parts_vanish f hf ⟨v,vok⟩ j hlt
        rw [hzero, smul_zero]
      · rw [order_exclusion j (show i.val+1 ≤ j.val from hgt) hz,zero_smul]
    · simp
  refine ⟨sumMarks h y.2,hm,?_⟩
  have e := equivariant f (gen i) x
  have xi : (x.2 i : L) = v := by simp [x,isolated]
  rw [add_gen,xi,map_add] at e
  change y + onD f (v,0) = act h y at e
  rw [act,order_inv hz,show bitSign 0 = 1 from rfl,one_smul] at e
  apply add_left_cancel (a:=y)
  rw [e]
  apply Prod.ext <;> simp

def linear (f : Gamma U →+ Gamma U') : L →ₗ[K] L' where
  toFun x := (onD f (x,0)).1
  map_add' x y := by
    rw [show (x+y,(0:Copies U)) = ((x,0):D U) + (y,0) from Prod.ext rfl (zero_add _).symm,
       map_add]
    rfl
  map_smul' a x := by
    rw [show (a • x,(0:Copies U)) = a • ((x,0):D U) from Prod.ext rfl (smul_zero _).symm,
        ZMod.map_smul]
    rfl

theorem linear_preserves (f : Gamma U →+ Gamma U')
    (hf : Function.Injective (onH f)) (i : Fin m) (v : L) (vok : v ∈ U i) :
    linear f v ∈ U' i := by
  obtain ⟨v',h',he⟩ := recognized_mark f hf i v vok
  change (onD f (v,0)).1 ∈ U' i
  rw [he]
  exact h'

end Gamma

end PacketTheory
end

section
namespace PacketTheory

variable {m : ℕ} {L L' L'' : Type}
    [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']
    [AddCommGroup L''] [Module K L'']
    {U : Fin m → Submodule K L} {U' : Fin m → Submodule K L'}
    {U'' : Fin m → Submodule K L''}

/-! ## Transport along marked linear maps -/

def Keeps (U : Fin m → Submodule K L) (U' : Fin m → Submodule K L') (P : L →ₗ[K] L') : Prop :=
  ∀ i x, x ∈ U i → P x ∈ U' i

def copied (P : L →ₗ[K] L') (hp : Keeps U U' P) : D U →ₗ[K] D U' where
  toFun v := (P v.1,fun i => ⟨P (v.2 i),hp i _ (v.2 i).property⟩)
  map_add' x y := by
    apply Prod.ext
    · exact map_add P x.1 y.1
    · funext i; exact Subtype.ext (map_add P _ _)
  map_smul' c x := by
    apply Prod.ext
    · exact map_smul P c _
    · funext i; exact Subtype.ext (map_smul P c _)

lemma copy_act (P : L →ₗ[K] L') (hp : Keeps U U' P) (h : H m) (v : D U) :
    copied P hp (act h v) = act h (copied P hp v) := by
  rw [act,map_smul,act]
  apply congrArg (fun y : D U' => bitSign h.1 • y)
  apply Prod.ext
  · change P (v.1+sumMarks h v.2) = P v.1 + sumMarks h (copied P hp v).2
    rw [map_add,sumMarks,sumMarks,map_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => map_smul P _ _)
  · rfl

def lift (P : L →ₗ[K] L') (hp : Keeps U U' P) : Gamma U →+ Gamma U' where
  toFun x := ⟨copied P hp x.v,x.h⟩
  map_zero' := Gamma.ext (map_zero (copied P hp)) rfl
  map_add' x y := by
    apply Gamma.ext
    · change copied P hp (x.v + act x.h y.v) = copied P hp x.v + act x.h (copied P hp y.v)
      rw [map_add,copy_act]
    · rfl

def main (U : Fin m → Submodule K L) (v : L) : Gamma U := Gamma.inc (v,0)

lemma lift_main (P : L →ₗ[K] L') (hp : Keeps U U' P) (v : L) :
    lift P hp (main U v) = main U' (P v) := by
  apply Gamma.ext
  · apply Prod.ext
    · rfl
    · funext i; exact Subtype.ext (map_zero P)
  · rfl

lemma lift_comp (P : L →ₗ[K] L') (Q : L' →ₗ[K] L'')
    (hp : Keeps U U' P) (hq : Keeps U' U'' Q)
    (R : L →ₗ[K] L'') (hr : Keeps U U'' R)
    (h : ∀ v, Q (P v) = R v) (w : Gamma U) :
    lift Q hq (lift P hp w) = lift R hr w := by
  apply Gamma.ext
  · apply Prod.ext
    · exact h w.v.1
    · funext i; exact Subtype.ext (h (w.v.2 i))
  · rfl

lemma lift_square {L₂ : Type} [AddCommGroup L₂] [Module K L₂]
    {U₂ : Fin m → Submodule K L₂}
    (P : L →ₗ[K] L') (Q : L' →ₗ[K] L'')
    (hp : Keeps U U' P) (hq : Keeps U' U'' Q)
    (P' : L →ₗ[K] L₂) (Q' : L₂ →ₗ[K] L'')
    (hp' : Keeps U U₂ P') (hq' : Keeps U₂ U'' Q')
    (h : ∀ v, Q (P v) = Q' (P' v)) (w : Gamma U) :
    lift Q hq (lift P hp w) = lift Q' hq' (lift P' hp' w) := by
  apply Gamma.ext
  · apply Prod.ext
    · exact h w.v.1
    · funext i; exact Subtype.ext (h (w.v.2 i))
  · rfl

lemma main_add (x y : L) : main U (x+y) = main U x + main U y := by
  apply Gamma.ext
  · change (x+y,(0:Copies U)) = ((x,0):D U)+act 0 (y,0)
    rw [act_zero]
    exact Prod.ext rfl (zero_add _).symm
  · exact (zero_add _).symm

lemma main_zero (U : Fin m → Submodule K L) : main U 0 = 0 := rfl

lemma main_intro (f : Gamma U →+ Gamma U') (x : L)
    (hs : ∃ y : L', f (main U x) = main U' y) :
    f (main U x) = main U' (Gamma.linear f x) := by
  obtain ⟨y,hy⟩ := hs
  have he : Gamma.linear f x = y := congrArg (fun z => z.v.1) hy
  rw [he,hy]

lemma main_mark (f : Gamma U →+ Gamma U') (hf : Function.Injective (Gamma.onH f))
    {x : L} {i : Fin m} (hx : x ∈ U i) :
    f (main U x) = main U' (Gamma.linear f x) := by
  obtain ⟨y,_,he⟩ := Gamma.recognized_mark f hf i x hx
  apply main_intro
  refine ⟨y,?_⟩
  unfold main
  rw [Gamma.onD_inc,he]

lemma main_sum {ι : Type} (S : Finset ι) (v : ι → L) (f : Gamma U →+ Gamma U')
    (hf : Function.Injective (Gamma.onH f))
    (hm : ∀ i, ∃ j, v i ∈ U j) :
    f (main U (∑ i ∈ S, v i)) = main U' (Gamma.linear f (∑ i ∈ S, v i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [main_zero]
  | @insert a S h ih =>
    obtain ⟨j,hj⟩ := hm a
    rw [Finset.sum_insert h, main_add, map_add, map_add,main_add,
      main_mark f hf hj,ih]

end PacketTheory
end

section
namespace PacketTheory

open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {t u s : ℝ}

/-! ## The group stages of the time diagrams -/

abbrev Tag (k : ℕ) := Label k ⊕ Edge k
abbrev tagCount (k : ℕ) := Fintype.card (Tag k)

def index (k : ℕ) : Tag k ≃ Fin (tagCount k) := Fintype.equivFin _

def readMark (C : Calendar k) (r : Row) (t : ℝ) : Tag k → V k
  | .inl i => line C r t i
  | .inr e => mark C r t e

def marks (C : Calendar k) (r : Row) (t : ℝ) (i : Fin (tagCount k)) : Submodule K (V k) :=
  Submodule.span K {readMark C r t ((index k).symm i)}

lemma mem_marks {w : V k} (a : Tag k) :
    w ∈ marks C r t (index k a) ↔ ∃ x : K, w = x • readMark C r t a := by
  simp only [marks,Equiv.symm_apply_apply,Submodule.mem_span_singleton]
  exact exists_congr (fun _ => eq_comm)

lemma read_mem (a : Tag k) : readMark C r t a ∈ marks C r t (index k a) :=
  (mem_marks a).mpr ⟨1,(one_smul K _).symm⟩

lemma keeps_marks {r' : Row} {v : ℝ} (P : V k →ₗ[K] V k)
    (h : ∀ a, ∃ c : K, P (readMark C r t a) = c • readMark C r' v a) :
    Keeps (marks C r t) (marks C r' v) P := by
  intro i x hx
  obtain ⟨a,rfl⟩ := (index k).surjective i
  obtain ⟨c,rfl⟩ := (mem_marks a).mp hx
  obtain ⟨d,hd⟩ := h a
  exact (mem_marks a).mpr ⟨c*d, by rw [map_smul,hd,smul_smul]⟩

lemma fixed_mark (C : Calendar k) (r : Row) (t : ℝ) (a : Tag k) :
    cut C r t (readMark C r t a) = readMark C r t a := by
  cases a with
  | inl i => exact cut_idem C r t _
  | inr e =>
    by_cases h : begun C r t e
    · exact mark_forward C le_rfl h
    · simp [readMark,mark,h]

lemma fixed_mem {i : Fin (tagCount k)} {v : V k} (h : v ∈ marks C r t i) :
    cut C r t v = v := by
  obtain ⟨a,rfl⟩ := (index k).surjective i
  obtain ⟨c,rfl⟩ := (mem_marks a).mp h
  rw [map_smul,fixed_mark]

lemma arrow_keeps (a : Arrow C r s) (t : ℝ) :
    Keeps (marks C r t) (marks C r.other (t+s)) (a.app t) := by
  apply keeps_marks
  rintro (i|e)
  · exact a.single t i
  · exact a.marked t e

def move (C : Calendar k) (r : Row) (t u : ℝ) : V k →ₗ[K] V k :=
  (cut C r u).comp (cut C r t)

lemma move_keeps (C : Calendar k) (r : Row) (h : t ≤ u) :
    Keeps (marks C r t) (marks C r u) (move C r t u) := by
  apply keeps_marks
  intro a
  rw [move,LinearMap.comp_apply,fixed_mark]
  cases a with
  | inl i =>
    by_cases hi : birth C r i ≤ t
    · exact ⟨1, by rw [one_smul];exact line_forward C h hi⟩
    · exact ⟨0,by rw [zero_smul,readMark,line_zero C (show ¬live C r t i from
                               fun ht => hi ht.1),map_zero]⟩
  | inr e =>
    by_cases he : begun C r t e
    · exact ⟨1,by rw [one_smul];exact mark_forward C h he⟩
    · exact ⟨0,by simp [readMark,mark,he]⟩

def active (r : Row) (t : ℝ) : Prop := offset r ≤ t ∧ t < offset r + 20

instance (r : Row) (t : ℝ) : Decidable (active r t) := by unfold active;infer_instance

lemma live_active {i : Label k} (h : live C r t i) : active r t := by
  obtain ⟨h₁,h₂⟩ := h
  unfold active
  cases i with
  | left | right => cases r <;> simp [birth,death,spanTime,offset] at * <;>
      constructor <;> linarith
  | short p i =>
    have lo := (C.range i).1
    have hi := (C.range i).2
    cases r <;> cases p <;> simp [birth,death,spanTime,offset] at * <;>
      constructor <;> linarith

lemma cut_outside (C : Calendar k) (h : ¬active r t) (v : V k) :
    cut C r t v = 0 := by
  funext i
  rw [cut_apply, if_neg (fun hh => h (live_active hh))]
  rfl

lemma earlier_active (hs : 1 ≤ s) (h : t ≤ u) (h0 : active r t)
    (h1 : active r.other (u+s)) : active r u ∧ active r.other (t+s) := by
  obtain ⟨h₀,_⟩ := h0
  obtain ⟨_,h₁⟩ := h1
  cases r <;> simp only [Row.other,offset,active] at * <;> exact
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma active_middle (hs : 1 ≤ s) (h0 : active r t)
    (h1 : active r (t+s+s)) : active r.other (t+s) := by
  obtain ⟨h₀,_⟩ := h0
  obtain ⟨_,h₁⟩ := h1
  cases r <;> simp only [Row.other,offset,active] at * <;>
    constructor <;> linarith

abbrev Stage (C : Calendar k) (r : Row) (t : ℝ) := Gamma (marks C r t)

/-- An idempotent presentation of the group. The actual group is the image
of the self-map. It is trivial off the group interval. The ambient groups
use one coordinate for every label, even when the interval has expired. -/
def go (C : Calendar k) (r : Row) {t u : ℝ} (h : t ≤ u) :
    Stage C r t →+ Stage C r u :=
  if active r t ∧ active r u then lift _ (move_keeps C r h) else 0

lemma go_h (h : t ≤ u) (h0 : active r t) (h1 : active r u) (v : Stage C r t) :
    (go C r h v).h = v.h := by
  rw [go,if_pos ⟨h0,h1⟩]
  rfl

lemma go_v (h : t ≤ u) (v : Stage C r t) :
    (go C r h v).v.1 = cut C r u (cut C r t v.v.1) := by
  by_cases hh : active r t ∧ active r u
  · rw [go,if_pos hh]
    rfl
  · rw [go,if_neg hh,AddMonoidHom.zero_apply,Gamma.zero_v, Prod.fst_zero]
    rcases not_and_or.mp hh with ha|hb
    · rw [cut_outside C ha,map_zero]
    · rw [cut_outside C hb]

lemma go_main (h : t ≤ u) (v : V k) :
    go C r h (main (marks C r t) v) =
        main (marks C r u) (cut C r u (cut C r t v)) := by
  by_cases hh : active r t ∧ active r u
  · rw [go,if_pos hh,lift_main]
    rfl
  · rw [go,if_neg hh,AddMonoidHom.zero_apply]
    rcases not_and_or.mp hh with ha|hb
    · rw [cut_outside C ha,map_zero,main_zero]
    · rw [cut_outside C hb,main_zero]

lemma go_comp {w : ℝ} (h : t ≤ u) (l : u ≤ w) (v : Stage C r t) :
    go C r l (go C r h v) = go C r (h.trans l) v := by
  by_cases hh : active r t ∧ active r w
  · have hu : active r u := ⟨hh.1.1.trans h,l.trans_lt hh.2.2⟩
    rw [go, go, go, if_pos ⟨hu,hh.2⟩, if_pos ⟨hh.1,hu⟩, if_pos hh]
    apply lift_comp
    intro v
    simp [move,cut_idem,cut_chain C r h l]
  · rw [go, go, go, if_neg hh]
    rcases not_and_or.mp hh with ha|hb
    · simp [ha]
    · simp [hb]

/-- The image is described without choosing a noncanonical basis of a mark. -/
theorem fixed_group_iff (v : Stage C r t) :
    go C r (le_refl t) v = v ↔ (active r t ∧ cut C r t v.v.1 = v.v.1) ∨ v = 0 := by
  constructor
  · intro h
    by_cases ha : active r t
    · left
      have h' := go_v (C:=C) (r:=r) (le_refl t) v
      rw [h,cut_idem] at h'
      exact ⟨ha,h'.symm⟩
    · right;simpa [go,ha] using h.symm
  · rintro (⟨ha,hv⟩|rfl)
    · rw [go,if_pos ⟨ha,ha⟩]
      apply Gamma.ext
      · apply Prod.ext
        · exact (cut_idem C r t v.v.1).trans hv
        · funext i
          apply Subtype.ext
          have e := fixed_mem (v.v.2 i).property
          exact (cut_idem C r t (v.v.2 i)).trans e
      · rfl
    · exact map_zero _

end PacketTheory
end

section
namespace PacketTheory

open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {t u s : ℝ}

/-! ## Arbitrary group morphisms force the marked comparisons -/

/-- Morphisms on the images of the self-projections, expressed on ambient
groups. These are determined by their restrictions to the actual images. -/
structure Shift (C : Calendar k) (r : Row) (s : ℝ) where
  app : ∀ t, Stage C r t →+ Stage C r.other (t+s)
  source : ∀ t v, app t (go C r (le_refl t) v) = app t v
  target : ∀ t v, go C r.other (le_refl (t+s)) (app t v) = app t v
  natural : ∀ t u (h : t ≤ u) v,
    app u (go C r h v) = go C r.other (add_le_add_left h s) (app t v)

lemma twice_shift (hs : 0 ≤ s) (t : ℝ) : t ≤ t+s+s := by linarith

def back (r : Row) (v : Stage C r.other.other t) : Stage C r t := by
  cases r <;> exact v

@[simp] lemma back_h (v : Stage C r.other.other t) : (back r v).h = v.h := by cases r <;> rfl

@[simp] lemma back_v (v : Stage C r.other.other t) : (back r v).v.1 = v.v.1 := by cases r <;> rfl

def GReturn (hs : 0 ≤ s) (f : Shift C r s) (g : Shift C r.other s) : Prop :=
  ∀ t v, back r (g.app (t+s) (f.app t v)) = go C r (twice_shift hs t) v

/-- The conjugator may depend on time. It must be common to all the
elements of the source at that time. -/
def InnerReturn (hs : 0 ≤ s) (f : Shift C r s) (g : Shift C r.other s) : Prop :=
  ∀ t, ∃ c : Stage C r (t+s+s), ∀ v,
    back r (g.app (t+s) (f.app t v)) + c = c + go C r (twice_shift hs t) v

def GroupStrict (C : Calendar k) (s : ℝ) : Prop :=
  ∃ (hs : 0 ≤ s) (f : Shift C X s) (g : Shift C Y s),
    GReturn hs f g ∧ GReturn hs g f

def GroupInner (C : Calendar k) (s : ℝ) : Prop :=
  ∃ (hs : 0 ≤ s) (f : Shift C X s) (g : Shift C Y s),
    InnerReturn hs f g ∧ InnerReturn hs g f

lemma GReturn.inner {hs : 0 ≤ s} {f : Shift C r s} {g : Shift C r.other s}
    (ret : GReturn hs f g) : InnerReturn hs f g :=
  fun t => ⟨0,fun v => by rw [ret,add_zero,zero_add]⟩

lemma GroupStrict.inner (h : GroupStrict C s) : GroupInner C s := by
  obtain ⟨hs,f,g,ha,hb⟩ := h
  exact ⟨hs,f,g,ha.inner,hb.inner⟩

lemma Shift.off (f : Shift C r s) (h : ¬(active r t ∧ active r.other (t+s))) :
    f.app t = 0 := by
  apply AddMonoidHom.ext
  intro v
  rcases not_and_or.mp h with h1|h2
  · rw [←f.source t v]
    simp [go,h1]
  · rw [←f.target t v]
    simp [go,h2]

lemma InnerReturn.left_inverse {hs : 0 ≤ s} {f : Shift C r s} {g : Shift C r.other s}
    (ret : InnerReturn hs f g) (h0 : active r t) (h2 : active r (t+s+s)) :
    Function.LeftInverse (Gamma.onH (g.app (t+s))) (Gamma.onH (f.app t)) := by
  intro x
  obtain ⟨c,hc⟩ := ret t
  have eh := congrArg (fun z : Stage C r (t+s+s) => z.h) (hc (Gamma.liftH _ x))
  rw [Gamma.add_h,Gamma.add_h,back_h,go_h _ h0 h2,Gamma.onH_eval (g.app _)] at eh
  exact add_right_cancel (eh.trans (add_comm _ _))

lemma group_inner_lower (h : GroupInner C s) : 1 ≤ s := by
  obtain ⟨hs,f,g,hf,_⟩ := h
  by_contra! hlt
  have hx : active X 0 := by simp [active,offset]
  have hy : ¬ active X.other (0+s) := by
    simp [active,offset,Row.other]
    intro ha;exact (hlt.not_ge ha).elim
  have h2 : active X (0+s+s) := ⟨by change (0:ℝ) ≤ _;linarith,by
      change _ < (0:ℝ)+20;linarith⟩
  have hinj := (hf.left_inverse hx h2).injective
  have he : Gamma.invol (tagCount k) = (0 : H (tagCount k)) := by
    apply hinj
    change (f.app 0 _).h = (f.app 0 _).h
    rw [f.off (t:=0) (fun hh => hy hh.2)]
    rfl
  exact (one_ne_zero : (1:ZMod 2) ≠ 0) (congrArg Prod.fst he)

lemma quot_const (f : Shift C r s) (h : t ≤ u)
    (a : active r t) (b : active r u) (a' : active r.other (t+s))
    (b' : active r.other (u+s)) :
    Gamma.onH (f.app u) = Gamma.onH (f.app t) := by
  apply AddMonoidHom.ext
  intro x
  have he := congrArg Gamma.h (f.natural t u h (Gamma.liftH _ x))
  rw [go_h _ a' b',Gamma.onH_eval (f.app u),go_h _ a b] at he
  exact he

lemma quotient_inj {hs : 0 ≤ s} {f : Shift C r s} {g : Shift C r.other s}
    (ret : GReturn hs f g) (h1 : 1 ≤ s) (hu : s < 3)
    (h : active r t ∧ active r.other (t+s)) :
    Function.Injective (Gamma.onH (f.app t)) := by
  have he : active r (offset r) := ⟨le_rfl,by linarith⟩
  have ht : active r (offset r+s+s) := ⟨by linarith,by linarith⟩
  rw [quot_const f h.1.1 he h.1 (active_middle h1 he ht) h.2]
  exact (ret.inner.left_inverse he ht).injective

lemma project_lands (f : Shift C r s) (t : ℝ) (v : V k) :
    cut C r.other (t+s) (Gamma.linear (f.app t) v) = Gamma.linear (f.app t) v := by
  have h := go_v (le_refl (t+s)) (f.app t (main _ v))
  rw [cut_idem,f.target] at h
  exact h.symm

lemma project_support (f : Shift C r s) (t : ℝ) (v : V k) :
    Gamma.linear (f.app t) (cut C r t v) = Gamma.linear (f.app t) v := by
  have h := f.source t (main _ v)
  rw [go_main,cut_idem] at h
  exact congrArg (fun a => a.v.1) h

lemma project_natural (f : Shift C r s) (t u : ℝ) (h : t ≤ u) (v : V k) :
    Gamma.linear (f.app u) (cut C r u (cut C r t v)) =
      cut C r.other (u+s) (Gamma.linear (f.app t) v) := by
  have he := congrArg (fun a => a.v.1) (f.natural t u h (main _ v))
  rw [go_main,go_v] at he
  change _ = cut C r.other (u+s) (cut C r.other (t+s) (Gamma.linear (f.app t) v)) at he
  rw [project_lands] at he
  exact he

lemma project_keeps {hs : 0 ≤ s} {f : Shift C r s} {g : Shift C r.other s}
    (ret : GReturn hs f g) (h1 : 1 ≤ s) (hu : s < 3) (t : ℝ) (a : Tag k) :
    ∃ c : K, Gamma.linear (f.app t) (readMark C r t a) =
      c • readMark C r.other (t+s) a := by
  by_cases h : active r t ∧ active r.other (t+s)
  · exact (mem_marks a).mp (Gamma.linear_preserves _ (quotient_inj ret h1 hu h)
      _ _ (read_mem a))
  · rw [f.off h]
    exact ⟨0,by rw [zero_smul]; rfl⟩

def recover {hs : 0 ≤ s} (f : Shift C r s) {g : Shift C r.other s}
    (ret : GReturn hs f g) (h1 : 1 ≤ s) (hu : s < 3) : Arrow C r s where
  app t := Gamma.linear (f.app t)
  supported := project_support f
  lands := project_lands f
  natural := project_natural f
  single t i := project_keeps ret h1 hu t (.inl i)
  marked t e := project_keeps ret h1 hu t (.inr e)

lemma basisSum (C : Calendar k) (r : Row) (t : ℝ) (v : V k) :
    ∑ i, v i • line C r t i = cut C r t v := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · by_cases h : live C r t j
    · simp [cut_apply,h,line_self C h]
    · simp [line_zero C h,cut_apply,h]
  · intro i _ hi
    simp [line_off C hi.symm]
  · simp

lemma project_main {hs : 0 ≤ s} {f : Shift C r s} {g : Shift C r.other s}
    (ret : GReturn hs f g) (h1 : 1 ≤ s) (hu : s < 3) (t : ℝ) (v : V k) :
    f.app t (main _ v) = main _ (Gamma.linear (f.app t) v) := by
  by_cases h : active r t ∧ active r.other (t+s)
  · rw [←project_support f t v, ←f.source t (main _ v),go_main,cut_idem,←basisSum]
    apply main_sum _ _ _ (quotient_inj ret h1 hu h)
    intro i
    exact ⟨index k (.inl i),(mem_marks _).mpr ⟨v i,rfl⟩⟩
  · rw [f.off h];rfl

lemma recover_returns {hs : 0 ≤ s} {f : Shift C r s} {g : Shift C r.other s}
    (ret : GReturn hs f g) {l : Shift C r.other.other s}
    (ret' : GReturn hs g l) (h1 : 1 ≤ s) (hu : s < 3) :
    Returns C r s (recover f ret h1 hu) (recover g ret' h1 hu) (fun _ => 1) := by
  intro t v
  rw [one_smul]
  have he := ret t (main _ v)
  rw [project_main ret h1 hu,go_main] at he
  have e := congrArg (fun z => z.v.1) he
  rw [back_v] at e
  exact e

/-- No diagonal or splitting hypothesis is imposed on group homomorphisms. -/
theorem group_lower (h : GroupStrict C s) : 3-C.gap ≤ s := by
  have h1 := group_inner_lower h.inner
  by_contra! hu
  have h3 : s < 3 := by linarith [C.positive]
  obtain ⟨hs,f,g,hf,hg⟩ := h
  have h' : Strict C s :=
    ⟨hs, recover f hf h1 h3, recover g hg h1 h3,
      recover_returns hf hg h1 h3,recover_returns hg hf h1 h3⟩
  exact hu.not_ge (strict_lower h')

end PacketTheory
end

section
namespace PacketTheory

open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {t u s : ℝ}

/-! ## Attainment on actual groups -/

def induced (f : Arrow C r s) (t : ℝ) :
    Stage C r t →+ Stage C r.other (t+s) :=
  if active r t ∧ active r.other (t+s) then lift _ (arrow_keeps f t) else 0

lemma induced_source (f : Arrow C r s) (t : ℝ) (v : Stage C r t) :
    induced f t (go C r (le_refl t) v) = induced f t v := by
  by_cases h : active r t ∧ active r.other (t+s)
  · rw [induced,go,if_pos h,if_pos ⟨h.1,h.1⟩]
    apply lift_comp
    intro w
    simp [move,f.supported]
  · simp [induced,h]

lemma induced_target (f : Arrow C r s) (t : ℝ) (v : Stage C r t) :
    go C r.other (le_refl (t+s)) (induced f t v) = induced f t v := by
  by_cases h : active r t ∧ active r.other (t+s)
  · rw [induced,go,if_pos ⟨h.2,h.2⟩,if_pos h]
    apply lift_comp
    intro w
    simp [move,f.lands]
  · simp [induced,h]

lemma induced_natural (hs : 1 ≤ s) (f : Arrow C r s) (t u : ℝ) (h : t ≤ u)
    (v : Stage C r t) :
    induced f u (go C r h v) = go C r.other (add_le_add_left h s) (induced f t v) := by
  by_cases he : active r t ∧ active r.other (u+s)
  · obtain ⟨hu,ht⟩ := earlier_active hs h he.1 he.2
    rw [induced,go,go,induced,if_pos ⟨hu,he.2⟩,if_pos ⟨he.1,hu⟩,if_pos ⟨ht,he.2⟩,if_pos ⟨he.1,ht⟩]
    apply lift_square
    intro w
    simp only [move,LinearMap.comp_apply,f.natural t u h,f.lands]
  · rcases not_and_or.mp he with ht|hu
    · simp [induced,go,ht]
    · simp [induced,go,hu]

def promote (hs : 1 ≤ s) (f : Arrow C r s) : Shift C r s where
  app := induced f
  source := induced_source f
  target := induced_target f
  natural := induced_natural hs f

lemma promote_return {f : Arrow C r s} {g : Arrow C r.other s} (hs : 1 ≤ s)
    (ret : Returns C r s f g (fun _ => 1)) (h0 : 0 ≤ s) :
    GReturn h0 (promote hs f) (promote hs g) := by
  intro t v
  change back r (induced g (t+s) (induced f t v)) = _
  by_cases h : active r t ∧ active r (t+s+s)
  · have hmid := active_middle hs h.1 h.2
    cases r <;> rw [induced,induced,go,if_pos ⟨hmid,h.2⟩,if_pos ⟨h.1,hmid⟩,if_pos h]
    · exact lift_comp _ _ _ _ _ _ (fun w => (ret t w).trans (one_smul K _)) v
    · exact lift_comp _ _ _ _ _ _ (fun w => (ret t w).trans (one_smul K _)) v
  · rcases not_and_or.mp h with ha|hb
    · cases r <;> simp [back,induced,go,ha] <;> rfl
    · cases r <;> simp [back,induced,go,hb] <;> rfl

/-- Conjugating by the binary generator reverses the entire sign of the
normal coordinate, including each individual copy. -/
lemma lift_signed {m : ℕ} {U U' U'' : Fin m → Submodule K (V k)}
    {P Q R : V k →ₗ[K] V k}
    (hp : Keeps U U' P) (hq : Keeps U' U'' Q) (hr : Keeps U U'' R) (a : K)
    (ha : a = 1 ∨ a = -1)
    (h : ∀ v, Q (P v) = a • R v) :
    ∃ c : Gamma U'', ∀ w : Gamma U,
      lift Q hq (lift P hp w) + c = c + lift R hr w := by
  rcases ha with rfl|rfl
  · exact ⟨0,fun w => by
      rw [add_zero,zero_add]
      exact lift_comp _ _ _ _ _ _ (fun v => (h v).trans (one_smul K _)) w⟩
  · let c := Gamma.liftH U'' (Gamma.invol m)
    refine ⟨c,?_⟩
    intro w
    apply Gamma.ext
    · rw [Gamma.add_v,Gamma.add_v]
      change copied Q hq (copied P hp w.v) + act w.h (0:D U'') =
              0 + act (Gamma.invol m) (copied R hr w.v)
      rw [act_zero_right, add_zero,zero_add,Gamma.invol_act]
      have key (x : V k) : Q (P x) = R x + R x := by
        rw [h,show (-1:K) = 1+1 from by decide,add_smul,one_smul]
      apply Prod.ext
      · exact key _
      · funext i
        exact Subtype.ext (key _)
    · exact add_comm w.h _

set_option maxHeartbeats 800000 in
lemma promote_inner {f : Arrow C r s} {g : Arrow C r.other s} (hs : 1 ≤ s)
    {a : ℝ → K} (ha : ∀ t, a t = 1 ∨ a t = -1)
    (ret : Returns C r s f g a) (h0 : 0 ≤ s) :
    InnerReturn h0 (promote hs f) (promote hs g) := by
  intro t
  change ∃ c : Stage C r (t+s+s), ∀ v,
      back r (induced g (t+s) (induced f t v)) + c = c + go C r (twice_shift h0 t) v
  by_cases h : active r t ∧ active r (t+s+s)
  · have hmid := active_middle hs h.1 h.2
    have hinit : active r t ∧ active r.other (t+s) := ⟨h.1,hmid⟩
    have hend : active r.other (t+s) ∧ active r.other.other (t+s+s) := by
      rw [other_other]; exact ⟨hmid,h.2⟩
    simp only [induced,go,if_pos hend,if_pos hinit,if_pos h]
    cases r
    · exact lift_signed (arrow_keeps f t) (arrow_keeps g (t+s))
        (move_keeps C X (twice_shift h0 t)) (a t) (ha t) (ret t)
    · exact lift_signed (arrow_keeps f t) (arrow_keeps g (t+s))
        (move_keeps C Y (twice_shift h0 t)) (a t) (ha t) (ret t)
  · refine ⟨0,?_⟩
    intro v
    rcases not_and_or.mp h with ht|hu
    · cases r <;> simp [induced,go,ht,back] <;> rfl
    · cases r <;> simp [induced,go,hu,back] <;> rfl

theorem group_strict_iff (C : Calendar k) (s : ℝ) : GroupStrict C s ↔ 3-C.gap ≤ s := by
  refine ⟨group_lower,?_⟩
  intro h
  obtain ⟨hs,f,g,hf,hg⟩ := strict_upper h
  have h1 : 1 ≤ s := by linarith [C.small]
  exact ⟨hs,promote h1 f,promote h1 g,promote_return h1 hf hs,promote_return h1 hg hs⟩

theorem group_inner_iff (C : Calendar k) (s : ℝ) : GroupInner C s ↔ 1 ≤ s := by
  refine ⟨group_inner_lower,?_⟩
  intro h
  obtain ⟨hs,f,g,a,b,ha,hb,hf,hg⟩ := signed_upper (C:=C) h
  exact ⟨hs,promote h f,promote h g,promote_inner h ha hf hs,promote_inner h hb hg hs⟩

theorem group_distance (n : ℕ) (hn : 2 ≤ n) :
    sInf {s | GroupInner (uniform n hn) s} = 1 ∧
    sInf {s | GroupStrict (uniform n hn) s} = 3-2/(n:ℝ) := by
  have he₁ : {s | GroupInner (uniform n hn) s} = {s | Signed (uniform n hn) s} := by
    ext; simp only [Set.mem_setOf_eq,group_inner_iff,signed_iff]
  have he₂ : {s | GroupStrict (uniform n hn) s} = {s | Strict (uniform n hn) s} := by
    ext; simp only [Set.mem_setOf_eq,group_strict_iff,strict_iff]
  rw [he₁,he₂]
  exact uniform_distance n hn

end PacketTheory
end

section
namespace PacketTheory

open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {t u s : ℝ}

/-! ## Actual finite groups and unpadded comparisons -/

def fixed (C : Calendar k) (r : Row) (t : ℝ) : AddSubgroup (Stage C r t) where
  carrier := {v | go C r (le_refl t) v = v}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by
    change go C r (le_refl t) a = a at ha
    change go C r (le_refl t) b = b at hb
    change go C r (le_refl t) (a+b) = _
    rw [map_add,ha,hb]
  neg_mem' {a} ha := by
    change go C r (le_refl t) a = a at ha
    change go C r (le_refl t) (-a) = _
    rw [map_neg,ha]

abbrev Fibre (C : Calendar k) (r : Row) (t : ℝ) := ↥(fixed C r t)

theorem fibre_finite (C : Calendar k) (r : Row) (t : ℝ) : Finite (Fibre C r t) :=
  inferInstance

theorem fibre_inactive (C : Calendar k) (h : ¬active r t) : Subsingleton (Fibre C r t) := by
  have e (v : Fibre C r t) : v.val = 0 :=
    ((fixed_group_iff v.val).mp v.property).resolve_left (fun h' => h h'.1)
  exact ⟨fun x y => Subtype.ext ((e x).trans (e y).symm)⟩

def project (C : Calendar k) (r : Row) (t : ℝ) : Stage C r t →+ Fibre C r t where
  toFun v := ⟨go C r (le_refl t) v,go_comp (le_refl t) (le_refl t) v⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma project_val (v : Fibre C r t) : project C r t v.val = v :=
  Subtype.ext v.property

def transit (C : Calendar k) (r : Row) {t u : ℝ} (h : t ≤ u) :
    Fibre C r t →+ Fibre C r u where
  toFun v := ⟨go C r h v.val,go_comp h (le_refl u) v.val⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem transit_id (v : Fibre C r t) : transit C r (le_refl t) v = v := Subtype.ext v.property

theorem transit_comp {w : ℝ} (h : t ≤ u) (l : u ≤ w) (v : Fibre C r t) :
    transit C r l (transit C r h v) = transit C r (h.trans l) v :=
  Subtype.ext (go_comp h l v.val)

lemma transit_project (h : t ≤ u) (v : Stage C r t) :
    transit C r h (project C r t v) = project C r u (go C r h v) :=
  Subtype.ext ((go_comp (le_refl t) h _).trans (go_comp h (le_refl u) _).symm)

structure GroupArrow (C : Calendar k) (r : Row) (s : ℝ) where
  app : ∀ t, Fibre C r t →+ Fibre C r.other (t+s)
  natural : ∀ t u (h : t ≤ u) v, app u (transit C r h v) =
    transit C r.other (add_le_add_left h s) (app t v)

/-- Strict comparison in the ordinary category of groups. -/
def Exact (C : Calendar k) (s : ℝ) : Prop :=
  ∃ (hs : 0 ≤ s) (f : GroupArrow C X s) (g : GroupArrow C Y s),
    (∀ t v, g.app (t+s) (f.app t v) = transit C X (twice_shift hs t) v) ∧
    (∀ t v, f.app (t+s) (g.app t v) = transit C Y (twice_shift hs t) v)

def asX (v : Fibre C Y.other t) : Fibre C X t := v
def asY (v : Fibre C X.other t) : Fibre C Y t := v

/-- Comparisons with independently conjugate returns at each grade. -/
def Loose (C : Calendar k) (s : ℝ) : Prop :=
  ∃ (hs : 0 ≤ s) (f : GroupArrow C X s) (g : GroupArrow C Y s),
    (∀ t, ∃ c, ∀ v, asX (g.app (t+s) (f.app t v)) + c = c + transit C X (twice_shift hs t) v) ∧
    (∀ t, ∃ c, ∀ v, asY (f.app (t+s) (g.app t v)) + c = c + transit C Y (twice_shift hs t) v)

def pad (f : GroupArrow C r s) : Shift C r s where
  app t := ((fixed C r.other (t+s)).subtype.comp (f.app t)).comp (project C r t)
  source t v := by
    change (f.app t (project C r t (project C r t v).val)).val = _
    rw [project_val]
    rfl
  target t v := (f.app t (project C r t v)).property
  natural t u h v := by
    change (f.app u (project C r u (go C r h v))).val = _
    rw [←transit_project,f.natural]
    rfl

def restrict (f : Shift C r s) : GroupArrow C r s where
  app t := {
    toFun v := ⟨f.app t v.val,f.target t v.val⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' _ _ := Subtype.ext (map_add _ _ _) }
  natural t u h v := Subtype.ext (f.natural t u h v.val)

lemma pad_val (f : GroupArrow C r s) (v : Fibre C r t) :
    (pad f).app t v.val = (f.app t v).val := by
  change (f.app t (project C r t v.val)).val = _
  rw [project_val]

lemma pad_app (f : GroupArrow C r s) (v : Stage C r t) :
    (pad f).app t v = (f.app t (project C r t v)).val := rfl

lemma restrict_app (f : Shift C r s) (v : Fibre C r t) :
    ((restrict f).app t v).val = f.app t v.val := rfl

set_option maxHeartbeats 1000000 in
theorem exact_iff_group (C : Calendar k) (s : ℝ) : Exact C s ↔ GroupStrict C s := by
  constructor
  · rintro ⟨hs,f,g,hf,hg⟩
    refine ⟨hs,pad f,pad g,?_,?_⟩
    · intro t v
      let x := project C X t v
      exact (pad_val g (f.app t x)).trans
        ((congrArg Subtype.val (hf t x)).trans (go_comp (le_refl t) (twice_shift hs t) v))
    · intro t v
      let y := project C Y t v
      exact (pad_val f (g.app t y)).trans
        ((congrArg Subtype.val (hg t y)).trans (go_comp (le_refl t) (twice_shift hs t) v))
  · rintro ⟨hs,f,g,hf,hg⟩
    exact ⟨hs,restrict f, restrict g, fun t v => Subtype.ext (hf t v.val),
      fun t v => Subtype.ext (hg t v.val)⟩

end PacketTheory
end

section
namespace PacketTheory

open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {t u s : ℝ}

/- Restrict a conjugator to the self-projection image, preserving
the conjugacy. Conversely extend a witness by the same projections. -/
set_option maxHeartbeats 1600000 in
theorem loose_iff_group (C : Calendar k) (s : ℝ) : Loose C s ↔ GroupInner C s := by
  constructor
  · rintro ⟨hs,f,g,hf,hg⟩
    refine ⟨hs,pad f,pad g,?_,?_⟩
    · intro t
      obtain ⟨c,hc⟩ := hf t
      refine ⟨c.val,?_⟩
      intro v
      let x := project C X t v
      have hid : back X ((pad g).app (t+s) ((pad f).app t v)) =
                 (asX (g.app (t+s) (f.app t x))).val := pad_val g (f.app t x)
      have ht : (transit C X (twice_shift hs t) x).val = go C X (twice_shift hs t) v :=
        go_comp (le_refl t) (twice_shift hs t) v
      exact (congrArg (fun z => z+c.val) hid).trans
        ((congrArg Subtype.val (hc x)).trans (congrArg (fun z => c.val+z) ht))
    · intro t
      obtain ⟨c,hc⟩ := hg t
      refine ⟨c.val,?_⟩
      intro v
      let x := project C Y t v
      have hid : back Y ((pad f).app (t+s) ((pad g).app t v)) =
                 (asY (f.app (t+s) (g.app t x))).val := pad_val f (g.app t x)
      have ht : (transit C Y (twice_shift hs t) x).val = go C Y (twice_shift hs t) v :=
        go_comp (le_refl t) (twice_shift hs t) v
      exact (congrArg (fun z => z+c.val) hid).trans
        ((congrArg Subtype.val (hc x)).trans (congrArg (fun z => c.val+z) ht))
  · rintro ⟨hs,f,g,hf,hg⟩
    refine ⟨hs,restrict f,restrict g,?_,?_⟩
    · intro t
      obtain ⟨c,hc⟩ := hf t
      let π := project C X (t+s+s)
      refine ⟨π c,?_⟩
      intro v
      have h := congrArg π (hc v.val)
      rw [map_add,map_add] at h
      let y := asX ((restrict g).app (t+s) ((restrict f).app t v))
      have hp : π (back X (g.app (t+s) (f.app t v.val))) = y := project_val y
      have hp' : π (go C X (twice_shift hs t) v.val) = transit C X (twice_shift hs t) v :=
        project_val (transit C X (twice_shift hs t) v)
      exact (congrArg (fun z => z + π c) hp.symm).trans
        (h.trans (congrArg (fun z => π c + z) hp'))
    · intro t
      obtain ⟨c,hc⟩ := hg t
      let π := project C Y (t+s+s)
      refine ⟨π c,?_⟩
      intro v
      have h := congrArg π (hc v.val)
      rw [map_add,map_add] at h
      let y := asY ((restrict f).app (t+s) ((restrict g).app t v))
      have hp : π (back Y (f.app (t+s) (g.app t v.val))) = y := project_val y
      have hp' : π (go C Y (twice_shift hs t) v.val) = transit C Y (twice_shift hs t) v :=
        project_val (transit C Y (twice_shift hs t) v)
      exact (congrArg (fun z => z + π c) hp.symm).trans
        (h.trans (congrArg (fun z => π c + z) hp'))

theorem group_shift (C : Calendar k) (s : ℝ) :
    (Loose C s ↔ 1 ≤ s) ∧ (Exact C s ↔ 3-C.gap ≤ s) :=
  ⟨(loose_iff_group C s).trans (group_inner_iff C s),
    (exact_iff_group C s).trans (group_strict_iff C s)⟩

theorem group_least (C : Calendar k) :
    IsLeast {s | Loose C s} 1 ∧ IsLeast {s | Exact C s} (3-C.gap) :=
  ⟨⟨(group_shift C _).1.mpr le_rfl,fun _ h => (group_shift C _).1.mp h⟩,
   ⟨(group_shift C _).2.mpr le_rfl,fun _ h => (group_shift C _).2.mp h⟩⟩

theorem phase_distances (n : ℕ) (hn : 2 ≤ n) :
    sInf {s | Loose (uniform n hn) s} = 1 ∧
    sInf {s | Exact (uniform n hn) s} = 3-2/(n:ℝ) :=
  ⟨(group_least _).1.csInf_eq,(group_least _).2.csInf_eq⟩

theorem phase_three :
    Loose (uniform 3 (by decide)) 1 ∧
    ∀ s, Exact (uniform 3 (by decide)) s ↔ 7/3 ≤ s := by
  refine ⟨(group_least _).1.1,fun s => ?_⟩
  rw [(group_shift _ s).2]
  norm_num [uniform,mesh]

theorem phase_four :
    Loose (uniform 4 (by decide)) 1 ∧
    ∀ s, Exact (uniform 4 (by decide)) s ↔ 5/2 ≤ s := by
  refine ⟨(group_least _).1.1,fun s => ?_⟩
  rw [(group_shift _ s).2]
  norm_num [uniform,mesh]

theorem no_factor_below_three {x : ℝ} (hx : x < 3) :
    ∃ (n : ℕ) (hn : 2 ≤ n), Loose (uniform n hn) 1 ∧ ¬ Exact (uniform n hn) x := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2/(3-x))
  let n := a+2
  have hn : 2 ≤ n := by omega
  refine ⟨n,hn,(group_least _).1.1,?_⟩
  rw [(group_shift _ _).2]
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 2/(3-x) < (n:ℝ) := ha.trans_le (by exact_mod_cast (show a ≤ n by omega))
  have h' := (div_lt_iff₀ (by linarith : 0 < 3-x)).mp hl
  change ¬ 3 - 2/(n:ℝ) ≤ x
  apply not_le.mpr
  rw [lt_sub_comm,div_lt_iff₀ hp]
  linarith

end PacketTheory
end

section
namespace PacketTheory

open Row Label
variable {k : ℕ} {C : Calendar k} {r : Row} {t u s : ℝ}

/-! ## Varying how the conjugators are required to fit together -/

/-- Pointwise choices of homomorphisms, with every naturality square commuting
up to a conjugator chosen separately for that square. -/
structure PointArrow (C : Calendar k) (r : Row) (s : ℝ) where
  app : ∀ t, Fibre C r t →+ Fibre C r.other (t+s)
  natural : ∀ t u (h : t ≤ u), ∃ c, ∀ v,
    app u (transit C r h v) + c = c + transit C r.other (add_le_add_left h s) (app t v)

/-- Both naturality and return equalities in groups modulo inner conjugacy. -/
def Pointwise (C : Calendar k) (s : ℝ) : Prop :=
  ∃ (hs : 0 ≤ s) (f : PointArrow C X s) (g : PointArrow C Y s),
    (∀ t, ∃ c, ∀ v, asX (g.app (t+s) (f.app t v)) + c = c + transit C X (twice_shift hs t) v) ∧
    (∀ t, ∃ c, ∀ v, asY (f.app (t+s) (g.app t v)) + c = c + transit C Y (twice_shift hs t) v)

def forget (f : GroupArrow C r s) : PointArrow C r s where
  app := f.app
  natural t u h := ⟨0, fun v => by rw [f.natural,add_zero,zero_add]⟩

lemma Loose.pointwise (h : Loose C s) : Pointwise C s := by
  obtain ⟨hs,f,g,hf,hg⟩ := h
  exact ⟨hs,forget f,forget g,hf,hg⟩

lemma on_at_start (C : Calendar k) :
    ∃ x : Fibre C X 0, x.val.h ≠ 0 := by
  let h := Gamma.invol (tagCount k)
  let x := project C X 0 (Gamma.liftH _ h)
  refine ⟨x,?_⟩
  have h0 : active X 0 := by simp [active,offset]
  have he : x.val.h = h := go_h (le_refl 0) h0 h0 _
  rw [he]
  exact fun h => (one_ne_zero : (1:ZMod 2) ≠ 0) (congrArg Prod.fst h)

theorem pointwise_iff (C : Calendar k) (s : ℝ) : Pointwise C s ↔ 1 ≤ s := by
  refine ⟨?_, fun h => ((group_shift C s).1.mpr h).pointwise⟩
  rintro ⟨hs,f,g,hf,_⟩
  by_contra! hlt
  obtain ⟨x,hx⟩ := on_at_start C
  obtain ⟨c,hc⟩ := hf 0
  have h0 : active X 0 := by simp [active,offset]
  have h2 : active X (0+s+s) := ⟨by change (0:ℝ) ≤ _;linarith,by
      change _ < (0:ℝ)+20;linarith⟩
  have h1 : ¬active X.other (0+s) := by
    simp [active,offset,Row.other]
    intro ha; exact (hlt.not_ge ha).elim
  have hfz : f.app 0 x = 0 := (fibre_inactive C h1).elim _ _
  have hgz : asX (g.app (0+s) (f.app 0 x)) = 0 := by
    rw [hfz]
    exact map_zero _
  have he := hc x
  rw [hgz,zero_add c] at he
  have hzero : transit C X (twice_shift hs 0) x = 0 :=
    add_left_cancel (he.symm.trans (add_zero _).symm)
  have hh : (transit C X (twice_shift hs 0) x).val.h = x.val.h :=
    go_h (twice_shift hs 0) h0 h2 _
  apply hx
  rw [←hh,hzero]
  rfl

def Transported (C : Calendar k) (r : Row) (s : ℝ)
    (c : ∀ t : ℝ, Fibre C r (t+s+s)) : Prop :=
  ∀ t u (h : t ≤ u), transit C r (add_le_add_left (add_le_add_left h s) s) (c t) = c u

def Coherent (C : Calendar k) (s : ℝ) : Prop :=
  ∃ (hs : 0 ≤ s) (f : GroupArrow C X s) (g : GroupArrow C Y s)
    (c : ∀ t : ℝ, Fibre C X (t+s+s)) (d : ∀ t : ℝ, Fibre C Y (t+s+s)),
    Transported C X s c ∧ Transported C Y s d ∧
    (∀ t v, asX (g.app (t+s) (f.app t v)) + c t = c t + transit C X (twice_shift hs t) v) ∧
    (∀ t v, asY (f.app (t+s) (g.app t v)) + d t = d t + transit C Y (twice_shift hs t) v)

theorem transported_zero {c : ∀ t : ℝ, Fibre C r (t+s+s)} (h : Transported C r s c)
    (t : ℝ) : c t = 0 := by
  let u := min t (offset r - 2*s - 1)
  have he : ¬active r (u+s+s) := by
    intro hh
    have hb : u ≤ offset r - 2*s - 1 := min_le_right _ _
    linarith [hh.1]
  have hzero : c u = 0 := (fibre_inactive C he).elim _ _
  rw [←h u t (min_le_left _ _),hzero,map_zero]

theorem coherent_exact : Coherent C s ↔ Exact C s := by
  constructor
  · rintro ⟨hs,f,g,c,d,hc,hd,hf,hg⟩
    refine ⟨hs,f,g,?_,?_⟩
    · intro t v
      have he := hf t v
      rw [transported_zero hc t,add_zero,zero_add] at he
      exact he
    · intro t v
      have he := hg t v
      rw [transported_zero hd t,add_zero,zero_add] at he
      exact he
  · rintro ⟨hs,f,g,hf,hg⟩
    refine ⟨hs,f,g,fun _ => 0,fun _ => 0,?_,?_,?_,?_⟩
    · exact fun _ _ _ => map_zero _
    · exact fun _ _ _ => map_zero _
    · intro t v
      rw [zero_add,add_zero]
      exact hf t v
    · intro t v
      rw [zero_add,add_zero]
      exact hg t v

/-- A triple for diagrams of finite groups. The topological comparison
with these three *algebraic* conditions is outside this file. -/
theorem group_triple (C : Calendar k) (s : ℝ) :
    (Pointwise C s ↔ 1 ≤ s) ∧ (Coherent C s ↔ 3-C.gap ≤ s) ∧ (Exact C s ↔ 3-C.gap ≤ s) :=
  ⟨pointwise_iff C s,coherent_exact.trans (group_shift C s).2,(group_shift C s).2⟩

theorem phase_triple (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {s | Pointwise (uniform n hn) s} 1 ∧
    IsLeast {s | Coherent (uniform n hn) s} (3 - 2 / (n:ℝ)) ∧
    IsLeast {s | Exact (uniform n hn) s} (3 - 2 / (n:ℝ)) := by
  let A := uniform n hn
  exact ⟨⟨(pointwise_iff A _).mpr le_rfl,fun _ h => (pointwise_iff A _).mp h⟩,
    ⟨(group_triple A _).2.1.mpr le_rfl,fun _ h => (group_triple A _).2.1.mp h⟩,
    (group_least A).2⟩

end PacketTheory
end

end TensorTDA.R2.PhaseMarks

#print axioms TensorTDA.R2.PhaseMarks.cut_idem
#print axioms TensorTDA.R2.PhaseMarks.cut_chain
#print axioms TensorTDA.R2.PhaseMarks.mark_forward
#print axioms TensorTDA.R2.PhaseMarks.coeff_move
#print axioms TensorTDA.R2.PhaseMarks.edge_equation
#print axioms TensorTDA.R2.PhaseMarks.product_at_return
#print axioms TensorTDA.R2.PhaseMarks.signed_lower
#print axioms TensorTDA.R2.PhaseMarks.path_constant
#print axioms TensorTDA.R2.PhaseMarks.path_sign
#print axioms TensorTDA.R2.PhaseMarks.strict_lower
#print axioms TensorTDA.R2.PhaseMarks.cross_natural
#print axioms TensorTDA.R2.PhaseMarks.cross_mark
#print axioms TensorTDA.R2.PhaseMarks.diagonal_return
#print axioms TensorTDA.R2.PhaseMarks.weights_respect
#print axioms TensorTDA.R2.PhaseMarks.weights_time_sign
#print axioms TensorTDA.R2.PhaseMarks.witness_returns
#print axioms TensorTDA.R2.PhaseMarks.signed_upper
#print axioms TensorTDA.R2.PhaseMarks.strict_upper
#print axioms TensorTDA.R2.PhaseMarks.signed_iff
#print axioms TensorTDA.R2.PhaseMarks.strict_iff
#print axioms TensorTDA.R2.PhaseMarks.signed_least
#print axioms TensorTDA.R2.PhaseMarks.strict_least
#print axioms TensorTDA.R2.PhaseMarks.signed_inf
#print axioms TensorTDA.R2.PhaseMarks.strict_inf
#print axioms TensorTDA.R2.PhaseMarks.uniform_shift
#print axioms TensorTDA.R2.PhaseMarks.uniform_distance
#print axioms TensorTDA.R2.PhaseMarks.three_phase
#print axioms TensorTDA.R2.PhaseMarks.four_phase
#print axioms TensorTDA.R2.PhaseMarks.exceeds_two
#print axioms TensorTDA.R2.PhaseMarks.phases_exact
#print axioms TensorTDA.R2.PhaseMarks.phase_bijection
#print axioms TensorTDA.R2.PhaseMarks.longest_gap
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.Gamma.ker_of_inc
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.Gamma.equivariant
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.order_gen
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.order_exclusion
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.Gamma.low_parts_vanish
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.Gamma.recognized_mark
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.Gamma.linear_preserves
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.copy_act
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.lift_main
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.lift_comp
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.go_comp
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.fixed_group_iff
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_inner_lower
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.quotient_inj
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.project_keeps
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.project_main
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.recover_returns
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_lower
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.promote_return
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.lift_signed
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.promote_inner
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_strict_iff
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_inner_iff
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_distance
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.fibre_finite
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.fibre_inactive
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.transit_id
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.transit_comp
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.exact_iff_group
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.loose_iff_group
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_shift
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_least
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.phase_distances
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.phase_three
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.phase_four
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.no_factor_below_three
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.Loose.pointwise
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.pointwise_iff
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.transported_zero
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.coherent_exact
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.group_triple
#print axioms TensorTDA.R2.PhaseMarks.PacketTheory.phase_triple
