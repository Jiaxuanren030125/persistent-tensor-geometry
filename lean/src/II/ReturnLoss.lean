import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Real.ENatENNReal

noncomputable section

namespace TensorTDA.R2.ReturnLoss

open CategoryTheory MeasureTheory
open scoped ENNReal

universe u v


/-!
# Repair of return discrepancies on the ordered real grid

A diagram here is given by its objects and all its functorial transition
arrows. A shifted map is a family of arrows with the full naturality law.
All volumes below are Lebesgue volumes on the entire coordinate space.
The total uses a nonnegative extended integral to retain infinite losses.
-/

abbrev Grade (d : ℕ) := Fin d → ℝ

def move {d : ℕ} (p : Grade d) (a : ℝ) : Grade d := fun i => p i + a

variable {d : ℕ} {p q : Grade d} {a b c : ℝ}

lemma move_mono (a : ℝ) (h : p ≤ q) : move p a ≤ move q a :=
  fun i => add_le_add_left (h i) _

lemma move_step (p : Grade d) (h : a ≤ b) : move p a ≤ move p b :=
  fun _ => add_le_add_right h _

lemma move_up (ha : 0 ≤ a) (p : Grade d) : p ≤ move p a :=
  fun _ => le_add_of_nonneg_right ha

lemma twice_up (ha : 0 ≤ a) (p : Grade d) : p ≤ move (move p a) a :=
  (move_up ha p).trans (move_up ha _)

lemma twice_step (p : Grade d) (h : a ≤ b) :
    move (move p a) a ≤ move (move p b) b :=
  (move_mono _ (move_step p h)).trans (move_step _ h)

lemma twice_box (h : q ≤ move p (2*b)) :
    move (move q a) a ≤ move (move p (a+b)) (a+b) := by
  intro i
  have hi := h i
  simp only [move] at hi ⊢
  linarith

structure Diagram (d : ℕ) (C : Type u) [Category.{v} C] where
  obj : Grade d → C
  map : ∀ {p q : Grade d}, p ≤ q → (obj p ⟶ obj q)
  id : ∀ p, map (le_refl p) = 𝟙 _
  comp : ∀ {p q r : Grade d} (h : p ≤ q) (k : q ≤ r), map h ≫ map k = map (h.trans k)

variable {C : Type u} [Category.{v} C]

structure Shifted (X Y : Diagram d C) (a : ℝ) where
  app : ∀ p, X.obj p ⟶ Y.obj (move p a)
  nat : ∀ {p q : Grade d} (h : p ≤ q), X.map h ≫ app q = app p ≫ Y.map (move_mono a h)

variable {X Y Z : Diagram d C}

def Shifted.weaken (f : Shifted X Y a) (h : a ≤ b) : Shifted X Y b where
  app p := f.app p ≫ Y.map (move_step p h)
  nat hpq := by
    rw [← Category.assoc, f.nat, Category.assoc, Y.comp, Category.assoc, Y.comp]

def back (f : Shifted X Y a) (g : Shifted Y X a) (p : Grade d) :
    X.obj p ⟶ X.obj (move (move p a) a) :=
  f.app p ≫ g.app (move p a)

def Good (f : Shifted X Y a) (g : Shifted Y X a) (ha : 0 ≤ a) (p : Grade d) : Prop :=
  back f g p = X.map (twice_up ha p)

def IsComparison (f : Shifted X Y a) (g : Shifted Y X a) (ha : 0 ≤ a) : Prop :=
  ∀ p, Good f g ha p ∧ Good g f ha p

def Feasible (X Y : Diagram d C) (a : ℝ) : Prop :=
  ∃ (ha : 0 ≤ a) (f : Shifted X Y a) (g : Shifted Y X a), IsComparison f g ha

theorem back_natural (f : Shifted X Y a) (g : Shifted Y X a) (h : p ≤ q) :
    X.map h ≫ back f g q = back f g p ≫ X.map (move_mono a (move_mono a h)) := by
  unfold back
  rw [← Category.assoc, f.nat, Category.assoc, g.nat, Category.assoc]

theorem back_weaken (f : Shifted X Y a) (g : Shifted Y X a) (h : a ≤ c)
    (p : Grade d) :
    back (f.weaken h) (g.weaken h) p = back f g p ≫ X.map (twice_step p h) := by
  change (f.app p ≫ Y.map (move_step p h)) ≫
    (g.app (move p c) ≫ X.map (move_step _ h)) =
    (f.app p ≫ g.app (move p a)) ≫ X.map _
  rw [Category.assoc, ← Category.assoc (Y.map _), g.nat, Category.assoc,
    X.comp, Category.assoc]

/-- One correct old return in the test box forces the new return at its corner. -/
theorem repair_at (f : Shifted X Y a) (g : Shifted Y X a)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : q ∈ Set.Icc p (move p (2*b)))
    (ok : Good f g ha q) :
    Good (f.weaken (le_add_of_nonneg_right hb)) (g.weaken (le_add_of_nonneg_right hb))
      (add_nonneg ha hb) p := by
  let t := twice_box (a := a) hq.2
  have H := congrArg (fun z => z ≫ X.map t) (back_natural f g hq.1)
  unfold Good at ok
  rw [ok, X.comp, X.comp, Category.assoc, X.comp] at H
  unfold Good
  rw [back_weaken]
  exact H.symm

theorem box_volume (p : Grade d) (s : ℝ) :
    volume (Set.Icc p (move p s)) = (ENNReal.ofReal s)^d := by
  rw [Real.volume_Icc_pi]
  simp [move]

/-- For the upper bound on the interleaving distance no triangle or
    contraction law is needed of the cost, only its separation bound. -/
structure Charge (C : Type u) [Category.{v} C] where
  val : ∀ {A B : C}, (A ⟶ B) → (A ⟶ B) → ℝ≥0∞
  diag : ∀ {A B : C} (u : A ⟶ B), val u u = 0
  unit : ∀ {A B : C} (u v : A ⟶ B), u ≠ v → 1 ≤ val u v

def defect (l : Charge C) (f : Shifted X Y a) (g : Shifted Y X a)
    (ha : 0 ≤ a) (p : Grade d) : ℝ≥0∞ :=
  l.val (X.map (twice_up ha p)) (back f g p)

def total (l : Charge C) (f : Shifted X Y a) (g : Shifted Y X a)
    (ha : 0 ≤ a) : ℝ≥0∞ :=
  ∫⁻ p, defect l f g ha p + defect l g f ha p

def loss (l : Charge C) (X Y : Diagram d C) (a : ℝ) (ha : 0 ≤ a) : ℝ≥0∞ :=
  ⨅ (f : Shifted X Y a) (g : Shifted Y X a), total l f g ha

theorem lintegral_box_le (p : Grade d) (b : ℝ) (F : Grade d → ℝ≥0∞)
    (h : ∀ q ∈ Set.Icc p (move p (2*b)), 1 ≤ F q) :
    (ENNReal.ofReal (2*b))^d ≤ ∫⁻ q, F q := by
  rw [← box_volume p, ← lintegral_indicator_one measurableSet_Icc]
  apply lintegral_mono
  intro q
  by_cases hq : q ∈ Set.Icc p (move p (2*b))
  · rw [Set.indicator_of_mem hq]
    exact h q hq
  · rw [Set.indicator_of_notMem hq]
    exact zero_le

theorem repair (l : Charge C) (f : Shifted X Y a) (g : Shifted Y X a)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : total l f g ha < (ENNReal.ofReal (2*b))^d) :
    IsComparison (f.weaken (le_add_of_nonneg_right hb)) (g.weaken (le_add_of_nonneg_right hb))
      (add_nonneg ha hb) := by
  intro p
  obtain ⟨q,hq,hsmall⟩ : ∃ q ∈ Set.Icc p (move p (2*b)),
      defect l f g ha q + defect l g f ha q < 1 := by
    by_contra! hn
    exact (not_le_of_gt h) (lintegral_box_le p b _ hn)
  constructor
  · apply repair_at f g ha hb hq
    by_contra bad
    exact (not_le_of_gt hsmall)
      ((l.unit _ _ (Ne.symm bad)).trans le_self_add)
  · apply repair_at g f ha hb hq
    by_contra bad
    exact (not_le_of_gt hsmall)
      ((l.unit _ _ (Ne.symm bad)).trans le_add_self)

theorem repair_of_loss (l : Charge C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : loss l X Y a ha < (ENNReal.ofReal (2*b))^d) :
    Feasible X Y (a+b) := by
  obtain ⟨f,g,hfg⟩ := (show ∃ (f : Shifted X Y a) (g : Shifted Y X a),
      total l f g ha < (ENNReal.ofReal (2*b))^d by
    simpa only [loss, iInf_lt_iff] using h)
  exact ⟨add_nonneg ha hb, _, _, repair l f g ha hb hfg⟩


/-- The extended interleaving distance, with the empty infimum interpreted
    as infinity and no attainment hypothesis. -/
def distance (X Y : Diagram d C) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (_ : Feasible X Y a), ENNReal.ofReal a

lemma distance_le (h : Feasible X Y a) : distance X Y ≤ ENNReal.ofReal a :=
  iInf_le_of_le a (iInf_le_of_le h le_rfl)

theorem loss_zero (l : Charge C) (ha : 0 ≤ a) (h : Feasible X Y a) :
    loss l X Y a ha = 0 := by
  obtain ⟨_,f,g,hfg⟩ := h
  have hz (p : Grade d) : defect l f g ha p + defect l g f ha p = 0 := by
    obtain ⟨hx,hy⟩ := hfg p
    unfold Good at hx hy
    unfold defect
    rw [hx, hy, l.diag, l.diag, zero_add]
  apply le_antisymm _ zero_le
  apply iInf_le_of_le f
  apply iInf_le_of_le g
  simp only [total, hz, lintegral_zero, le_refl]

/-- A uniform bound on distance in terms of the infimum over *all* pairs of
    natural maps. In particular there need not be a minimizing pair. -/
theorem distance_le_root (l : Charge C) (X Y : Diagram d C) (hd : d ≠ 0)
    (ha : 0 ≤ a) :
    distance X Y ≤ ENNReal.ofReal a + (loss l X Y a ha) ^ (d : ℝ)⁻¹ / 2 := by
  by_contra! H
  obtain ⟨r,_,hr,hdist⟩ := ENNReal.lt_iff_exists_real_btwn.mp H
  have har : a < r := by
    by_contra! bad
    exact (not_le_of_gt hr) ((ENNReal.ofReal_le_ofReal bad).trans le_self_add)
  have hb : 0 ≤ r-a := sub_nonneg.mpr har.le
  have hfrac : (loss l X Y a ha) ^ (d : ℝ)⁻¹ / 2 < ENNReal.ofReal (r-a) := by
    by_contra! bad
    apply (not_le_of_gt hr)
    calc
      ENNReal.ofReal r = ENNReal.ofReal a + ENNReal.ofReal (r-a) := by
        rw [← ENNReal.ofReal_add ha hb, add_sub_cancel]
      _ ≤ _ := add_le_add_right bad _
  have hlt : (loss l X Y a ha) ^ (d : ℝ)⁻¹ < ENNReal.ofReal (2*(r-a)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm]
    exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hfrac
  have hpow := ENNReal.pow_lt_pow_left hd hlt
  rw [ENNReal.rpow_inv_natCast_pow hd] at hpow
  have hstep := distance_le (repair_of_loss l ha hb hpow)
  rw [add_sub_cancel] at hstep
  exact (not_le_of_gt hdist) hstep

theorem distance_eq_iInf_root (l : Charge C) (X Y : Diagram d C) (hd : d ≠ 0) :
    distance X Y =
      ⨅ (a : ℝ) (ha : 0 ≤ a), ENNReal.ofReal a + (loss l X Y a ha) ^ (d : ℝ)⁻¹ / 2 := by
  apply le_antisymm
  · exact le_iInf fun a => le_iInf fun ha => distance_le_root l X Y hd ha
  · refine le_iInf fun a => le_iInf fun h => ?_
    have ha : 0 ≤ a := h.choose
    apply iInf_le_of_le a
    apply iInf_le_of_le ha
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [loss_zero l ha h, ENNReal.zero_rpow_of_pos (inv_pos.mpr hd'), ENNReal.zero_div, add_zero]


/-- Infinite ranks are assigned infinity. This extension lets the charge
    be defined on the full linear category. -/
def rankCost (r : Cardinal.{v}) : ℝ≥0∞ := (Cardinal.toENat r).toENNReal

lemma rankCost_mono : Monotone (rankCost.{v}) :=
  ENat.toENNReal_mono.comp Cardinal.enat_gc.monotone_u

lemma rankCost_one : rankCost.{v} 1 = 1 := by simp [rankCost]

lemma rankCost_add (r s : Cardinal.{v}) : rankCost (r+s) = rankCost r + rankCost s := by
  simp only [rankCost, map_add, ENat.toENNReal_add]

def rankCharge (K : Type u) [Field K] : Charge (ModuleCat.{v} K) where
  val f g := rankCost (f.hom - g.hom).rank
  diag f := by simp [rankCost]
  unit f g h := by
    have hfg : f.hom - g.hom ≠ 0 :=
      sub_ne_zero.mpr (fun e => h (ModuleCat.hom_ext e))
    have hpos : 0 < (f.hom - g.hom).rank := by
      apply rank_pos_iff_exists_ne_zero.mpr
      by_contra! hn
      apply hfg
      apply LinearMap.ext
      intro x
      exact congrArg Subtype.val (hn ⟨_, x, rfl⟩)
    exact rankCost_one.symm.le.trans
      (rankCost_mono (Cardinal.one_le_iff_pos.mpr hpos))

theorem rankCharge_finite {K : Type u} [Field K] {M N : ModuleCat.{v} K}
    (f g : M ⟶ N) [FiniteDimensional K N] :
    (rankCharge K).val f g = (Module.finrank K (f.hom - g.hom).range : ℝ≥0∞) := by
  change rankCost (Module.rank K (f.hom - g.hom).range) = _
  rw [← Module.finrank_eq_rank]
  simp only [rankCost, Cardinal.toENat_nat, ENat.toENNReal_coe]

structure Contractive (l : Charge C) : Prop where
  triangle : ∀ {A B : C} (f g h : A ⟶ B), l.val f h ≤ l.val f g + l.val g h
  pre : ∀ {A B D : C} (h : A ⟶ B) (f g : B ⟶ D), l.val (h ≫ f) (h ≫ g) ≤ l.val f g
  post : ∀ {A B D : C} (f g : A ⟶ B) (h : B ⟶ D), l.val (f ≫ h) (g ≫ h) ≤ l.val f g

theorem rankCharge_contractive (K : Type u) [Field K] :
    Contractive (rankCharge.{u,v} K) := by
  constructor
  · intro A B f g h
    change rankCost (f.hom - h.hom).rank ≤ rankCost _ + rankCost _
    rw [← rankCost_add]
    apply rankCost_mono
    simpa only [sub_add_sub_cancel] using
      LinearMap.rank_add_le (f.hom - g.hom) (g.hom - h.hom)
  · intro A B D h f g
    simp only [rankCharge, ModuleCat.hom_comp, ← LinearMap.sub_comp]
    exact rankCost_mono (LinearMap.rank_comp_le_left _ _)
  · intro A B D f g h
    simp only [rankCharge, ModuleCat.hom_comp, ← LinearMap.comp_sub]
    exact rankCost_mono (LinearMap.rank_comp_le_right _ _)


lemma finish (p : Grade d) (e : a+b=c) :
    move (move p a) b ≤ move p c := by
  intro i
  simp only [move, add_assoc, e]
  exact le_refl _

/-- Composition, allowing either order for the sum of the delays. -/
def Shifted.chain (f : Shifted X Y a) (h : Shifted Y Z b) (e : a+b=c) :
    Shifted X Z c where
  app p := f.app p ≫ h.app (move p a) ≫ Z.map (finish p e)
  nat hpq := by
    rw [← Category.assoc, f.nat, Category.assoc, ← Category.assoc (Y.map _),
      h.nat, Category.assoc (h.app _), Z.comp]
    simp only [Category.assoc, Z.comp]

lemma out_le (p : Grade d) (e : a+b=c) :
    move (move (move (move p a) b) b) a ≤ move (move p c) c := by
  intro i
  simp only [move]
  linarith

theorem chain_back (f : Shifted X Y a) (g : Shifted Y X a)
    (h : Shifted Y Z b) (k : Shifted Z Y b) (e : a+b=c) (e' : b+a=c) (p : Grade d) :
    back (f.chain h e) (k.chain g e') p =
      f.app p ≫ back h k (move p a) ≫
       g.app (move (move (move p a) b) b) ≫ X.map (out_le p e) := by
  simp only [back, Shifted.chain, Category.assoc]
  rw [← Category.assoc (Z.map _), k.nat, Category.assoc (k.app _),
      ← Category.assoc (Y.map _), g.nat, Category.assoc (g.app _), X.comp]

theorem chain_back_middle (f : Shifted X Y a) (g : Shifted Y X a)
    (hb : 0 ≤ b) (e : a+b=c) (p : Grade d) :
    f.app p ≫ Y.map (twice_up hb (move p a)) ≫
       g.app (move (move (move p a) b) b) ≫ X.map (out_le p e) =
     back f g p ≫ X.map (twice_step p (show a ≤ c by linarith)) := by
  unfold back
  rw [← Category.assoc (Y.map _), g.nat, Category.assoc (g.app _), X.comp,
     Category.assoc (f.app _)]

theorem defect_chain {l : Charge C} (hl : Contractive l)
    (f : Shifted X Y a) (g : Shifted Y X a)
    (h : Shifted Y Z b) (k : Shifted Z Y b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : a+b=c) (e' : b+a=c) (p : Grade d) :
    defect l (f.chain h e) (k.chain g e') hc p ≤
      defect l f g ha p + defect l h k hb (move p a) := by
  unfold defect
  rw [chain_back]
  let v := X.map (out_le p e)
  let u := g.app (move (move (move p a) b) b)
  let w := Y.map (twice_up hb (move p a))
  apply (hl.triangle _ (f.app p ≫ w ≫ u ≫ v) _).trans
  apply add_le_add
  · dsimp only [w,u,v]
    rw [chain_back_middle f g hb e]
    have hh := hl.post (X.map (twice_up ha p)) (back f g p)
      (X.map (twice_step p (show a ≤ c by linarith)))
    rw [X.comp] at hh
    exact hh
  · exact (hl.pre (f.app p) _ _).trans
      (hl.post w (back h k (move p a)) (u ≫ v))


lemma measurable_move (a : ℝ) : Measurable (fun p : Grade d => move p a) := by
  change Measurable (fun p : Grade d => p + (fun _ => a))
  exact measurable_id.add measurable_const

lemma integral_move (u : Grade d → ℝ≥0∞) (a : ℝ) :
    (∫⁻ p, u (move p a)) = ∫⁻ p, u p :=
  lintegral_add_right_eq_self u (fun _ => a)

lemma integral_cross {A B D E : Grade d → ℝ≥0∞} (a b : ℝ)
    (hA : Measurable A) (hD : Measurable D) (hE : Measurable E) :
    (∫⁻ p, (A p + D (move p a)) + (E p + B (move p b))) =
      (∫⁻ p, A p + B p) + (∫⁻ p, D p + E p) := by
  have hm : Measurable (fun p => A p + D (move p a)) :=
    hA.add (hD.comp (measurable_move a))
  rw [lintegral_add_left hm, lintegral_add_left hA, lintegral_add_left hE,
     lintegral_add_left hA, lintegral_add_left hD, integral_move, integral_move]
  exact (show ∀ x y z w : ℝ≥0∞, (x+y)+(z+w)=(x+w)+(y+z) by
    intros; ac_rfl) _ _ _ _

/-- The measurability assumption only concerns the error functions of the
    original comparison pairs, not morphism spaces or their parametrizations. -/
def Regular (l : Charge C) (X Y : Diagram d C) (a : ℝ) (ha : 0 ≤ a) : Prop :=
  ∀ (f : Shifted X Y a) (g : Shifted Y X a),
    Measurable (defect l f g ha) ∧ Measurable (defect l g f ha)

theorem total_chain {l : Charge C} (hl : Contractive l)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXY : Regular l X Y a ha) (hYZ : Regular l Y Z b hb)
    (f : Shifted X Y a) (g : Shifted Y X a)
    (h : Shifted Y Z b) (k : Shifted Z Y b) :
    total l (f.chain h rfl) (k.chain g (add_comm b a)) (add_nonneg ha hb) ≤
      total l f g ha + total l h k hb := by
  unfold total
  rw [← integral_cross a b (hXY f g).1 (hYZ h k).1 (hYZ h k).2]
  apply lintegral_mono
  intro p
  exact add_le_add
    (defect_chain hl f g h k ha hb _ rfl (add_comm b a) p)
    (defect_chain hl k h g f hb ha _ (add_comm b a) rfl p)

theorem loss_subadditive {l : Charge C} (hl : Contractive l)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXY : Regular l X Y a ha) (hYZ : Regular l Y Z b hb) :
    loss l X Z (a+b) (add_nonneg ha hb) ≤ loss l X Y a ha + loss l Y Z b hb := by
  unfold loss
  rw [ENNReal.iInf_add]
  refine le_iInf fun f => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun g => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun h => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun k => ?_
  exact iInf_le_of_le (f.chain h rfl)
    (iInf_le_of_le (k.chain g (add_comm b a))
      (total_chain hl ha hb hXY hYZ f g h k))

theorem loss_shift_left {l : Charge C} (hl : Contractive l)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hXY : Regular l X Y a ha) (hYZ : Regular l Y Z b hb)
    (h : Feasible X Y a) :
    loss l X Z (a+b) (add_nonneg ha hb) ≤ loss l Y Z b hb := by
  have H := loss_subadditive hl ha hb hXY hYZ
  rwa [loss_zero l ha h, zero_add] at H


theorem loss_mono {l : Charge C} (hl : Contractive l) (X Y : Diagram d C)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    loss l X Y b (ha.trans hab) ≤ loss l X Y a ha := by
  refine le_iInf fun f => le_iInf fun g => ?_
  apply iInf_le_of_le (f.weaken hab)
  apply iInf_le_of_le (g.weaken hab)
  have H {U V : Diagram d C} (u : Shifted U V a) (v : Shifted V U a) (p : Grade d) :
      defect l (u.weaken hab) (v.weaken hab) (ha.trans hab) p ≤ defect l u v ha p := by
    unfold defect
    rw [back_weaken]
    have h := hl.post (U.map (twice_up ha p)) (back u v p) (U.map (twice_step p hab))
    rw [U.comp] at h
    exact h
  exact lintegral_mono fun p => add_le_add (H f g p) (H g f p)

theorem loss_symm (l : Charge C) (X Y : Diagram d C) (ha : 0 ≤ a) :
    loss l X Y a ha = loss l Y X a ha := by
  unfold loss
  rw [iInf_comm]
  congr 1
  funext g
  congr 1
  funext f
  unfold total
  simp only [add_comm]

def penalty (l : Charge C) (w : ℝ≥0∞) (X Y : Diagram d C) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (ha : 0 ≤ a), ENNReal.ofReal a + w * loss l X Y a ha

theorem penalty_le (l : Charge C) (w : ℝ≥0∞) (X Y : Diagram d C) :
    penalty l w X Y ≤ distance X Y := by
  refine le_iInf fun a => le_iInf fun h => ?_
  have ha : 0 ≤ a := h.choose
  apply iInf_le_of_le a
  apply iInf_le_of_le ha
  rw [loss_zero l ha h, mul_zero, add_zero]

def Measured (l : Charge C) (X Y : Diagram d C) : Prop :=
  ∀ a (ha : 0 ≤ a), Regular l X Y a ha

theorem penalty_triangle {l : Charge C} (hl : Contractive l) (w : ℝ≥0∞)
    (hXY : Measured l X Y) (hYZ : Measured l Y Z) :
    penalty l w X Z ≤ penalty l w X Y + penalty l w Y Z := by
  unfold penalty
  rw [ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun ha => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun b => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hb => ?_
  apply iInf_le_of_le (a+b)
  apply iInf_le_of_le (add_nonneg ha hb)
  rw [ENNReal.ofReal_add ha hb]
  have H := loss_subadditive hl ha hb (hXY a ha) (hYZ b hb)
  apply (add_le_add_right (mul_le_mul_right H w) _).trans
  rw [mul_add, add_add_add_comm]

theorem penalty_symm (l : Charge C) (w : ℝ≥0∞) (X Y : Diagram d C) :
    penalty l w X Y = penalty l w Y X := by
  unfold penalty
  congr 1
  funext a
  congr 1
  funext ha
  rw [loss_symm l X Y ha]

theorem feasible_self (X : Diagram d C) : Feasible X X 0 := by
  let f : Shifted X X 0 := {
    app := fun p => X.map (move_up le_rfl p)
    nat := fun h => by rw [X.comp, X.comp] }
  refine ⟨le_rfl, f, f, fun p => ?_⟩
  have h : Good f f le_rfl p := X.comp _ _
  exact ⟨h,h⟩

theorem penalty_self (l : Charge C) (w : ℝ≥0∞) (X : Diagram d C) :
    penalty l w X X = 0 := by
  have h := (penalty_le l w X X).trans (distance_le (feasible_self X))
  rw [ENNReal.ofReal_zero] at h
  exact le_antisymm h zero_le

theorem penalty_triangle_rank (K : Type u) [Field K] (w : ℝ≥0∞)
    {X Y Z : Diagram d (ModuleCat.{v} K)}
    (hXY : Measured (rankCharge K) X Y) (hYZ : Measured (rankCharge K) Y Z) :
    penalty (rankCharge K) w X Z ≤ penalty (rankCharge K) w X Y + penalty (rankCharge K) w Y Z :=
  penalty_triangle (rankCharge_contractive K) w hXY hYZ


/-- Quantitative separation, valid also when the interleaving distance is infinite. -/
theorem penalty_lower (l : Charge C) (w : ℝ≥0∞) (_hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : ENNReal.ofReal (c+b) < distance X Y) :
    min (ENNReal.ofReal c) (w * (ENNReal.ofReal (2*b))^d) ≤ penalty l w X Y := by
  refine le_iInf fun a => le_iInf fun ha => ?_
  by_cases hac : c ≤ a
  · exact min_le_of_left_le ((ENNReal.ofReal_le_ofReal hac).trans le_self_add)
  · have hL : (ENNReal.ofReal (2*b))^d ≤ loss l X Y a ha := by
      by_contra! hlt
      have H := distance_le (repair_of_loss l ha hb hlt)
      exact (not_le_of_gt h)
        (H.trans (ENNReal.ofReal_le_ofReal (add_le_add_left (le_of_not_ge hac) b)))
    exact min_le_of_right_le ((mul_le_mul_of_nonneg_left hL zero_le).trans le_add_self)

theorem penalty_zero_iff (l : Charge C) {w : ℝ≥0∞} (hw : 0 < w) (X Y : Diagram d C) :
    penalty l w X Y = 0 ↔ distance X Y = 0 := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨r,_,hpos,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (pos_of_ne_zero bad)
    have hr := ENNReal.ofReal_pos.mp hpos
    have hp := penalty_lower (b := r/2) (c := r/2) l w (by linarith) (by linarith)
      (show ENNReal.ofReal (r/2+r/2) < distance X Y by rwa [add_halves])
    have h1 : 0 < ENNReal.ofReal (r/2) := ENNReal.ofReal_pos.mpr (by linarith)
    have h2 : 0 < ENNReal.ofReal (2*(r/2)) := ENNReal.ofReal_pos.mpr (by linarith)
    exact (not_le_of_gt (lt_min h1 (ENNReal.mul_pos_iff.mpr ⟨hw, ENNReal.pow_pos h2 d⟩))) (hp.trans h.le)
  · intro h
    exact le_antisymm ((penalty_le l w X Y).trans h.le) zero_le

theorem distance_eq_iSup_penalty (l : Charge C) (X Y : Diagram d C) :
    distance X Y = ⨆ (w : ℝ≥0∞) (_ : 0 < w) (_ : w < ⊤), penalty l w X Y := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,h1,h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨s,hs,h3,h4⟩ := ENNReal.lt_iff_exists_real_btwn.mp h2
    have hrs : r < s := by
      by_contra! bad
      exact (not_le_of_gt h3) (ENNReal.ofReal_le_ofReal bad)
    let b := s-r
    have hb : 0 < b := sub_pos.mpr hrs
    let u := (ENNReal.ofReal (2*b))^d
    have hu : 0 < u := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) _
    have hut : u ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    let w := ENNReal.ofReal r / u
    have hw : 0 < w :=
      ENNReal.div_pos (ne_of_gt (zero_le.trans_lt h1)) hut
    have hwt : w < ⊤ := ENNReal.div_lt_top ENNReal.ofReal_ne_top hu.ne'
    have hle := penalty_lower (b := b) (c := r) l w hr hb.le
      (show ENNReal.ofReal (r+b) < distance X Y by
        dsimp [b]; rwa [add_sub_cancel])
    change min (ENNReal.ofReal r) ((ENNReal.ofReal r / u) * u) ≤ _ at hle
    rw [ENNReal.div_mul_cancel hu.ne' hut, min_self] at hle
    exact (not_le_of_gt h1) (hle.trans
      (le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le hwt le_rfl))))
  · exact iSup_le fun w => iSup_le fun _ => iSup_le fun _ => penalty_le l w X Y


theorem loss_shift_both {l : Charge C} (hl : Contractive l)
    {X' Y' : Diagram d C}
    (h₁ : Feasible X' X a) (h₂ : Feasible Y Y' b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hX : Measured l X' X) (hXY : Measured l X Y)
    (hX' : Measured l X' Y) (hY : Measured l Y Y') :
    loss l X' Y' (a+c+b) (add_nonneg (add_nonneg ha hc) hb) ≤ loss l X Y c hc := by
  have h := loss_subadditive hl (add_nonneg ha hc) hb (hX' _ _) (hY _ _)
  rw [loss_zero l hb h₂, add_zero] at h
  exact h.trans (loss_shift_left hl ha hc (hX _ _) (hXY _ _) h₁)

theorem penalty_mono (l : Charge C) (X Y : Diagram d C) :
    Monotone (fun w => penalty l w X Y) := by
  intro u v huv
  apply iInf_mono
  intro a
  apply iInf_mono
  intro ha
  exact add_le_add_right (mul_le_mul_of_nonneg_right huv zero_le) _

theorem rank_repair (K : Type u) [Field K] {X Y : Diagram d (ModuleCat.{v} K)}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : loss (rankCharge K) X Y a ha < (ENNReal.ofReal (2*b))^d) :
    Feasible X Y (a+b) :=
  repair_of_loss (rankCharge K) ha hb h

theorem rank_root_formula (K : Type u) [Field K] (X Y : Diagram d (ModuleCat.{v} K))
    (hd : d ≠ 0) :
    distance X Y = ⨅ (a : ℝ) (ha : 0 ≤ a),
        ENNReal.ofReal a + (loss (rankCharge K) X Y a ha) ^ (d : ℝ)⁻¹ / 2 :=
  distance_eq_iInf_root (rankCharge K) X Y hd


/-- A scalar majorization on nonnegative reals gives a uniform additive
    estimate, with no assumed upper bound on either distance. -/
theorem penalty_gap (l : Charge C) (X Y : Diagram d C) {w e : ℝ}
    (hw : 0 ≤ w) (he : 0 ≤ e)
    (h : ∀ z : ℝ, 0 ≤ z → z ≤ w*(2*z)^d + e) :
    distance X Y ≤ penalty l (ENNReal.ofReal w) X Y + ENNReal.ofReal e := by
  rw [penalty, ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun ha => ?_
  by_contra! bad
  obtain ⟨r,_,h1,h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
  have har : a < r := by
    by_contra! H
    exact (not_le_of_gt h1) ((ENNReal.ofReal_le_ofReal H).trans
      (le_self_add.trans le_self_add))
  have hz := sub_nonneg.mpr har.le
  have hp : 0 ≤ 2*(r-a) := by linarith
  have hb : ENNReal.ofReal ((2*(r-a))^d) ≤ loss l X Y a ha := by
    rw [ENNReal.ofReal_pow hp]
    by_contra! H
    have hh := distance_le (repair_of_loss l ha hz H)
    rw [add_sub_cancel] at hh
    exact (not_le_of_gt h2) hh
  apply (not_le_of_gt h1)
  rw [add_assoc]
  calc
    ENNReal.ofReal r = ENNReal.ofReal a + ENNReal.ofReal (r-a) := by
      rw [← ENNReal.ofReal_add ha hz, add_sub_cancel]
    _ ≤ _ := by
      apply add_le_add_right
      apply (ENNReal.ofReal_le_ofReal (h _ hz)).trans
      rw [ENNReal.ofReal_add (mul_nonneg hw (pow_nonneg hp d)) he, ENNReal.ofReal_mul hw]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hb zero_le) _

theorem penalty_line (l : Charge C) (X Y : Diagram 1 C) {w : ℝ} (hw : 1/2 ≤ w) :
    penalty l (ENNReal.ofReal w) X Y = distance X Y := by
  have H := penalty_gap l X Y (show 0 ≤ w by linarith) (le_refl (0:ℝ))
    (by intro z hz; rw [pow_one]; nlinarith)
  rw [ENNReal.ofReal_zero, add_zero] at H
  exact le_antisymm (penalty_le _ _ _ _) H

theorem penalty_plane (l : Charge C) (X Y : Diagram 2 C) {w : ℝ} (hw : 0 < w) :
    distance X Y ≤ penalty l (ENNReal.ofReal w) X Y + ENNReal.ofReal (1/(16*w)) := by
  have hp : 0 < 16*w := by linarith
  apply penalty_gap l X Y hw.le (div_nonneg zero_le_one hp.le)
  intro z _
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith [sq_nonneg (8*w*z-1)]

end TensorTDA.R2.ReturnLoss

#print axioms TensorTDA.R2.ReturnLoss.back_natural
#print axioms TensorTDA.R2.ReturnLoss.back_weaken
#print axioms TensorTDA.R2.ReturnLoss.repair_at
#print axioms TensorTDA.R2.ReturnLoss.box_volume
#print axioms TensorTDA.R2.ReturnLoss.lintegral_box_le
#print axioms TensorTDA.R2.ReturnLoss.repair
#print axioms TensorTDA.R2.ReturnLoss.repair_of_loss
#print axioms TensorTDA.R2.ReturnLoss.loss_zero
#print axioms TensorTDA.R2.ReturnLoss.distance_le_root
#print axioms TensorTDA.R2.ReturnLoss.distance_eq_iInf_root
#print axioms TensorTDA.R2.ReturnLoss.rankCharge_finite
#print axioms TensorTDA.R2.ReturnLoss.rankCharge_contractive
#print axioms TensorTDA.R2.ReturnLoss.chain_back
#print axioms TensorTDA.R2.ReturnLoss.chain_back_middle
#print axioms TensorTDA.R2.ReturnLoss.defect_chain
#print axioms TensorTDA.R2.ReturnLoss.total_chain
#print axioms TensorTDA.R2.ReturnLoss.loss_subadditive
#print axioms TensorTDA.R2.ReturnLoss.loss_shift_left
#print axioms TensorTDA.R2.ReturnLoss.loss_mono
#print axioms TensorTDA.R2.ReturnLoss.loss_symm
#print axioms TensorTDA.R2.ReturnLoss.penalty_le
#print axioms TensorTDA.R2.ReturnLoss.penalty_triangle
#print axioms TensorTDA.R2.ReturnLoss.penalty_symm
#print axioms TensorTDA.R2.ReturnLoss.feasible_self
#print axioms TensorTDA.R2.ReturnLoss.penalty_self
#print axioms TensorTDA.R2.ReturnLoss.penalty_triangle_rank
#print axioms TensorTDA.R2.ReturnLoss.penalty_lower
#print axioms TensorTDA.R2.ReturnLoss.penalty_zero_iff
#print axioms TensorTDA.R2.ReturnLoss.distance_eq_iSup_penalty
#print axioms TensorTDA.R2.ReturnLoss.loss_shift_both
#print axioms TensorTDA.R2.ReturnLoss.penalty_mono
#print axioms TensorTDA.R2.ReturnLoss.rank_repair
#print axioms TensorTDA.R2.ReturnLoss.rank_root_formula
#print axioms TensorTDA.R2.ReturnLoss.penalty_gap
#print axioms TensorTDA.R2.ReturnLoss.penalty_line
#print axioms TensorTDA.R2.ReturnLoss.penalty_plane
