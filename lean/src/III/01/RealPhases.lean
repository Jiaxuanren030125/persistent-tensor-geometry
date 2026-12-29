import PointTest
import PhasesBridge

/-!
# Actual unbased spaces giving the staggered phase obstruction
-/

open CategoryTheory CategoryTheory.Functor
open TensorTDA.R2.PhaseMarks TensorTDA.R2.PhaseMarks.PacketTheory
open TensorTDA.R3.Bridge TensorTDA.R3.ArrayModel

noncomputable section
namespace TensorTDA.R3.Phases

open Row

variable {k : ℕ} {C : Calendar k} {s : ℝ} {r : Row}

/-- All values are path connected, including the early inactive groups.
This version does not require a change of support at the beginning. -/
def space (C : Calendar k) (r : Row) : Spaces ℝ := fibres C r ⋙ model

theorem pathConnected (C : Calendar k) (r : Row) (t : ℝ) :
    PathConnectedSpace ((space C r).obj t) :=
  inferInstanceAs (PathConnectedSpace (B ((fibres C r).obj t)))

theorem realizes (C : Calendar k) (r : Row) : Models C r (space C r) := by
  refine ⟨fun t _ _ => pathConnected C r t, ?_⟩
  let p := chosen (ray C r)
  let x : (space C r).obj (-8) := (p.pt ⊥).as
  have he : Delay.basedAt (space C r) (-8) x = p := p.determined
  refine ⟨x, ?_⟩
  rw [he]
  exact ⟨ArrayModel.iso (ray C r)⟩

def retag (hs : 0 ≤ s) (F : GroupArrow C r s) :
    fibres C r ⟶ (delay hs).T ⋙ fibres C r.other where
  app t := GrpCat.ofHom (AddMonoidHom.toMultiplicative (F.app t))
  naturality t u h := GrpCat.ext fun x => F.natural t u (leOfHom h) x

theorem space_strict (hs : 0 ≤ s) (h : PacketTheory.Exact C s) :
    (delay hs).Strict (space C X) (space C Y) := by
  obtain ⟨_, F, G, hF, hG⟩ := h
  apply Delay.Strict.post (A := fibres C X) (B := fibres C Y) _ model
  refine ⟨retag hs F, retag hs G, ?_, ?_⟩
  · apply NatTrans.ext
    funext t
    exact GrpCat.ext fun v => hF t v
  · apply NatTrans.ext
    funext t
    exact GrpCat.ext fun v => hG t v

lemma map_conjugate {A D : GrpCat.{0}} (a b : A ⟶ D)
    (c : D) (h : ∀ x : A, a x * c = c * b x) :
    (model ⋙ loc).map a = (model ⋙ loc).map b :=
  Cylinder.equal_of_homotopic (model.obj A) (f := model.map a) (g := model.map b)
    (homotopic_of_conjugate a.hom b.hom c h)

lemma map_pair {A D L : GrpCat.{0}} (a : A ⟶ D) (b : D ⟶ L) (r : A ⟶ L)
    (c : L) (h : ∀ x : A, b (a x) * c = c * r x) :
    (model ⋙ loc).map a ≫ (model ⋙ loc).map b = (model ⋙ loc).map r := by
  rw [← Functor.map_comp]
  exact map_conjugate (a ≫ b) r c h

theorem space_hc (hs : 0 ≤ s) (h : PacketTheory.Loose C s) :
    (delay hs).HC (space C X) (space C Y) := by
  obtain ⟨_, F, G, hF, hG⟩ := h
  refine ⟨whiskerRight (retag hs F) (model ⋙ loc), whiskerRight (retag hs G) (model ⋙ loc),
    ?_, ?_⟩
  · apply NatTrans.ext
    funext t
    obtain ⟨c, hc⟩ := hF t
    exact map_pair ((retag hs F).app t) ((retag hs G).app (t+s))
      ((fibres C X).map ((delay hs).arrow t)) (Multiplicative.ofAdd c) hc
  · apply NatTrans.ext
    funext t
    obtain ⟨c, hc⟩ := hG t
    exact map_pair ((retag hs G).app t) ((retag hs F).app (t+s))
      ((fibres C Y).map ((delay hs).arrow t)) (Multiplicative.ofAdd c) hc

theorem space_ihc_iff (C : Calendar k) (hs : 0 ≤ s) :
    (delay hs).Whole (space C X) (space C Y) ↔ 3 - C.gap ≤ s :=
  ⟨lower hs (realizes C X) (realizes C Y),
    fun h => (space_strict hs ((group_shift C s).2.mpr h)).whole⟩

theorem space_hi_iff (C : Calendar k) (hs : 0 ≤ s) :
    (delay hs).HI (space C X) (space C Y) ↔ 3 - C.gap ≤ s :=
  ⟨fun h => (space_ihc_iff C hs).mp h.whole,
    fun h => (space_strict hs ((group_shift C s).2.mpr h)).hi⟩

theorem space_hc_one (C : Calendar k) : (delay (s := 1) zero_le_one).HC (space C X) (space C Y) :=
  space_hc zero_le_one ((group_shift C 1).1.mpr le_rfl)

/-- A direct three-phase witness on the real line. -/
theorem witness :
    ∃ U V : Spaces ℝ, (delay (s := 1) zero_le_one).HC U V ∧
      ∀ (s : ℝ) (hs : 0 ≤ s),
        ((delay hs).Whole U V ↔ 7 / 3 ≤ s) ∧ ((delay hs).HI U V ↔ 7 / 3 ≤ s) := by
  let D := uniform 3 (by decide)
  have he : 3 - D.gap = 7 / 3 := by
    change (3 : ℝ) - 2 / (3 : ℕ) = _
    norm_num
  exact ⟨space D X, space D Y, space_hc_one D,
    fun s hs => ⟨(space_ihc_iff D hs).trans (by rw [he]), (space_hi_iff D hs).trans (by rw [he])⟩⟩

theorem space_hc_iff (C : Calendar k) (hs : 0 ≤ s) :
    (delay hs).HC (space C X) (space C Y) ↔ 1 ≤ s := by
  refine ⟨?_, fun h => space_hc hs ((group_shift C s).1.mpr h)⟩
  rintro ⟨f, g, hf, _⟩
  by_contra! hlt
  have h1 : ¬active Y (0+s) := by
    exact fun h => hlt.not_ge (by simpa [offset] using h.1)
  have h0 : active X 0 := by simp [active, offset]
  have h2 : active X (0+s+s) := by
    unfold active
    rw [show offset X = 0 from rfl]
    constructor <;> linarith
  have hD : Subsingleton ((fibres C Y).obj (0+s)) := fibre_inactive C h1
  obtain ⟨x, hx⟩ := on_at_start C
  have he : transit C X (twice_shift hs 0) x = 0 :=
    kills hD ((fibres C X).map ((delay hs).arrow 0)) (f.app 0) (g.app (0+s))
      (congrArg (fun m => m.app 0) hf) (Multiplicative.ofAdd x)
  have hh : (transit C X (twice_shift hs 0) x).val.h = x.val.h :=
    go_h (twice_shift hs 0) h0 h2 _
  apply hx
  rw [← hh, he]
  rfl

/-- The three feasibility sets for the same two actual space diagrams. -/
theorem triple (C : Calendar k) (s : ℝ) (hs : 0 ≤ s) :
    ((delay hs).HC (space C X) (space C Y) ↔ 1 ≤ s) ∧
    ((delay hs).Whole (space C X) (space C Y) ↔ 3 - C.gap ≤ s) ∧
    ((delay hs).HI (space C X) (space C Y) ↔ 3 - C.gap ≤ s) :=
  ⟨space_hc_iff C hs, space_ihc_iff C hs, space_hi_iff C hs⟩

theorem uniform_triple (n : ℕ) (hn : 2 ≤ n) :
    ∃ U V : Spaces ℝ,
      (∀ t, PathConnectedSpace (U.obj t) ∧ PathConnectedSpace (V.obj t)) ∧
      ∀ (s : ℝ) (hs : 0 ≤ s),
        ((delay hs).HC U V ↔ 1 ≤ s) ∧
        ((delay hs).Whole U V ↔ 3 - 2 / (n : ℝ) ≤ s) ∧
        ((delay hs).HI U V ↔ 3 - 2 / (n : ℝ) ≤ s) :=
  ⟨space (uniform n hn) X, space (uniform n hn) Y,
    fun t => ⟨pathConnected (uniform n hn) X t, pathConnected (uniform n hn) Y t⟩, triple (uniform n hn)⟩

theorem no_factor (c : ℝ) (hc : 0 ≤ c) (hlt : c < 3) :
    ∃ U V : Spaces ℝ, (delay (s := 1) zero_le_one).HC U V ∧
      ¬ (delay hc).Whole U V ∧ ¬ (delay hc).HI U V := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (2/(3-c)))
  have h₂ := (le_max_left (2 : ℝ) (2/(3-c))).trans hn.le
  have h₂' : 2 ≤ n := by exact_mod_cast h₂
  have hnpos : (0 : ℝ) < n := by linarith
  have h₃ := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right 2 _).trans_lt hn)
  have hgap : c < 3 - 2 / (n : ℝ) := by
    have ht : 2 / (n : ℝ) < 3 - c := (div_lt_iff₀ hnpos).mpr (by linarith)
    linarith
  obtain ⟨U, V, _, ha⟩ := uniform_triple n h₂'
  exact ⟨U, V, (ha 1 zero_le_one).1.mpr le_rfl,
    fun h => hgap.not_ge ((ha c hc).2.1.mp h), fun h => hgap.not_ge ((ha c hc).2.2.mp h)⟩

end TensorTDA.R3.Phases
end

