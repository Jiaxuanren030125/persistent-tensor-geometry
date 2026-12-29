import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
# A functorial topological model of a group

A point upstairs is an array of weighted labels. Each slot has at most
one label of nonzero weight. We record its weight against *every subset*
of the label set, so pushforward is continuous even for noninjective maps.
There is no normalization condition. At least one weight is nonzero.
-/

noncomputable section
open scoped Classical unitInterval
open CategoryTheory Topology
namespace TensorTDA.R3.ArrayModel

abbrev Slot := ℕ × ℕ

def Good {G : Type} (z : Slot → Set G → ℝ) : Prop :=
  (∀ i, ∃ g : G, ∀ S : Set G, z i S = if g ∈ S then z i Set.univ else 0) ∧
  ∃ i, z i Set.univ ≠ 0

abbrev E (G : Type) := {z : Slot → Set G → ℝ // Good z}

variable {G H K : Type}

def vertex (g : G) : E G := ⟨fun _ S => if g ∈ S then 1 else 0,
  fun _ => ⟨g, fun S => by simp⟩, ⟨(0, 0), by simp⟩⟩

def push (f : G → H) (x : E G) : E H :=
  ⟨fun i S => x.val i (f ⁻¹' S), by
    constructor
    · intro i
      obtain ⟨g, hg⟩ := x.property.1 i
      exact ⟨f g, fun S => hg (f ⁻¹' S)⟩
    · exact x.property.2⟩

lemma push_vertex (f : G → H) (g : G) : push f (vertex g) = vertex (f g) := by
  apply Subtype.ext
  funext i S
  simp [push, vertex]

lemma push_id (x : E G) : push id x = x := rfl
lemma push_comp (f : G → H) (g : H → K) (x : E G) :
    push g (push f x) = push (g ∘ f) x := rfl

lemma coord (i : Slot) (S : Set G) : Continuous (fun x : E G => x.val i S) :=
  (continuous_apply S).comp ((continuous_apply i).comp continuous_subtype_val)

lemma continuous_push (f : G → H) : Continuous (push f) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun S => coord i (f ⁻¹' S)) _

/-! The old coordinate fades to zero before the new coordinate is inserted.
At every positive time some full copy of the second input is already visible. -/

def w (t : unitInterval) (i : Slot) : ℝ := t.val * (i.1+1 : ℝ)
def re (i : Slot) : Slot := Nat.unpair i.2

def mix (t : unitInterval) (x y : E G) : E G :=
  ⟨fun i S => max (1 - w t i) 0 * x.val i S + max (w t i - 1) 0 * y.val (re i) S, by
    constructor
    · intro i
      rcases le_total (w t i) 1 with h | h
      · obtain ⟨g, hg⟩ := x.property.1 i
        refine ⟨g, fun S => ?_⟩
        dsimp only
        rw [max_eq_right (sub_nonpos.mpr h), hg S]
        split <;> simp
      · obtain ⟨g, hg⟩ := y.property.1 (re i)
        refine ⟨g, fun S => ?_⟩
        dsimp only
        rw [max_eq_right (sub_nonpos.mpr h), hg S]
        split <;> simp
    · rcases t.property.1.eq_or_lt with h | h
      · obtain ⟨i, hi⟩ := x.property.2
        exact ⟨i, by simp [w, ← h, hi]⟩
      · obtain ⟨⟨m,n⟩, hy⟩ := y.property.2
        obtain ⟨a, ha⟩ := exists_nat_gt (1 / t.val)
        let i := (a, Nat.pair m n)
        have hi : 1 < w t i := by
          change 1 < t.val * (a+1 : ℝ)
          have := (div_lt_iff₀ h).mp ha
          linarith
        have hr : re i = (m,n) := by simp [re, i]
        refine ⟨i, ?_⟩
        dsimp only
        rw [max_eq_right (sub_nonpos.mpr hi.le), zero_mul, zero_add, hr,
          max_eq_left (sub_nonneg.mpr hi.le)]
        exact mul_ne_zero (sub_ne_zero.mpr hi.ne') hy⟩

lemma mix_zero (x y : E G) : mix 0 x y = x := by
  apply Subtype.ext
  funext i S
  simp [mix, w]

lemma mix_one (x x' y : E G) : mix 1 x y = mix 1 x' y := by
  apply Subtype.ext
  funext i S
  have h : 1 ≤ w 1 i := by simp [w]
  simp [mix, max_eq_right (sub_nonpos.mpr h)]

lemma mix_cont {T : Type*} [TopologicalSpace T]
    {t : T → unitInterval} {x y : T → E G}
    (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => mix (t a) (x a) (y a)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro S
  have hw : Continuous (fun a => w (t a) i) := (continuous_subtype_val.comp ht).mul continuous_const
  exact (((continuous_const.sub hw).max continuous_const).mul ((coord i S).comp hx)).add
    (((hw.sub continuous_const).max continuous_const).mul ((coord (re i) S).comp hy))

instance contractible [One G] : ContractibleSpace (E G) := by
  rw [contractible_iff_id_nullhomotopic]
  let v := vertex (1 : G)
  refine ⟨mix 1 v v, ⟨{
    toFun := fun a => mix a.1 a.2 v
    continuous_toFun := mix_cont continuous_fst continuous_snd continuous_const
    map_zero_left := fun x => mix_zero x v
    map_one_left := fun x => mix_one x v v }⟩⟩

variable [Group G] [Group H] [Group K]

instance action : MulAction G (E G) where
  smul g x := push (g * ·) x
  one_smul x := by
    change push ((1 : G) * ·) x = x
    simp only [one_mul]
    rfl
  mul_smul a b x := by
    change push (a * b * ·) x = push (a * ·) (push (b * ·) x)
    rw [push_comp]
    simp [Function.comp_def, mul_assoc]

instance contAction : ContinuousConstSMul G (E G) :=
  ⟨fun g => continuous_push (g * ·)⟩

abbrev B (G : Type) [Group G] := Quotient (MulAction.orbitRel G (E G))
def proj (x : E G) : B G := Quotient.mk _ x

theorem cover : IsQuotientCoveringMap (proj (G := G)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := continuous_push (g * ·)
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨i, hi⟩ := x.property.2
    obtain ⟨g, hg⟩ := x.property.1 i
    let U := {z : E G | z.val i {g} ≠ 0}
    have ho : IsOpen U := isOpen_ne_fun (coord i {g}) continuous_const
    refine ⟨U, ho.mem_nhds (by show x.val i {g} ≠ 0; simpa [hg {g}] using hi), ?_⟩
    rintro a ⟨_, ⟨z, hz, rfl⟩, ha⟩
    obtain ⟨b, hb⟩ := z.property.1 i
    change z.val i {g} ≠ 0 at hz
    change z.val i ((a * ·) ⁻¹' {g}) ≠ 0 at ha
    have e : b = g := by
      by_contra hn
      exact hz ((hb _).trans (if_neg (show b ∉ ({g} : Set G) from hn)))
    subst b
    have h : a * g = g := by
      by_contra hn
      exact ha ((hb _).trans (if_neg (show g ∉ ((a * ·) ⁻¹' {g}) from hn)))
    exact mul_right_cancel (h.trans (one_mul g).symm)

/-- The distinguished point is represented by constant unit labels. -/
def pt (G : Type) [Group G] : B G := proj (vertex (1 : G))

lemma push_smul (f : G →* H) (g : G) (x : E G) :
    push f (g • x) = f g • push f x := by
  change push f (push (g * ·) x) = push (f g * ·) (push f x)
  rw [push_comp, push_comp]
  simp [Function.comp_def]

def projectMap (f : G →* H) : C(B G, B H) where
  toFun := Quotient.map (push f) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨f g, (push_smul f g y).symm⟩)
  continuous_toFun := cover.toIsQuotientMap.continuous_iff.mpr
    (cover.continuous.comp (continuous_push f))

lemma projectMap_proj (f : G →* H) (x : E G) :
    projectMap f (proj x) = proj (push f x) := rfl

lemma projectMap_pt (f : G →* H) : projectMap f (pt G) = pt H := by
  simp [pt, projectMap_proj, push_vertex]

/-- An actual functor including all, even non-injective, homomorphisms. -/
def model : GrpCat.{0} ⥤ TopCat.{0} where
  obj G := TopCat.of (B G)
  map f := TopCat.ofHom (projectMap f.hom)
  map_id G := by
    apply TopCat.ext
    rintro ⟨x⟩
    rfl
  map_comp f g := by
    apply TopCat.ext
    rintro ⟨x⟩
    rfl

/-- Equivariant interpolation upstairs descends because this particular
quotient map is open, hence remains a quotient after product with I. -/
def sweep (f : G →* H) (a b : C(E G, E H))
    (ha : ∀ g : G, ∀ x, a (g • x) = f g • a x)
    (hb : ∀ g : G, ∀ x, b (g • x) = f g • b x) :
    C(unitInterval × B G, B H) where
  toFun z := Quotient.lift (fun x => proj (mix z.1 (a x) (b x))) (by
    rintro x y ⟨g, rfl⟩
    rw [ha, hb]
    exact cover.map_smul (f g) (e := mix z.1 (a y) (b y))) z.2
  continuous_toFun := by
    have h : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) (proj (G := G))) :=
      IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk
    apply h.continuous_comp_iff.mp
    exact cover.continuous.comp (mix_cont continuous_fst (a.continuous.comp continuous_snd)
      (b.continuous.comp continuous_snd))

theorem homotopic_of_lifts (f : G →* H) (a b : C(E G, E H))
    (ha : ∀ g : G, ∀ x, a (g • x) = f g • a x)
    (hb : ∀ g : G, ∀ x, b (g • x) = f g • b x)
    (u v : C(B G, B H)) (hu : ∀ x, u (proj x) = proj (a x))
    (hv : ∀ x, v (proj x) = proj (b x)) : u.Homotopic v := by
  let c := (sweep f b b hb hb).comp (ContinuousMap.prodMk (ContinuousMap.const (B G) 1)
    (ContinuousMap.id _))
  have h₁ : u.Homotopic c := by
    refine ⟨{ toContinuousMap := sweep f a b ha hb
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · rintro ⟨x⟩
      change proj (mix 0 (a x) (b x)) = u (proj x)
      rw [mix_zero, hu]
    · rintro ⟨x⟩
      exact congrArg proj (mix_one (a x) (b x) (b x))
  have h₂ : v.Homotopic c := by
    refine ⟨{ toContinuousMap := sweep f b b hb hb
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · rintro ⟨x⟩
      change proj (mix 0 (b x) (b x)) = v (proj x)
      rw [mix_zero, hv]
    · exact fun _ => rfl
  exact h₁.trans h₂.symm

/-- Conjugate homomorphisms give freely homotopic model maps. -/
theorem homotopic_of_conjugate (f g : G →* H) (c : H) (h : ∀ x, f x * c = c * g x) :
    (projectMap f).Homotopic (projectMap g) := by
  let a : C(E G, E H) := ⟨push f, continuous_push f⟩
  let b : C(E G, E H) := ⟨fun x => c • push g x, (continuous_const_smul c).comp (continuous_push g)⟩
  have hb : ∀ x : G, ∀ y, b (x • y) = f x • b y := by
    intro x y
    change c • push g (x • y) = f x • c • push g y
    rw [push_smul, ← mul_smul, ← mul_smul, h]
  exact homotopic_of_lifts f a b (push_smul f) hb _ _ (fun _ => rfl)
    (fun x => (cover.map_smul c (e := push g x)).symm)

end TensorTDA.R3.ArrayModel
end

