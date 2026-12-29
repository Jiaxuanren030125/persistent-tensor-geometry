import Comparison

/-!
# A relative cube argument for a split weak equivalence

The two homotopies agree on the image of the section but can move it.
A collar on the boundary converts them to relative homotopies.
-/

noncomputable section
open scoped unitInterval
open CategoryTheory
namespace TensorTDA.R3.Bridge.Collar

local instance : ContinuousMul I :=
  ⟨Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _⟩

def squeeze (t : I) : I :=
  ⟨min 1 (max 0 (3 * (t : ℝ) - 1)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

def taper (t : I) : I :=
  ⟨min 1 (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ)))),
    le_min zero_le_one (le_min (mul_nonneg (by norm_num) t.property.1)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr t.property.2))), min_le_left _ _⟩

lemma squeeze_zero : squeeze 0 = 0 := by ext; norm_num [squeeze]
lemma squeeze_one : squeeze 1 = 1 := by ext; norm_num [squeeze]
lemma taper_zero : taper 0 = 0 := by ext; norm_num [taper]
lemma taper_one : taper 1 = 0 := by ext; norm_num [taper]

lemma squeeze_cont : Continuous squeeze := by unfold squeeze; fun_prop
lemma taper_cont : Continuous taper := by unfold taper; fun_prop

lemma taper_full (t : I) (h : squeeze t ≠ 0) (k : squeeze t ≠ 1) : taper t = 1 := by
  have hx : 0 < 3 * (t : ℝ) - 1 := by
    by_contra! e
    apply h
    apply Subtype.ext
    exact (congrArg (min (1 : ℝ)) (max_eq_left e)).trans (min_eq_right zero_le_one)
  have hy : 3 * (t : ℝ) - 1 < 1 := by
    by_contra! e
    exact k (Subtype.ext (min_eq_left (e.trans (le_max_right _ _))))
  exact Subtype.ext (min_eq_left (le_min (by linarith) (by linarith)))

variable {n : ℕ}

def squash (x : Fin n → I) := fun i => squeeze (x i)
def speed (x : Fin n → I) : I := ∏ i, taper (x i)

lemma squash_cont : Continuous (squash (n := n)) :=
  continuous_pi fun i => squeeze_cont.comp (continuous_apply i)

lemma speed_cont : Continuous (speed (n := n)) := by
  unfold speed
  exact continuous_finsetProd _ (fun i _ => taper_cont.comp (continuous_apply i))

lemma speed_zero {x : Fin n → I} (hx : x ∈ Cube.boundary _) : speed x = 0 := by
  obtain ⟨i, hi⟩ := hx
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with h | h <;> simp [h, taper_zero, taper_one]

lemma squash_or_speed (x : Fin n → I) : squash x ∈ Cube.boundary _ ∨ speed x = 1 := by
  by_cases h : squash x ∈ Cube.boundary _
  · exact Or.inl h
  · right
    exact Finset.prod_eq_one (fun i _ => taper_full (x i)
      (fun e => h ⟨i, Or.inl e⟩) (fun e => h ⟨i, Or.inr e⟩))

def deform (t : I) (x : Fin n → I) := fun i => Set.Icc.convexComb (x i) (squeeze (x i)) t

lemma deform_face {x : Fin n → I} (hx : x ∈ Cube.boundary _) (t : I) :
    deform t x ∈ Cube.boundary _ := by
  obtain ⟨i, hi⟩ := hx
  use i
  rcases hi with h | h <;> simp [deform, h, squeeze_zero, squeeze_one]

lemma squash_face {x : Fin n → I} (hx : x ∈ Cube.boundary _) :
    squash x ∈ Cube.boundary _ := by
  obtain ⟨i, hi⟩ := hx
  use i
  rcases hi with h | h <;> simp [squash, h, squeeze_zero, squeeze_one]

lemma deform_cont : Continuous (fun a : I × (Fin n → I) => deform a.1 a.2) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun a : I × (Fin n → I) => a.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact Set.Icc.continuous_convexComb_prod.comp
    (hc.prodMk ((squeeze_cont.comp hc).prodMk continuous_fst))

variable {Y : Type} [TopologicalSpace Y] {y : Y}

lemma squeeze_rel (p : C((Fin n → I), Y)) (hp : ∀ x ∈ Cube.boundary _, p x = y) :
    p.HomotopicRel (p.comp ⟨squash, squash_cont⟩) (Cube.boundary _) := by
  refine ⟨{
    toFun := fun a => p (deform a.1 a.2)
    continuous_toFun := p.continuous.comp deform_cont
    map_zero_left := fun x => congrArg p (funext fun _ => Set.Icc.convexComb_zero _ _)
    map_one_left := fun x => congrArg p (funext fun _ => Set.Icc.convexComb_one _ _)
    prop' := fun t x hx => (hp _ (deform_face hx t)).trans (hp x hx).symm }⟩

def endMap (p : C((Fin n → I), Y)) (H : C(I × Y, Y)) : C((Fin n → I), Y) :=
  H.comp (ContinuousMap.prodMk ⟨speed, speed_cont⟩ (p.comp ⟨squash, squash_cont⟩))

lemma sweep_rel (p : C((Fin n → I), Y)) (H : C(I × Y, Y)) (u : C(Y,Y))
    (hu : ∀ z, H (0,z) = u z) :
    (u.comp (p.comp ⟨squash, squash_cont⟩)).HomotopicRel (endMap p H) (Cube.boundary _) := by
  refine ⟨{
    toFun := fun a => H (a.1 * speed a.2, p (squash a.2))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · exact H.continuous.comp ((continuous_fst.mul (speed_cont.comp continuous_snd)).prodMk
      (p.continuous.comp (squash_cont.comp continuous_snd)))
  · intro x
    simp [hu]
  · intro x
    simp [endMap]
  · intro t x hx
    simp [speed_zero hx, hu]

lemma relative (p : C((Fin n → I), Y)) (hp : ∀ x ∈ Cube.boundary _, p x = y)
    (H K : C(I × Y, Y)) (u : C(Y,Y))
    (h : ∀ z, H (0,z) = z) (k : ∀ z, K (0,z) = u z)
    (hk : ∀ z, H (1,z) = K (1,z)) (hy : ∀ t, H (t,y) = K (t,y)) :
    p.HomotopicRel (u.comp p) (Cube.boundary _) := by
  have e : endMap p H = endMap p K := by
    ext x
    change H (speed x, p (squash x)) = K (speed x, p (squash x))
    rcases squash_or_speed x with hx | hx
    · rw [hp _ hx, hy]
    · rw [hx, hk]
  have hs := sweep_rel p H (ContinuousMap.id _) h
  rw [e] at hs
  exact ((squeeze_rel p hp).trans hs).trans
    ((sweep_rel p K u k).symm.trans
      (ContinuousMap.HomotopicRel.comp_continuousMap (squeeze_rel p hp) u).symm)

lemma weak_section {X Z : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Z]
    (i : X ⟶ Z) (r : Z ⟶ X) (hr : ∀ x, r (i x) = x)
    (H K : C(I × Z, Z)) (h : ∀ z, H (0,z) = z) (k : ∀ z, K (0,z) = i (r z))
    (hk : ∀ z, H (1,z) = K (1,z)) (hy : ∀ x t, H (t,i x) = K (t,i x)) :
    Weak i := by
  constructor
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  intro x m
  let pull (p : GenLoop (Fin (m+1)) Z (i x)) : GenLoop (Fin (m+1)) X x :=
    ⟨r.hom.comp p.val, fun v hv => (congrArg r (p.property v hv)).trans (hr x)⟩
  let R : HomotopyGroup.Pi (m+1) Z (i x) → HomotopyGroup.Pi (m+1) X x :=
    Quotient.map (sa := GenLoop.Homotopic.setoid (Fin (m+1)) (i x))
      (sb := GenLoop.Homotopic.setoid (Fin (m+1)) x) pull
      (fun _ _ e => ContinuousMap.HomotopicRel.comp_continuousMap e r.hom)
  refine Function.bijective_iff_has_inverse.mpr ⟨R, ?_, ?_⟩
  · rintro ⟨p⟩
    apply congrArg (Quotient.mk (GenLoop.Homotopic.setoid (Fin (m+1)) x))
    exact GenLoop.ext _ _ (fun v => hr (p v))
  · rintro ⟨p⟩
    exact Quotient.sound (relative p.val p.property H K (i.hom.comp r.hom) h k hk (hy x)).symm

end TensorTDA.R3.Bridge.Collar
end

