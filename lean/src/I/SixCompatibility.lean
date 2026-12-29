import ShortInverse
import TDA.General.Main

noncomputable section
namespace TensorTDA.ShortInverse.Existing
open scoped ENNReal

universe u
variable {K : Type u} [Field K] {A : Type u} [AddCommGroup A] [Module K A]
  {M N : Bifiltration K A} {d : ℝ}

def diagram (M : Bifiltration K A) (hM : Monotone M) : TDA.Erosion.Diagram.{u,u} K where
  obj p := M p
  map h := Submodule.inclusion (hM h)
  map_id _ := rfl
  map_comp _ _ := rfl

def toShift (hM : Monotone M) (hN : Monotone N) (f : Comparison M N d) :
    TDA.General.ShiftMap (diagram M hM) (diagram N hN) d where
  app := f.app
  comm h x := Subtype.ext (f.natural h x (Submodule.inclusion (hM h) x) rfl).symm

def fromShift (hM : Monotone M) (hN : Monotone N)
    (f : TDA.General.ShiftMap (diagram M hM) (diagram N hN) d) :
    Comparison M N d where
  app := f.app
  natural := by
    intro p q h x y he
    have hy : y = Submodule.inclusion (hM h) x := Subtype.ext he.symm
    subst y
    exact (congrArg Subtype.val (f.comm h x)).symm

theorem diagram_iff (hM : Monotone M) (hN : Monotone N) (hd : 0 ≤ d) :
    TDA.General.Interleaving (diagram M hM) (diagram N hN) hd ↔
    Nonempty (Interleaving M N d) := by
  constructor
  · rintro ⟨f,g,h,k⟩
    exact ⟨⟨fromShift hM hN f,fromShift hN hM g,
      fun p x => congrArg Subtype.val (h p x),fun p y => congrArg Subtype.val (k p y)⟩⟩
  · rintro ⟨w⟩
    exact ⟨toShift hM hN w.f,toShift hN hM w.g,
      fun p x => Subtype.ext (w.gf p x),fun p y => Subtype.ext (w.fg p y)⟩

variable {V E : Type} {n P m c : ℕ} {src dst : E → V}
  {label : V ⊕ E → Fin n → Bool} {b : Bool}

def six (K : Type u) [Field K] (P : ℕ) (src dst : E → V) (m c : ℕ)
    (label : V ⊕ E → Fin n → Bool) (b : Bool) : TDA.Erosion.Diagram.{u,u} K :=
  diagram (model K P src dst m c label b) model_mono

theorem finite_six [Fintype V] [Fintype E] [NeZero P] :
    TDA.General.PFD (six K P src dst m c label b) :=
  fun p => pfd p

theorem distance_six :
    TDA.General.interleavingDist (six K P src dst m c label false)
      (six K P src dst m c label true) =
    ENNReal.ofReal (distance K P src dst m c label) := by
  let Q : ℝ → Prop := fun t => Nonempty (Interleaving
    (model K P src dst m c label false) (model K P src dst m c label true) t)
  have hs : TDA.General.interleavingDist (six K P src dst m c label false)
      (six K P src dst m c label true) = TDA.infScale Q := by
    apply TDA.infScale_congr
    intro t ht
    exact ⟨fun ⟨hd,h⟩ => (diagram_iff _ _ hd).mp h,
      fun h => ⟨ht,(diagram_iff _ _ ht).mpr h⟩⟩
  have hq : Q (c+1 : ℕ) := ⟨lateInterleaving (c+1) le_rfl _ _⟩
  rw [hs,TDA.infScale_of_witness (Nat.cast_nonneg _) hq]
  rfl

theorem promised_gap (K : Type u) [Field K] [Nonempty V] [Nonempty E]
    (hl : Function.Injective label) (hc : Odd c) (hP : 4*c*(3*c) < P) :
    let r := TDA.General.interleavingDist (six K P src dst (3*c) c label false)
      (six K P src dst (3*c) c label true)
    (CycleColouring src dst (3*c) → r = 1) ∧
    (¬ThreeColouring src dst → r = ENNReal.ofReal ((c:ℝ)+1)) := by
  obtain ⟨h,k⟩ := real_gap (src := src) (dst := dst) K hl hc hP
  dsimp only
  rw [distance_six]
  exact ⟨fun h' => by rw [h h', ENNReal.ofReal_one],fun k' => by rw [k k']⟩


def zeroShift (hM : Monotone M) (f : TDA.General.Map (diagram M hM) (diagram M hM)) :
    Comparison M M 0 where
  app p := (Submodule.inclusion (hM (shift_le le_rfl p))).comp (f.app p)
  natural := by
    intro p q h x y he
    have hy : y = Submodule.inclusion (hM h) x := Subtype.ext he.symm
    subst y
    exact (congrArg Subtype.val (f.comm h x)).symm

theorem scalar_six [NeZero P] (hl : Function.Injective label)
    (f : TDA.General.Map (six K P src dst m c label b) (six K P src dst m c label b)) :
    ∃ k : K, ∀ p x, f.app p x = k • x := by
  obtain ⟨k,hk⟩ := scalar_endomorphism hl (zeroShift model_mono f)
  exact ⟨k,fun p x => Subtype.ext (hk p x)⟩

theorem indecomp_six [NeZero P] [Nonempty V] (hl : Function.Injective label) :
    TDA.General.Indecomp (six K P src dst m c label b) := by
  let p := shift (c+1 : ℕ) (anchor (c+1) .first)
  have hx : (1 : Space K V E P n) ∈ model K P src dst m c label b p := by
    rw [model_top]
    exact Submodule.mem_top
  let x : (six K P src dst m c label b).obj p := ⟨1,hx⟩
  have hn : x ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  refine ⟨⟨p,x,hn⟩,?_⟩
  intro f hf
  obtain ⟨k,hk⟩ := scalar_six hl f
  have he := hf p x
  rw [hk,hk,← mul_smul] at he
  have hz : k*k = k := smul_left_injective K hn he
  by_cases h : k = 0
  · left
    intro q y
    rw [hk,h,zero_smul]
  · right
    have h1 : k = 1 := mul_left_cancel₀ h (hz.trans (mul_one k).symm)
    intro q y
    rw [hk,h1,one_smul]

#print axioms TensorTDA.ShortInverse.Existing.indecomp_six
#print axioms TensorTDA.ShortInverse.Existing.diagram_iff
#print axioms TensorTDA.ShortInverse.Existing.finite_six
#print axioms TensorTDA.ShortInverse.Existing.distance_six
#print axioms TensorTDA.ShortInverse.Existing.promised_gap
end TensorTDA.ShortInverse.Existing
end

noncomputable section
namespace TensorTDA.ShortInverse.Existing
open scoped ENNReal DirectSum
open TDA.Erosion TDA.Erosion.Diagram

universe u
variable {K : Type u} [Field K] {M N X : Diagram.{u,u} K} {t : ℝ}

theorem retract_iso (hM : TDA.General.Indecomp M) (hX : TDA.General.Indecomp X)
    (s : TDA.General.Split X M) : Iso X M := by
  let f : TDA.General.Map M M :=
    { app := fun p => (s.inc.app p).comp (s.proj.app p)
      comm := by
        intro p q h x
        simp only [LinearMap.comp_apply,s.proj.comm,s.inc.comm] }
  have hi : ∀ p x, f.app p (f.app p x) = f.app p x := by
    intro p x
    simp only [f,LinearMap.comp_apply,s.leftInv]
  rcases hM.2 f hi with hz|hid
  · obtain ⟨p,x,hx⟩ := hX.1
    have he := hz p (s.inc.app p x)
    change s.inc.app p (s.proj.app p (s.inc.app p x)) = 0 at he
    rw [s.leftInv] at he
    exact False.elim (hx (by rw [← s.leftInv p x,he,map_zero]))
  · let e (p : Point) : X.obj p ≃ₗ[K] M.obj p :=
      LinearEquiv.ofBijective (s.inc.app p)
        ⟨Function.LeftInverse.injective (s.leftInv p),
          fun y => ⟨s.proj.app p y,hid p y⟩⟩
    exact ⟨e,fun _ _ h x => s.inc.comm h x⟩

theorem one_barcode (hM : TDA.General.Indecomp M) :
    TDA.General.Barcode M (fun _ : Unit => M) := by
  let Y (p : Point) (_ : Unit) := M.obj p
  let e (p : Point) : M.obj p ≃ₗ[K] (⨁ i, Y p i) :=
    { toFun := DirectSum.lof K Unit (Y p) ()
      invFun := DirectSum.component K Unit (Y p) ()
      left_inv := fun x => DirectSum.component.lof_self K (M := Y p) () x
      right_inv := by
        intro x
        apply DFinsupp.ext
        intro i
        cases i
        exact DirectSum.component.lof_self K (M := Y p) () _
      map_add' := map_add _
      map_smul' := map_smul _ }
  refine ⟨fun _ => hM,e,?_⟩
  intro p q h x
  exact (DirectSum.lmap_lof (fun _ : Unit => M.map h) () x).symm

theorem match_iff (hM : TDA.General.Indecomp M) (hN : TDA.General.Indecomp N)
    (ht : 0 ≤ t) (h0 : ¬ TDA.General.Interleaving M (family K TDA.emptyFamily) ht) :
    TDA.General.Matching M N ht ↔ TDA.General.Interleaving M N ht := by
  constructor
  · rintro ⟨I,J,X,Y,hX,hY,R,_,_,hp,hx,_⟩
    obtain ⟨s,_,hs⟩ := TDA.General.sum_splits hX.2
    obtain ⟨u,_,_⟩ := TDA.General.sum_splits hY.2
    obtain ⟨p,x,hne⟩ := hM.1
    obtain ⟨F,hF⟩ := hs p x
    have hne' : F.Nonempty := by
      by_contra hh
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hF
      exact hne hF.symm
    obtain ⟨i,_⟩ := hne'
    have ei := retract_iso hM (hX.1 i) (s i)
    have hr : ∃ j, R i j := by
      by_contra hn
      exact h0 ((hx i hn).of_iso_left ei)
    obtain ⟨j,hij⟩ := hr
    exact (hp i j hij).of_iso ei (retract_iso hN (hY.1 j) (u j))
  · intro h
    exact ⟨Unit,Unit,_,_,one_barcode hM,one_barcode hN,fun _ _ => True,
      fun _ _ _ _ _ => Subsingleton.elim _ _,fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => h,fun _ hn => False.elim (hn ⟨(),trivial⟩),
      fun _ hn => False.elim (hn ⟨(),trivial⟩)⟩

variable {V E : Type} {n P m c : ℕ} {src dst : E → V}
  {label : V ⊕ E → Fin n → Bool} {b : Bool}

theorem six_not_zero [Nonempty V] (ht : 0 ≤ t) :
    ¬ TDA.General.Interleaving (six K P src dst m c label b) (family K TDA.emptyFamily) ht := by
  rintro ⟨f,g,h,_⟩
  let p := shift (c+1 : ℕ) (anchor (c+1) .first)
  have hx : (1 : Space K V E P n) ∈ model K P src dst m c label b p := by
    rw [model_top]
    exact Submodule.mem_top
  let x : (six K P src dst m c label b).obj p := ⟨1,hx⟩
  have hz : f.app p x = 0 := by
    apply Subtype.ext
    funext i
    cases i
  have he := h p x
  rw [hz,map_zero] at he
  exact zero_ne_one (congrArg Subtype.val he)

theorem bottleneck_six [NeZero P] [Nonempty V] (hl : Function.Injective label) :
    TDA.General.bottleneckDist (six K P src dst m c label false)
      (six K P src dst m c label true) =
    ENNReal.ofReal (distance K P src dst m c label) := by
  rw [← distance_six]
  apply TDA.infScale_congr
  intro t ht
  exact ⟨fun ⟨h,h'⟩ => ⟨h,(match_iff (indecomp_six hl) (indecomp_six hl)
      h (six_not_zero h)).mp h'⟩,
    fun ⟨h,h'⟩ => ⟨h,(match_iff (indecomp_six hl) (indecomp_six hl)
      h (six_not_zero h)).mpr h'⟩⟩

#print axioms TensorTDA.ShortInverse.Existing.match_iff
#print axioms TensorTDA.ShortInverse.Existing.bottleneck_six
end TensorTDA.ShortInverse.Existing
end

noncomputable section
namespace TensorTDA.ShortInverse.Existing
open scoped ENNReal DirectSum
open TDA.Erosion TDA.Erosion.Diagram

universe u
variable {K : Type u} [Field K] {M N X Q : Diagram.{u,u} K} {t : ℝ} {ht : 0 ≤ t}

def Monic (X : Diagram.{u,u} K) : Prop :=
  ∀ {p q : Point} (h : p ≤ q), Function.Injective (X.map h)

def Embeds (X Q : Diagram.{u,u} K) (ht : 0 ≤ t) : Prop :=
  ∃ i : TDA.General.Map Q X, (∀ p, Function.Injective (i.app p)) ∧
    ∀ p x, ∃ y, i.app (TDA.shift p t) y = X.map (TDA.le_shift p ht) x

section Numerator

variable (D : TDA.General.ENData X ht) (hx : Monic X)

include hx in
theorem denominator_zero (p : Point) (u : D.upper p) (hu : u ∈ D.denominator p) : u = 0 := by
  apply Subtype.ext
  apply hx (TDA.le_shift p ht)
  exact (LinearMap.mem_ker.mp (D.killed p hu)).trans (map_zero _).symm

def qEmbed (hx : Monic X) (D : TDA.General.ENData X ht) (p : Point) :
    D.space p →ₗ[K] X.obj p :=
  (D.denominator p).liftQ (D.upper p).subtype (by
    intro u hu
    rw [denominator_zero D hx p u hu]
    exact Submodule.zero_mem _)

theorem qEmbed_mk (p : Point) (x : D.upper p) :
    qEmbed hx D p (Submodule.Quotient.mk x) = x.val := rfl

theorem qEmbed_injective (p : Point) : Function.Injective (qEmbed hx D p) := by
  intro x y
  refine Submodule.Quotient.induction_on _ x ?_
  intro u
  refine Submodule.Quotient.induction_on _ y ?_
  intro v h
  exact congrArg Submodule.Quotient.mk (Subtype.ext h : u = v)

theorem qEmbed_comm {p q : Point} (h : p ≤ q) (x : D.space p) :
    qEmbed hx D q (D.map h x) = X.map h (qEmbed hx D p x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro u
  rfl

end Numerator

theorem embed_of_en (hx : Monic X) (h : TDA.General.EN X Q ht) : Embeds X Q ht := by
  obtain ⟨D,e,he⟩ := h
  let i : TDA.General.Map Q X := {
    app p := (qEmbed hx D p).comp (e p).toLinearMap
    comm := by
      intro p q h x
      change qEmbed hx D q (e q (Q.map h x)) = X.map h (qEmbed hx D p (e p x))
      rw [he]
      exact qEmbed_comm D hx h _ }
  refine ⟨i,fun p => (qEmbed_injective D hx p).comp (e p).injective,?_⟩
  intro p x
  have H (q : Point) (z : X.obj (TDA.shift q (-t))) :
      X.map (TDA.Erosion.shift_neg_le ht q) z ∈ D.upper q := D.contains q ⟨z,rfl⟩
  have H' : X.map (TDA.le_shift p ht) x ∈ D.upper (TDA.shift p t) := by
    have aux (q r : Point) (he : TDA.shift r (-t) = q) (hl : q ≤ r)
        (y : X.obj q) : X.map hl y ∈ D.upper r := by
      subst q
      exact H r y
    exact aux _ _ (by simp [TDA.shift]) _ _
  refine ⟨(e _).symm (Submodule.Quotient.mk ⟨_,H'⟩),?_⟩
  change qEmbed hx D _ (e _ ((e _).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem en_of_embed (h : Embeds X Q ht) : TDA.General.EN X Q ht := by
  obtain ⟨i,hi,hs⟩ := h
  let D : TDA.General.ENData X ht := {
    upper p := LinearMap.range (i.app p)
    lower _ := ⊥
    upper_map := by
      rintro p q h _ ⟨x,rfl⟩
      exact ⟨_,i.comm h x⟩
    lower_map := by
      intro p q h x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]
    nested _ := bot_le
    contains := by
      rintro p _ ⟨x,rfl⟩
      have aux (q r : Point) (he : TDA.shift q t = r) (hl : q ≤ r)
          (y : X.obj q) : X.map hl y ∈ LinearMap.range (i.app r) := by
        subst r
        exact hs q y
      exact aux _ _ (by simp [TDA.shift]) _ x
    killed _ := bot_le }
  let j (p : Point) : Q.obj p →ₗ[K] D.space p :=
    (D.denominator p).mkQ.comp (i.app p).rangeRestrict
  have hb (p : Point) : Function.Bijective (j p) := by
    constructor
    · intro x y hxy
      have hz := sub_eq_zero.mpr hxy
      rw [← map_sub] at hz
      change (Submodule.Quotient.mk ((i.app p).rangeRestrict (x-y)) : D.space p) = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      have h0 : i.app p (x-y) = 0 := hz
      rw [map_sub,sub_eq_zero] at h0
      exact hi p h0
    · intro y
      refine Submodule.Quotient.induction_on _ y ?_
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
  refine ⟨D,fun p => LinearEquiv.ofBijective (j p) (hb p),?_⟩
  intro p q h x
  have he : (i.app q).rangeRestrict (Q.map h x) =
      D.upperMap h ((i.app p).rangeRestrict x) := Subtype.ext (i.comm h x)
  exact congrArg (Submodule.Quotient.mk (p := D.denominator q)) he

end TensorTDA.ShortInverse.Existing
end

noncomputable section
namespace TensorTDA.ShortInverse.Existing
open TDA.Erosion TDA.Erosion.Diagram

universe u
variable {K : Type u} [Field K] {M N X Q : Diagram.{u,u} K} {t : ℝ} {ht : 0 ≤ t}

theorem natural_shift (X : Diagram.{u,u} K) (ht : 0 ≤ t)
    {p q : Point} (h : p ≤ q) (x : X.obj p) :
    X.map (TDA.le_shift q ht) (X.map h x) =
    X.map (TDA.shift_mono h t) (X.map (TDA.le_shift p ht) x) := by
  rw [← LinearMap.comp_apply,X.map_comp,← LinearMap.comp_apply,X.map_comp]

theorem lift_embed (h : Embeds M Q ht) :
    ∃ (i : TDA.General.Map Q M) (f : TDA.General.ShiftMap M Q t),
      (∀ p, Function.Injective (i.app p)) ∧
      ∀ p x, i.app (TDA.shift p t) (f.app p x) = M.map (TDA.le_shift p ht) x := by
  obtain ⟨i,hi,hs⟩ := h
  let e (p : Point) := LinearEquiv.ofInjective (i.app p) (hi p)
  let l (p : Point) : M.obj p →ₗ[K] Q.obj (TDA.shift p t) :=
    (e (TDA.shift p t)).symm.toLinearMap.comp
      ((M.map (TDA.le_shift p ht)).codRestrict _ (fun x => hs p x))
  have hh (p : Point) (x : M.obj p) :
      i.app (TDA.shift p t) (l p x) = M.map (TDA.le_shift p ht) x := by
    let y : LinearMap.range (i.app (TDA.shift p t)) := ⟨_,hs p x⟩
    exact congrArg Subtype.val ((e (TDA.shift p t)).apply_symm_apply y)
  refine ⟨i,⟨l,?_⟩,hi,hh⟩
  intro p q h x
  apply hi _
  rw [hh,i.comm,hh,natural_shift M ht h x]

def post (f : TDA.General.ShiftMap M Q t) (j : TDA.General.Map Q N) :
    TDA.General.ShiftMap M N t where
  app p := (j.app _).comp (f.app p)
  comm := by
    intro p q h x
    simp only [LinearMap.comp_apply,f.comm,j.comm]

theorem post_comp (i : TDA.General.Map Q M) (j : TDA.General.Map Q N)
    (f : TDA.General.ShiftMap M Q t) (g : TDA.General.ShiftMap N Q t)
    (hj : ∀ p, Function.Injective (j.app p))
    (hf : ∀ p x, i.app (TDA.shift p t) (f.app p x) = M.map (TDA.le_shift p ht) x)
    (hg : ∀ p x, j.app (TDA.shift p t) (g.app p x) = N.map (TDA.le_shift p ht) x)
    (p : Point) (x : M.obj p) :
    (post g i).app (TDA.shift p t) ((post f j).app p x) =
      M.map ((TDA.le_shift p ht).trans (TDA.le_shift _ ht)) x := by
  have he (q : Point) (y : Q.obj q) :
      g.app q (j.app q y) = Q.map (TDA.le_shift q ht) y := by
    apply hj _
    rw [hg,j.comm]
  simp only [post,LinearMap.comp_apply,he,i.comm,hf]
  rw [← LinearMap.comp_apply,M.map_comp]

theorem interleaving_of_embeddings (hm : Embeds M Q ht) (hn : Embeds N Q ht) :
    TDA.General.Interleaving M N ht := by
  obtain ⟨i,f,hi,hf⟩ := lift_embed hm
  obtain ⟨j,g,hj,hg⟩ := lift_embed hn
  exact ⟨post f j,post g i,post_comp (ht := ht) i j f g hj hf hg,post_comp (ht := ht) j i g f hi hg hf⟩

section Joint
variable (ht : 0 ≤ t) (f : TDA.General.ShiftMap M N t) (g : TDA.General.ShiftMap N M t)

def joint (p : Point) : Submodule K (M.obj p × N.obj p) where
  carrier := {z | f.app p z.1 = N.map (TDA.le_shift p ht) z.2 ∧
    g.app p z.2 = M.map (TDA.le_shift p ht) z.1}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp [map_add,a,b,c,d]
  smul_mem' := by
    rintro k x ⟨a,b⟩
    simp [a,b]

def jointMap {p q : Point} (h : p ≤ q) : joint ht f g p →ₗ[K] joint ht f g q :=
  (((M.map h).prodMap (N.map h)).comp (joint ht f g p).subtype).codRestrict _ (by
    intro z
    refine ⟨?_,?_⟩
    · change f.app q (M.map h z.val.1) =
        N.map (TDA.le_shift q ht) (N.map h z.val.2)
      rw [f.comm,z.property.1,natural_shift _ ht h]
    · change g.app q (N.map h z.val.2) =
        M.map (TDA.le_shift q ht) (M.map h z.val.1)
      rw [g.comm,z.property.2,natural_shift _ ht h])

def jointDiagram : Diagram.{u,u} K where
  obj p := joint ht f g p
  map h := jointMap ht f g h
  map_id p := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact Prod.ext (LinearMap.congr_fun (M.map_id p) x.val.1)
      (LinearMap.congr_fun (N.map_id p) x.val.2)
  map_comp := by
    intro p q r h k
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact Prod.ext (LinearMap.congr_fun (M.map_comp h k) x.val.1)
      (LinearMap.congr_fun (N.map_comp h k) x.val.2)

def jointLeft : TDA.General.Map (jointDiagram ht f g) M where
  app p := (LinearMap.fst K _ _).comp (joint ht f g p).subtype
  comm _ _ := rfl

def jointRight : TDA.General.Map (jointDiagram ht f g) N where
  app p := (LinearMap.snd K _ _).comp (joint ht f g p).subtype
  comm _ _ := rfl

end Joint

theorem embeddings_of_interleaving (hm : Monic M) (hn : Monic N)
    (h : TDA.General.Interleaving M N ht) :
    ∃ Q, Embeds M Q ht ∧ Embeds N Q ht := by
  obtain ⟨f,g,hf,hg⟩ := h
  refine ⟨jointDiagram ht f g,⟨jointLeft ht f g,?_,?_⟩,⟨jointRight ht f g,?_,?_⟩⟩
  · intro p x y he
    apply Subtype.ext
    refine Prod.ext he (hn (TDA.le_shift p ht) ?_)
    exact x.property.1.symm.trans ((congrArg (f.app p) he).trans y.property.1)
  · intro p x
    refine ⟨⟨(M.map (TDA.le_shift p ht) x,f.app p x),?_,(hf p x).trans (LinearMap.congr_fun
      (M.map_comp (TDA.le_shift p ht) (TDA.le_shift _ ht)) x).symm⟩,rfl⟩
    exact f.comm (TDA.le_shift p ht) x
  · intro p x y he
    apply Subtype.ext
    refine Prod.ext (hm (TDA.le_shift p ht) ?_) he
    exact x.property.2.symm.trans ((congrArg (g.app p) he).trans y.property.2)
  · intro p y
    refine ⟨⟨(g.app p y,N.map (TDA.le_shift p ht) y),(hg p y).trans (LinearMap.congr_fun
      (N.map_comp (TDA.le_shift p ht) (TDA.le_shift _ ht)) y).symm,?_⟩,rfl⟩
    exact g.comm (TDA.le_shift p ht) y

theorem monic_common_iff (hm : Monic M) (hn : Monic N) (ht : 0 ≤ t) :
    (∃ Q, TDA.General.EN M Q ht ∧ TDA.General.EN N Q ht) ↔
      TDA.General.Interleaving M N ht := by
  constructor
  · rintro ⟨Q,h1,h2⟩
    exact interleaving_of_embeddings (embed_of_en hm h1) (embed_of_en hn h2)
  · intro h
    obtain ⟨Q,h1,h2⟩ := embeddings_of_interleaving hm hn h
    exact ⟨Q,en_of_embed h1,en_of_embed h2⟩

#print axioms TensorTDA.ShortInverse.Existing.monic_common_iff
end TensorTDA.ShortInverse.Existing
end

noncomputable section
namespace TensorTDA.ShortInverse.Existing
open scoped ENNReal DirectSum
open TDA.Erosion TDA.Erosion.Diagram

universe u
variable {K : Type u} [Field K] {M N X Q : Diagram.{u,u} K} {t : ℝ} {ht : 0 ≤ t}

theorem iso_sum_unique {I : Type} (Y : I → Diagram.{u,u} K)
    (i : I) (hi : ∀ j, j = i) : Iso (Y i) (sum Y) := by
  classical
  let e (p : Point) : (Y i).obj p ≃ₗ[K] (⨁ j, (Y j).obj p) :=
    { toFun := DirectSum.lof K I (fun j => (Y j).obj p) i
      invFun := DirectSum.component K I (fun j => (Y j).obj p) i
      left_inv := fun x => DirectSum.component.lof_self K (M := fun j => (Y j).obj p) i x
      right_inv := by
        intro x
        apply DFinsupp.ext
        intro j
        rw [hi j]
        exact DirectSum.component.lof_self K (M := fun j => (Y j).obj p) i _
      map_add' := map_add _
      map_smul' := map_smul _ }
  refine ⟨e,?_⟩
  intro p q h x
  exact (DirectSum.lmap_lof (fun j => (Y j).map h) i x).symm

theorem retract_surj (hM : TDA.General.Indecomp M) (hX : TDA.General.Indecomp X)
    (s : TDA.General.Split X M) (p : Point) : Function.Surjective (s.inc.app p) := by
  let f : TDA.General.Map M M :=
    { app := fun p => (s.inc.app p).comp (s.proj.app p)
      comm := by
        intro r q h x
        simp only [LinearMap.comp_apply,s.proj.comm,s.inc.comm] }
  have hi : ∀ q x, f.app q (f.app q x) = f.app q x := by
    intro q x
    simp only [f,LinearMap.comp_apply,s.leftInv]
  rcases hM.2 f hi with hz|hid
  · obtain ⟨q,x,hx⟩ := hX.1
    have he := hz q (s.inc.app q x)
    change s.inc.app q (s.proj.app q (s.inc.app q x)) = 0 at he
    rw [s.leftInv] at he
    exact False.elim (hx (by rw [← s.leftInv q x,he,map_zero]))
  · exact fun y => ⟨s.proj.app p y,hid p y⟩

theorem refined_en (hM : TDA.General.Indecomp M) :
    TDA.General.Refined M Q ht ↔ TDA.General.EN M Q ht := by
  constructor
  · rintro ⟨J,X,Y,hX,he,hQ⟩
    obtain ⟨s,ho,hs⟩ := TDA.General.sum_splits hX.2
    obtain ⟨p,x,hne⟩ := hM.1
    obtain ⟨F,hF⟩ := hs p x
    have hne' : F.Nonempty := by
      by_contra hh
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hF
      exact hne hF.symm
    obtain ⟨i,_⟩ := hne'
    have hu (j : J) : j = i := by
      by_contra hj
      obtain ⟨q,y,hy⟩ := (hX.1 j).1
      obtain ⟨z,hz⟩ := retract_surj hM (hX.1 i) (s i) q ((s j).inc.app q y)
      have h := ho j i hj q z
      rw [hz,(s j).leftInv] at h
      exact hy h
    have ei := retract_iso hM (hX.1 i) (s i)
    have eq := hQ.trans (iso_sum_unique Y i hu).symm
    exact (TDA.General.en_target_iff eq).mpr (TDA.General.en_transport ei.symm (he i))
  · intro h
    exact ⟨Unit,_,fun _ => Q,one_barcode hM,fun _ => h,
      iso_sum_unique (fun _ => Q) () (fun _ => Subsingleton.elim _ _)⟩

theorem common_iff (hM : TDA.General.Indecomp M) (hN : TDA.General.Indecomp N)
    (hm : Monic M) (hn : Monic N) (ht : 0 ≤ t) :
    TDA.General.HasCommon M N ht ↔ TDA.General.Interleaving M N ht := by
  rw [← monic_common_iff hm hn ht]
  simp only [TDA.General.HasCommon,refined_en hM,refined_en hN]

variable {V E : Type} {n P m c : ℕ} {src dst : E → V}
  {label : V ⊕ E → Fin n → Bool} {b : Bool}

theorem monic_six : Monic (six K P src dst m c label b) := by
  intro p q h x y he
  exact Subtype.ext (congrArg (fun z : model K P src dst m c label b q => z.val) he)

theorem refinement_six [NeZero P] [Nonempty V] (hl : Function.Injective label) :
    TDA.General.refinementDist (six K P src dst m c label false)
      (six K P src dst m c label true) =
    ENNReal.ofReal (distance K P src dst m c label) := by
  rw [← distance_six]
  apply TDA.infScale_congr
  intro t _
  exact ⟨fun ⟨h,h'⟩ => ⟨h,(common_iff (indecomp_six hl) (indecomp_six hl)
      monic_six monic_six h).mp h'⟩,
    fun ⟨h,h'⟩ => ⟨h,(common_iff (indecomp_six hl) (indecomp_six hl)
      monic_six monic_six h).mpr h'⟩⟩

#print axioms TensorTDA.ShortInverse.Existing.refined_en
#print axioms TensorTDA.ShortInverse.Existing.common_iff
#print axioms TensorTDA.ShortInverse.Existing.refinement_six
end TensorTDA.ShortInverse.Existing
end

#print axioms TensorTDA.ShortInverse.Existing.scalar_six
