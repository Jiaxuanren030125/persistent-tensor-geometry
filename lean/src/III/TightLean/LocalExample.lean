import TightWindows

/-!
# A sharp one-sided local example over every field

The base module is the indicator of the union of two upper quadrants.
Its perturbation carries two generators at the shifted anchors, merged later.
The argument computes both distances in the real plane, without a sampled grid.
-/

noncomputable section
namespace PTG.TightWindows.LocalExample

open scoped NNReal ENNReal
universe u
variable {K : Type u} [Field K] {p q r : Grade 2} {U V : Window 2} {s h L : ℝ≥0}


/-- Two symmetric anchors with a later merge. -/
structure Shape where
  gap : ℝ
  nonneg : 0 ≤ gap
  birth : ℝ
  join : ℝ
  ordered : birth ≤ join

namespace Shape

def A (D : Shape) (p : Grade 2) := D.birth ≤ p 0 ∧ D.gap + D.birth ≤ p 1
def B (D : Shape) (p : Grade 2) := D.gap + D.birth ≤ p 0 ∧ D.birth ≤ p 1
def M (D : Shape) (p : Grade 2) := D.gap + D.join ≤ p 0 ∧ D.gap + D.join ≤ p 1

variable (D E : Shape)

lemma A_mono (l : p ≤ q) (h : D.A p) : D.A q := ⟨h.1.trans (l 0),h.2.trans (l 1)⟩
lemma B_mono (l : p ≤ q) (h : D.B p) : D.B q := ⟨h.1.trans (l 0),h.2.trans (l 1)⟩
lemma M_mono (l : p ≤ q) (h : D.M p) : D.M q := ⟨h.1.trans (l 0),h.2.trans (l 1)⟩

lemma merged_A (h : D.M p) : D.A p :=
  ⟨(le_add_of_nonneg_left D.nonneg).trans ((add_le_add_right D.ordered _).trans h.1),
    (add_le_add_right D.ordered _).trans h.2⟩

variable (K : Type u) [Field K]

/-- Outside the corresponding upset a generator has zero coordinate.
At a merge all mass is recorded in the first coordinate. -/
def fibre (p : Grade 2) : Submodule K (K × K) where
  carrier := {v | (¬D.A p → v.1 = 0) ∧ (¬D.B p → v.2 = 0) ∧ (D.M p → v.2 = 0)}
  zero_mem' := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun a => by change x.1+y.1=0; rw [hx.1 a,hy.1 a,add_zero],
      fun b => by change x.2+y.2=0; rw [hx.2.1 b,hy.2.1 b,add_zero],
      fun m => by change x.2+y.2=0; rw [hx.2.2 m,hy.2.2 m,add_zero]⟩
  smul_mem' := by
    intro k x hx
    exact ⟨fun a => by change k*x.1=0; rw [hx.1 a,mul_zero],
      fun b => by change k*x.2=0; rw [hx.2.1 b,mul_zero],
      fun m => by change k*x.2=0; rw [hx.2.2 m,mul_zero]⟩

def collapse : (K × K) →ₗ[K] (K × K) where
  toFun x := (x.1+x.2,0)
  map_add' x y := by ext <;> simp; ac_rfl
  map_smul' a x := by ext <;> simp [mul_add]

def maps (l : p ≤ q) : D.fibre K p →ₗ[K] D.fibre K q := by
  classical
  let f : (K × K) →ₗ[K] (K × K) := if D.M q then collapse K else LinearMap.id
  refine (f.domRestrict (D.fibre K p)).codRestrict (D.fibre K q) ?_
  intro x
  by_cases m : D.M q
  · have a := D.merged_A m
    change f x.val ∈ D.fibre K q
    simp only [f, if_pos m]
    exact ⟨fun z => (z a).elim,fun _ => rfl,fun _ => rfl⟩
  · change f x.val ∈ D.fibre K q
    simp only [f, if_neg m, LinearMap.id_apply]
    exact ⟨fun z => x.property.1 (fun a => z (D.A_mono l a)),
      fun z => x.property.2.1 (fun b => z (D.B_mono l b)),fun z => (m z).elim⟩

lemma map_merged (l : p ≤ q) (m : D.M q) (x : D.fibre K p) :
    (D.maps K l x).val = (x.val.1+x.val.2,0) := by
  classical
  change (if D.M q then collapse K else LinearMap.id) x.val = _
  rw [if_pos m]
  rfl

lemma map_open (l : p ≤ q) (m : ¬D.M q) (x : D.fibre K p) :
    (D.maps K l x).val = x.val := by
  classical
  change (if D.M q then collapse K else LinearMap.id) x.val = _
  rw [if_neg m]
  rfl

lemma map_sum (l : p ≤ q) (x : D.fibre K p) :
    (D.maps K l x).val.1 + (D.maps K l x).val.2 = x.val.1 + x.val.2 := by
  by_cases m : D.M q
  · rw [D.map_merged K l m,add_zero]
  · rw [D.map_open K l m]

abbrev plane : Diagram K 2 where
  obj p := D.fibre K p
  map h := D.maps K h
  ident p x := by
    apply Subtype.ext
    by_cases m : D.M p
    · rw [D.map_merged K _ m,x.property.2.2 m, add_zero]
      exact Prod.ext rfl (x.property.2.2 m).symm
    · exact D.map_open K _ m x
  comp := by
    intro p q r h k x
    apply Subtype.ext
    by_cases m : D.M r
    · rw [D.map_merged K _ m,D.map_merged K (h.trans k) m,D.map_sum]
    · rw [D.map_open K _ m,D.map_open K (h.trans k) m,
        D.map_open K h (fun u => m (D.M_mono k u))]

def Active (U : Window 2) := D.A U.lo ∨ D.B U.lo
def Simple (U : Window 2) := D.A U.lo → D.B U.lo → D.M U.hi

def mass (U : Window 2) : (D.plane K).image U →ₗ[K] K :=
  ((LinearMap.fst K K K + LinearMap.snd K K K).domRestrict (D.fibre K U.hi)).domRestrict
    ((D.plane K).image U)

lemma mass_natural (l : U ≤ V) (x : (D.plane K).image U) :
    D.mass K V ((D.plane K).transport l x) = D.mass K U x :=
  D.map_sum _ l.2 x.val

lemma no_rank (a : ¬D.Active U) : (D.plane K).rank U = 0 := by
  apply Module.finrank_zero_iff.mpr
  have e (x : D.fibre K U.lo) : x = 0 :=
    Subtype.ext (Prod.ext (x.property.1 (fun h => a (Or.inl h)))
      (x.property.2.1 (fun h => a (Or.inr h))))
  have f (x : (D.plane K).image U) : x = 0 := by
    obtain ⟨x,hx⟩ := x.property
    rw [e x,map_zero] at hx
    exact Subtype.ext hx.symm
  exact ⟨fun x y => (f x).trans (f y).symm⟩

lemma mass_onto (a : D.Active U) : Function.Surjective (D.mass K U) := by
  intro u
  by_cases b : D.A U.lo
  · let x : D.fibre K U.lo := ⟨(u,0),fun z => (z b).elim,fun _ => rfl,fun _ => rfl⟩
    exact ⟨⟨D.maps K U.valid x,x,rfl⟩,(D.map_sum K U.valid x).trans (add_zero u)⟩
  · have c := a.resolve_left b
    let x : D.fibre K U.lo :=
      ⟨(0,u),fun _ => rfl,fun z => (z c).elim,fun m => (b (D.merged_A m)).elim⟩
    exact ⟨⟨D.maps K U.valid x,x,rfl⟩,(D.map_sum K U.valid x).trans (zero_add u)⟩

lemma mass_inj (s : D.Simple U) : Function.Injective (D.mass K U) := by
  have axis : (∀ x : (D.plane K).image U, x.val.val.1 = 0) ∨
      (∀ x : (D.plane K).image U, x.val.val.2 = 0) := by
    by_cases m : D.M U.hi
    · exact Or.inr (fun x => x.val.property.2.2 m)
    · by_cases a : D.A U.lo
      · right
        rintro ⟨_,x,rfl⟩
        change (D.maps K U.valid x).val.2 = 0
        rw [D.map_open K U.valid m]
        exact x.property.2.1 (fun b => m (s a b))
      · left
        rintro ⟨_,x,rfl⟩
        change (D.maps K U.valid x).val.1 = 0
        rw [D.map_open K U.valid m]
        exact x.property.1 a
  intro x y h
  change x.val.val.1+x.val.val.2 = y.val.val.1+y.val.val.2 at h
  apply Subtype.ext
  apply Subtype.ext
  rcases axis with k | k
  · rw [k x,k y,zero_add,zero_add] at h
    exact Prod.ext ((k x).trans (k y).symm) h
  · rw [k x,k y,add_zero,add_zero] at h
    exact Prod.ext h ((k x).trans (k y).symm)

lemma rank_le (s : D.Simple U) (h : D.Active U → E.Active V) :
    (D.plane K).rank U ≤ (E.plane K).rank V := by
  by_cases a : D.Active U
  · exact (LinearMap.finrank_le_finrank_of_injective (D.mass_inj K s)).trans
      (LinearMap.finrank_le_finrank_of_surjective (E.mass_onto K (h a)))
  · rw [D.no_rank K a]
    exact Nat.zero_le _


lemma mass_equiv (s : D.Simple U) (he : (D.plane K).rank U = (E.plane K).rank V) :
    ∃ e : (D.plane K).image U ≃ₗ[K] (E.plane K).image V,
      ∀ x, E.mass K V (e x) = D.mass K U x := by
  by_cases hz : (D.plane K).rank U = 0
  · haveI : Subsingleton ((D.plane K).image U) := Module.finrank_zero_iff.mp hz
    refine ⟨LinearEquiv.ofFinrankEq _ _ he, ?_⟩
    intro x
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  · have a : D.Active U := Classical.byContradiction fun h => hz (D.no_rank K h)
    have b : E.Active V := Classical.byContradiction fun h => hz (he.trans (E.no_rank K h))
    let f := LinearEquiv.ofBijective (D.mass K U) ⟨D.mass_inj K s, D.mass_onto K a⟩
    have dim : (E.plane K).rank V = Module.finrank K K := he.symm.trans f.finrank_eq
    have e := E.mass_onto K b
    let g := LinearEquiv.ofBijective (E.mass K V)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr e,e⟩
    exact ⟨f.trans g.symm,fun x => g.apply_symm_apply (f x)⟩

/-- The mass functional is natural on every window. Equal finite ranks
and simplicity on the first layer make the induced identifications commute. -/
theorem windows (s : ∀ U, D.Simple U) (r : Ranks (D.plane K) (E.plane K) h) :
    W (D.plane K) (E.plane K) h := by
  have ex (P : Tight (D.plane K) (E.plane K) h) :=
    D.mass_equiv E K (s P.left) P.equal
  choose e he using ex
  refine ⟨r,⟨⟨e,?_⟩⟩⟩
  intro P Q l x
  have inj : Function.Injective (E.mass K Q.right) := by
    intro u v m
    obtain ⟨u,rfl⟩ := (e Q).surjective u
    obtain ⟨v,rfl⟩ := (e Q).surjective v
    rw [he,he] at m
    exact congrArg (e Q) (D.mass_inj K (s Q.left) m)
  apply inj
  rw [he,E.mass_natural,D.mass_natural,he]

end Shape

def base (L : ℝ≥0) : Shape := ⟨L,L.coe_nonneg,0,0,le_rfl⟩
def shifted (L h : ℝ≥0) : Shape := ⟨L,L.coe_nonneg,h,3*h,by linarith [h.coe_nonneg]⟩

abbrev left (K : Type u) [Field K] (L : ℝ≥0) := (base L).plane K
abbrev right (K : Type u) [Field K] (L h : ℝ≥0) := (shifted L h).plane K

lemma base_simple (L : ℝ≥0) (U : Window 2) : (base L).Simple U := by
  intro a b
  exact ⟨b.1.trans (U.valid 0),a.2.trans (U.valid 1)⟩

lemma shifted_simple (L h : ℝ≥0) (U : Window 2) : (shifted L h).Simple (U.grow h) := by
  intro a b
  have z := U.valid 0
  have w := U.valid 1
  simp only [Shape.A,Shape.B,Shape.M,shifted,Window.grow,down,up] at a b ⊢
  constructor <;> linarith

lemma to_shifted (L h : ℝ≥0) (U : Window 2) :
    (base L).Active (U.grow h) → (shifted L h).Active U := by
  simp only [Shape.Active,Shape.A,Shape.B,shifted,base,Window.grow,down]
  rintro (a | a)
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma to_base (L h : ℝ≥0) (U : Window 2) :
    (shifted L h).Active (U.grow h) → (base L).Active U := by
  have := h.coe_nonneg
  simp only [Shape.Active,Shape.A,Shape.B,shifted,base,Window.grow,down]
  rintro (a | a)
  · left; constructor <;> linarith
  · right; constructor <;> linarith

variable (K : Type u) [Field K]

theorem pass (L h : ℝ≥0) : W (left K L) (right K L h) h :=
  (base L).windows (shifted L h) K (base_simple L)
    ⟨fun U => (shifted L h).rank_le (base L) K (shifted_simple L h U) (to_base L h U),
     fun U => (base L).rank_le (shifted L h) K (base_simple L _) (to_shifted L h U)⟩

def first (L : ℝ≥0) : Grade 2 := fun i => if i = 0 then 0 else L
def second (L : ℝ≥0) : Grade 2 := fun i => if i = 0 then L else 0
def corner (L : ℝ≥0) : Grade 2 := fun _ => L

lemma first_A (L : ℝ≥0) : (base L).A (first L) := by simp [Shape.A,base,first]
lemma second_B (L : ℝ≥0) : (base L).B (second L) := by simp [Shape.B,base,second]

theorem rank_lower (r : Ranks (left K L) (right K L h) s) : h ≤ s := by
  by_contra! k
  let U : Window 2 := ⟨up (first L) s, up (first L) s, le_rfl⟩
  have a : (base L).Active (U.grow s) := by
    left
    change (base L).A (down (up (first L) s) s)
    rw [down_up]
    exact first_A L
  have b : ¬ (shifted L h).Active U := by
    have hh : (s:ℝ) < h := k
    have hl := L.coe_nonneg
    simp only [Shape.Active,Shape.A,Shape.B,shifted,U,up,first,ite_true]
    rintro (z | z) <;> linarith
  have e := (LinearMap.finrank_le_finrank_of_surjective ((base L).mass_onto K a)).trans (r.left U)
  have ne := (shifted L h).no_rank K b
  change Module.finrank K K ≤ (right K L h).rank U at e
  exact Nat.not_succ_le_zero 0 (by simpa [Module.finrank_self] using e.trans_eq ne)

theorem erosion_value (L h : ℝ≥0) : dR (left K L) (right K L h) = h :=
  le_antisymm (pass K L h).toRanks.bound
    (le_iInf fun _ => le_iInf fun r => ENNReal.coe_le_coe.mpr (rank_lower K r))

theorem window_value (L h : ℝ≥0) : dW (left K L) (right K L h) = h :=
  le_antisymm (pass K L h).bound
    (le_iInf fun _ => le_iInf fun w => ENNReal.coe_le_coe.mpr (rank_lower K w.toRanks))


def cuts (L : ℝ≥0) : Fin 2 → Finset ℝ := fun _ => {0,(L:ℝ)}

lemma base_grid (L : ℝ≥0) : AxisGridded (left K L) (cuts L) := by
  intro p q h cell
  have z (i : Fin 2) := cell i 0 (by simp [cuts])
  have v (i : Fin 2) := cell i L (by simp [cuts])
  have a : (base L).A p ↔ (base L).A q := by
    simp only [base,Shape.A,add_zero]
    exact and_congr (z 0) (v 1)
  have b : (base L).B p ↔ (base L).B q := by
    simp only [base,Shape.B,add_zero]
    exact and_congr (v 0) (z 1)
  have m : (base L).M p ↔ (base L).M q := by
    simp only [base,Shape.M,add_zero]
    exact and_congr (v 0) (v 1)
  have same (x : (base L).fibre K p) : ((base L).maps K h x).val = x.val := by
    by_cases k : (base L).M q
    · have e := x.property.2.2 (m.mpr k)
      rw [(base L).map_merged K h k,e,add_zero]
      exact Prod.ext rfl e.symm
    · exact (base L).map_open K h k x
  constructor
  · intro x y e
    exact Subtype.ext ((same x).symm.trans ((congrArg Subtype.val e).trans (same y)))
  · intro y
    let x : (base L).fibre K p := ⟨y.val,fun u => y.property.1 (mt a.mpr u),
      fun u => y.property.2.1 (mt b.mpr u),fun u => y.property.2.2 (m.mp u)⟩
    exact ⟨x,Subtype.ext (same x)⟩

lemma small (k : 4*h < L) (i : Fin 2) : Small (cuts L i) (2*h) := by
  have k' : 4*(h:ℝ) < L := by exact_mod_cast k
  intro x hx y hy hxy
  rw [NNReal.coe_mul, NNReal.coe_ofNat]
  simp only [cuts, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith [h.coe_nonneg]

lemma first_le (L : ℝ≥0) : first L ≤ corner L := by
  intro i
  change (if i = 0 then 0 else (L:ℝ)) ≤ L
  split <;> first | exact le_rfl | exact L.coe_nonneg

lemma second_le (L : ℝ≥0) : second L ≤ corner L := by
  intro i
  change (if i = 0 then (L:ℝ) else 0) ≤ L
  split <;> first | exact le_rfl | exact L.coe_nonneg

def firstGen (L : ℝ≥0) : (base L).fibre K (first L) :=
  ⟨(1,0),fun u => (u (first_A L)).elim,fun _ => rfl,fun _ => rfl⟩

def secondGen (l : 0 < L) : (base L).fibre K (second L) :=
  ⟨(0,1),fun _ => rfl,fun u => (u (second_B L)).elim,fun m => by
    have hy := m.2
    change (L:ℝ) + 0 ≤ 0 at hy
    exact ((show (0:ℝ) < L from l).not_ge (by simpa using hy)).elim⟩

lemma generators_equal (l : 0 < L) :
    (left K L).map (first_le L) (firstGen K L) =
      (left K L).map (second_le L) (secondGen K l) := by
  have m : (base L).M (corner L) := by simp [base,Shape.M,corner]
  apply Subtype.ext
  change ((base L).maps K (first_le L) (firstGen K L)).val =
    ((base L).maps K (second_le L) (secondGen K l)).val
  rw [(base L).map_merged K _ m,(base L).map_merged K _ m]
  simp [firstGen,secondGen]

/-- The common generator at the base join would have to map to both
independent axes. The return equation prevents the first image being zero. -/
theorem interleaving_lower (k : 4*h < L) (iw : Interleaved (left K L) (right K L h) s) :
    3*h ≤ s := by
  by_contra! lt
  have hl : 0 < L := lt_of_le_of_lt zero_le k
  have kl : 4*(h:ℝ) < L := by exact_mod_cast k
  have sl : (s:ℝ) < 3*(h:ℝ) := by exact_mod_cast lt
  obtain ⟨f,g,fg,_⟩ := iw
  let u := f.app (first L) (firstGen K L)
  let v := f.app (second L) (secondGen K hl)
  have unmerged : ¬ (shifted L h).M (up (corner L) s) := by
    intro m
    have hm := m.1
    change (L:ℝ) + 3*h ≤ (L:ℝ) + s at hm
    linarith
  have first_only : ¬ (shifted L h).B (up (first L) s) := by
    intro b
    have w := b.1
    change (L:ℝ) + h ≤ 0 + (s:ℝ) at w
    linarith [h.coe_nonneg]
  have second_only : ¬ (shifted L h).A (up (second L) s) := by
    intro a
    have w := a.2
    change (L:ℝ) + h ≤ 0 + (s:ℝ) at w
    linarith [h.coe_nonneg]
  have e := congrArg (f.app (corner L)) (generators_equal K hl)
  rw [f.natural, f.natural] at e
  have ev : u.val = v.val := by
    have ee := congrArg Subtype.val e
    change ((shifted L h).maps K (up_mono s (first_le L)) u).val =
      ((shifted L h).maps K (up_mono s (second_le L)) v).val at ee
    rwa [(shifted L h).map_open K _ unmerged, (shifted L h).map_open K _ unmerged] at ee
  have zero : u = 0 := by
    apply Subtype.ext
    exact Prod.ext ((congrArg Prod.fst ev).trans (v.property.1 second_only))
      (u.property.2.1 first_only)
  have ret := fg (first L) (firstGen K L)
  change g.app _ u = _ at ret
  rw [zero,map_zero] at ret
  let l := (le_up (first L) s).trans (le_up _ s)
  have sum := (base L).map_sum K l (firstGen K L)
  change (0 : (base L).fibre K _) = (base L).maps K l (firstGen K L) at ret
  rw [← ret] at sum
  exact zero_ne_one ((zero_add (0 : K)).symm.trans (sum.trans (add_zero 1)))

theorem interleaving_value (k : 4*h < L) : dI (left K L) (right K L h) = 3*(h:ℝ≥0∞) := by
  apply le_antisymm
  · simpa using ((pass K L h).local_three (base_grid K L) (small k)).bound
  · refine le_iInf fun _ => le_iInf fun iw => ?_
    exact_mod_cast (interleaving_lower K k iw)

/-- This is a sharp local factor throughout the strict neighbourhood
and over any field. -/
theorem sharp (k : 4*h < L) :
    dW (left K L) (right K L h) = h ∧ dI (left K L) (right K L h) = 3*(h:ℝ≥0∞) :=
  ⟨window_value K L h,interleaving_value K k⟩

#print axioms base_grid
#print axioms pass
#print axioms rank_lower
#print axioms erosion_value
#print axioms interleaving_lower
#print axioms sharp

end PTG.TightWindows.LocalExample

