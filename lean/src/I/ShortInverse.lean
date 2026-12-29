import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-!
# Short inverses and actual interleavings of six real bifiltration arms

Mathematical part of the colouring reduction in Hardness.tex.
The reduction map on exponents is only required to be injective on the
product window. There is no semisimplicity assumption or restriction on
the coefficient characteristic.

* 'graph_short_inverse' decodes a single consistent vertex labelling.
* 'classification' gives an equivalence of types for every short real shift.
* 'least_shift', 'distance_formula' and 'real_gap' concern actual interleavings.
* 'scalar_endomorphism', 'chain_identification', 'equal_generalized_ranks'
  and 'equal_betti' concern the same pair of diagrams.
* 'Boundary.four_radius_is_strict' shows the one-layer bound is sharp.
* 'threshold_decodes' transfers a multiplicative estimate to the promise.
* 'Four.unbounded' is an unconditional family with equal generalized ranks.

The NP-hardness theorem for promise colouring and the polynomial-time
implementation of the finite matrices are external to this file.
-/

noncomputable section

namespace TensorTDA.ShortInverse
open AddMonoidAlgebra
open scoped Pointwise

universe u v w z

section Laurent

variable {K : Type u} [Semiring K] [Nontrivial K] [NoZeroDivisors K]
    {A : Type v} [AddMonoid A]

/-- Two unique sums would give two different nonzero coefficients of the product. -/
theorem support_card_one [TwoUniqueSums A] {f g : AddMonoidAlgebra K A}
    (h : f * g = 1) : f.coeff.support.card = 1 := by
  have hf : f ≠ 0 := by intro he; simp [he] at h
  have hg : g ≠ 0 := by intro he; simp [he] at h
  have hf' : 0 < f.coeff.support.card :=
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hf))
  have hg' : 0 < g.coeff.support.card :=
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hg))
  by_contra hne
  have hcard : 1 < f.coeff.support.card * g.coeff.support.card :=
    lt_of_lt_of_le (show 1 < f.coeff.support.card * 1 by omega)
      (Nat.mul_le_mul_left _ hg')
  have hz : ∀ p ∈ f.coeff.support ×ˢ g.coeff.support,
      UniqueAdd f.coeff.support g.coeff.support p.1 p.2 → p.1 + p.2 = 0 := by
    intro p hp hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have hs : p.1 + p.2 ∈ (f * g).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd hu]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    rwa [h, support_coeff_one, Finset.mem_zero] at hs
  obtain ⟨p,hp,q,hq,hne',hu,hv⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hcard
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  exact hne' (Prod.ext_iff.mpr (hv ha hb ((hz p hp hu).trans (hz q hq hv).symm)))

/-- Applies to Laurent exponents in ℤ and ℤ × ℤ, or any two-unique-sums monoid. -/
theorem laurent_monomial [TwoUniqueSums A] {f g : AddMonoidAlgebra K A}
    (h : f * g = 1) :
    ∃ a ∈ f.coeff.support, ∃ b : K, b ≠ 0 ∧ f = single a b := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (support_card_one h)
  have hs : a ∈ f.coeff.support := by simp [ha]
  refine ⟨a,hs,_,Finsupp.mem_support_iff.mp hs,coeff_injective ?_⟩
  rw [coeff_single]
  exact Finsupp.eq_single_iff.mpr ⟨ha.le, rfl⟩

end Laurent

section Lifting

variable {K : Type u} [Semiring K] {A : Type v} [AddMonoid A]
    {T : Type w} [AddMonoid T]

/-- Each exponent with nonzero coefficient lifts into a prescribed set.
This is the support condition in the finite algebra itself. -/
def Supported (q : A →+ T) (W : Set A) (f : AddMonoidAlgebra K T) : Prop :=
  ∀ t ∈ f.coeff.support, ∃ a ∈ W, q a = t

theorem lift_supported {q : A →+ T} {W : Set A} {f : AddMonoidAlgebra K T}
    (h : Supported q W f) :
    ∃ F : AddMonoidAlgebra K A, (↑F.coeff.support : Set A) ⊆ W ∧ mapDomain q F = f := by
  classical
  have hh : ∀ t, ∃ a, t ∈ f.coeff.support → a ∈ W ∧ q a = t := by
    intro t
    by_cases ht : t ∈ f.coeff.support
    · obtain ⟨a,ha,he⟩ := h t ht
      exact ⟨a,fun _ => ⟨ha,he⟩⟩
    · exact ⟨0,fun h' => False.elim (ht h')⟩
  choose l hl using hh
  refine ⟨mapDomain l f,?_,coeff_injective ?_⟩
  · intro a ha
    have hx : a ∈ (Finsupp.mapDomain l f.coeff).support := ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
    exact (hl t ht).1
  · change Finsupp.mapDomain q (Finsupp.mapDomain l f.coeff) = f.coeff
    rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr
      (f := q ∘ l) (g := id) (fun t ht => (hl t ht).2), Finsupp.mapDomain_id]

/-- No wrap-around on the product window suffices to reflect an inverse equation. -/
theorem reflect_product_one [Nontrivial K] {q : A →+ T} {W S : Set A}
    {F G : AddMonoidAlgebra K A}
    (hF : (↑F.coeff.support : Set A) ⊆ W) (hG : (↑G.coeff.support : Set A) ⊆ W)
    (h0 : 0 ∈ S) (hplus : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ S) (hi : Set.InjOn q S)
    (h : mapDomain q F * mapDomain q G = 1) : F * G = 1 := by
  classical
  have hFG : (↑(F * G).coeff.support : Set A) ⊆ S := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset F G hx)
    exact hplus a (hF ha) b (hG hb)
  have h1 : (↑(1 : AddMonoidAlgebra K A).coeff.support : Set A) ⊆ S := by
    intro a ha
    change a ∈ (1 : AddMonoidAlgebra K A).coeff.support at ha
    rw [support_coeff_one, Finset.mem_zero] at ha
    rwa [ha]
  have hmap : mapDomain q (F * G) = mapDomain q (1 : AddMonoidAlgebra K A) := by
    rw [mapDomain_mul, mapDomain_one, h]
  exact coeff_injective (Finsupp.mapDomain_injOn S hi hFG h1 (congrArg coeff hmap))

/-- Rigidity in the finite algebra. The result includes an actual lift of the
surviving exponent into the original (possibly nonconvex) support mask. -/
theorem short_monomial [Nontrivial K] [NoZeroDivisors K] [TwoUniqueSums A]
    {q : A →+ T} {W S : Set A} {f g : AddMonoidAlgebra K T}
    (hf : Supported q W f) (hg : Supported q W g) (h0 : 0 ∈ S)
    (hplus : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ S) (hi : Set.InjOn q S) (h : f * g = 1) :
    ∃ a ∈ W, ∃ b : K, b ≠ 0 ∧ f = single (q a) b := by
  obtain ⟨F,hF,rfl⟩ := lift_supported hf
  obtain ⟨G,hG,rfl⟩ := lift_supported hg
  obtain ⟨a,ha,b,hb,hf'⟩ :=
    laurent_monomial (reflect_product_one hF hG h0 hplus hi h)
  refine ⟨a,hF ha,b,hb,?_⟩
  rw [hf', mapDomain_single]

end Lifting
/-! ## One and two cyclic coordinates -/

abbrev window (B : ℕ) : Set ℤ := Set.Icc (-(B : ℤ)) B
abbrev reduce (P : ℕ) := Int.castAddHom (ZMod P)
abbrev reduce₂ (P : ℕ) := (reduce P).prodMap (reduce P)
def box (B : ℕ) : Set (ℤ × ℤ) := {x | x.1 ∈ window B ∧ x.2 ∈ window B}
def edgeMask (B : ℕ) (D : ℤ → Prop) : Set (ℤ × ℤ) :=
  {x | x ∈ box B ∧ D (x.2 - x.1)}

theorem no_wrap {B P : ℕ} (hP : 2*B < P) : Set.InjOn (reduce P) (window B) := by
  intro a ha b hb he
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).mp he
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem no_wrap₂ {B P : ℕ} (hP : 2*B < P) : Set.InjOn (reduce₂ P) (box B) := by
  intro x hx y hy he
  exact Prod.ext (no_wrap hP hx.1 hy.1 (congrArg Prod.fst he))
    (no_wrap hP hx.2 hy.2 (congrArg Prod.snd he))

theorem window_add {B C : ℕ} {a b : ℤ} (ha : a ∈ window B) (hb : b ∈ window C) :
    a + b ∈ window (B+C) := by
  simp only [window, Set.mem_Icc] at *
  omega

theorem window_neg {B : ℕ} {a : ℤ} (ha : a ∈ window B) : -a ∈ window B := by
  simp only [window, Set.mem_Icc] at *
  omega

theorem window_zero (B : ℕ) : (0 : ℤ) ∈ window B := by
  simp [window]

section Cyclic

variable {K : Type u} [Semiring K] [Nontrivial K] [NoZeroDivisors K]
    {B P : ℕ}

/-- Short inverses on a vertex block. -/
theorem vertex_short_inverse {f g : AddMonoidAlgebra K (ZMod P)}
    (hP : 4*B < P)
    (hf : Supported (reduce P) (window B) f)
    (hg : Supported (reduce P) (window B) g) (h : f * g = 1) :
    ∃ a ∈ window B, ∃ k : K, k ≠ 0 ∧ f = single (reduce P a) k :=
  short_monomial hf hg (window_zero (B+B)) (fun _ ha _ hb => window_add ha hb)
    (no_wrap (by omega)) h

/-- Short inverses on an edge block, retaining an arbitrary mask on differences. -/
theorem edge_short_inverse {f g : AddMonoidAlgebra K (ZMod P × ZMod P)}
    {D : ℤ → Prop} (hP : 4*B < P)
    (hf : Supported (reduce₂ P) (edgeMask B D) f)
    (hg : Supported (reduce₂ P) (edgeMask B D) g) (h : f * g = 1) :
    ∃ x ∈ edgeMask B D, ∃ k : K, k ≠ 0 ∧ f = single (reduce₂ P x) k := by
  apply short_monomial hf hg (S := box (B+B)) _ _ (no_wrap₂ (by omega)) h
  · exact ⟨window_zero _,window_zero _⟩
  · intro x hx y hy
    exact ⟨window_add hx.1.1 hy.1.1, window_add hx.1.2 hy.1.2⟩

end Cyclic

/-! ## Multiplication of coefficient constraints -/

section Algebra

variable {K : Type u} [Semiring K] {A : Type v} [AddMonoid A]
    {T : Type w} [AddMonoid T]

theorem Supported.mul {q : A →+ T} {X Y Z : Set A} {f g : AddMonoidAlgebra K T}
    (hf : Supported q X f) (hg : Supported q Y g)
    (h : ∀ a ∈ X, ∀ b ∈ Y, a + b ∈ Z) : Supported q Z (f*g) := by
  classical
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g ht)
  obtain ⟨a,ha,rfl⟩ := hf x hx
  obtain ⟨b,hb,rfl⟩ := hg y hy
  exact ⟨a+b,h a ha b hb,map_add q a b⟩

theorem supported_single {q : A →+ T} {X : Set A} {a : A} (k : K) (ha : a ∈ X) :
    Supported q X (single (q a) k) := by
  intro t ht
  rw [coeff_single] at ht
  exact ⟨a,ha,(Finset.mem_singleton.mp (Finsupp.support_single_subset ht)).symm⟩

/-- Evaluation at one, recorded as a constant polynomial. -/
def aug (f : AddMonoidAlgebra K T) : AddMonoidAlgebra K ℤ :=
  mapDomain (0 : T →+ ℤ) f

theorem aug_single (a : T) (k : K) : aug (single a k) = single 0 k := by
  rw [aug,mapDomain_single]
  rfl

theorem aug_mul (f g : AddMonoidAlgebra K T) : aug (f*g) = aug f * aug g :=
  mapDomain_mul (0 : T →+ ℤ) f g

theorem aug_sum (f : AddMonoidAlgebra K T) :
    aug f = single 0 (∑ x ∈ f.coeff.support, f.coeff x) := by
  classical
  apply coeff_injective
  rw [coeff_single, Finsupp.eq_single_iff]
  change (Finsupp.mapDomain (fun _ : T => (0:ℤ)) f.coeff).support ⊆ {0} ∧
    (Finsupp.mapDomain (fun _ : T => (0:ℤ)) f.coeff) 0 = _
  constructor
  · intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    exact Finset.mem_singleton_self _
  · simpa using Finsupp.mapDomain_apply_eq_sum (fun _ : T => (0:ℤ)) f.coeff (a := 0)

end Algebra
/-! ## A graph, its block algebra and joint consistency -/

/-- The maps out of E give source and target. No finiteness, connectivity,
or degree bound on the graph is required for the algebraic statements. -/
abbrev Blocks (K : Type u) [Semiring K] (V : Type v) (E : Type w) (P : ℕ) :=
  (V → AddMonoidAlgebra K (ZMod P)) × (E → AddMonoidAlgebra K (ZMod P × ZMod P))

section Graph

variable {K : Type u} [Semiring K] {V : Type v} {E : Type w} {P B : ℕ}
    {src dst : E → V} {D : ℤ → Prop}

def left (P : ℕ) := AddMonoidHom.fst (ZMod P) (ZMod P)
def right (P : ℕ) := AddMonoidHom.snd (ZMod P) (ZMod P)

/-- A coefficient-space membership predicate with arbitrary allowed differences. -/
structure Admissible (src dst : E → V) (B : ℕ) (D : ℤ → Prop)
    (F : Blocks K V E P) : Prop where
  vertex : ∀ v, Supported (reduce P) (window B) (F.1 v)
  edge : ∀ e, Supported (reduce₂ P) (edgeMask B D) (F.2 e)
  fst : ∀ e, mapDomain (left P) (F.2 e) = F.1 (src e)
  snd : ∀ e, mapDomain (right P) (F.2 e) = F.1 (dst e)
  common : ∃ k : K, (∀ v, aug (F.1 v) = single 0 k) ∧ (∀ e, aug (F.2 e) = single 0 k)

theorem Admissible.mul {B' : ℕ} {D' D'' : ℤ → Prop} {F G : Blocks K V E P}
    (hf : Admissible src dst B D F) (hg : Admissible src dst B' D' G)
    (hD : ∀ a b, D a → D' b → D'' (a+b)) :
    Admissible src dst (B+B') D'' (F*G) where
  vertex v := (hf.vertex v).mul (hg.vertex v) (fun _ ha _ hb => window_add ha hb)
  edge e := by
    refine (hf.edge e).mul (hg.edge e) ?_
    intro x hx y hy
    refine ⟨⟨window_add hx.1.1 hy.1.1,window_add hx.1.2 hy.1.2⟩,?_⟩
    change D'' (x.2 + y.2 - (x.1 + y.1))
    rw [show x.2 + y.2 - (x.1 + y.1) = x.2 - x.1 + (y.2 - y.1) by omega]
    exact hD _ _ hx.2 hy.2
  fst e := by
    change mapDomain (left P) (F.2 e * G.2 e) = F.1 (src e) * G.1 (src e)
    rw [mapDomain_mul, hf.fst, hg.fst]
  snd e := by
    change mapDomain (right P) (F.2 e * G.2 e) = F.1 (dst e) * G.1 (dst e)
    rw [mapDomain_mul, hf.snd, hg.snd]
  common := by
    obtain ⟨a,ha,ha'⟩ := hf.common
    obtain ⟨b,hb,hb'⟩ := hg.common
    refine ⟨a*b,?_,?_⟩
    · intro v
      change aug (F.1 v * G.1 v) = _
      rw [aug_mul, ha, hb, single_mul_single, zero_add]
    · intro e
      change aug (F.2 e * G.2 e) = _
      rw [aug_mul, ha', hb', single_mul_single, zero_add]

structure Valid (src dst : E → V) (B : ℕ) (D : ℤ → Prop) (a : V → ℤ) : Prop where
  bounds : ∀ v, a v ∈ window B
  steps : ∀ e, D (a (dst e) - a (src e))

theorem Valid.neg {a : V → ℤ} (h : Valid src dst B D a)
    (hn : ∀ d, D d → D (-d)) : Valid src dst B D (-a) where
  bounds v := window_neg (h.bounds v)
  steps e := by
    change D (-(a (dst e)) - -(a (src e)))
    rw [show -(a (dst e)) - -(a (src e)) = -(a (dst e) - a (src e)) by omega]
    exact hn _ (h.steps e)

/-- One coefficient and one label per vertex, with the two edge projections tied. -/
def packet (P : ℕ) (src dst : E → V) (k : K) (a : V → ℤ) : Blocks K V E P :=
  (fun v => single (reduce P (a v)) k,
   fun e => single (reduce₂ P (a (src e), a (dst e))) k)

theorem packet_admissible (P : ℕ) (k : K) {a : V → ℤ} (h : Valid src dst B D a) :
    Admissible src dst B D (packet P src dst k a) where
  vertex v := supported_single k (h.bounds v)
  edge e := supported_single (a := (a (src e),a (dst e))) k
    ⟨⟨h.bounds (src e),h.bounds (dst e)⟩,h.steps e⟩
  fst _ := mapDomain_single
  snd _ := mapDomain_single
  common := ⟨k,fun _ => aug_single _ _,fun _ => aug_single _ _⟩

theorem packet_mul_inverse (P : ℕ) (src dst : E → V) {k l : K} (hk : k*l = 1)
    (a : V → ℤ) : packet P src dst k a * packet P src dst l (-a) = 1 := by
  apply Prod.ext
  · funext v
    change single (reduce P (a v)) k * single (reduce P (-(a v))) l = 1
    rw [single_mul_single, map_neg, add_neg_cancel, hk]
    rfl
  · funext e
    let x := (a (src e), a (dst e))
    change single (reduce₂ P x) k * single (reduce₂ P (-x)) l = 1
    rw [single_mul_single, map_neg, add_neg_cancel, hk]
    rfl

theorem single_rigid {T : Type*} {x y : T} {k l : K} (hk : k ≠ 0)
    (h : single x k = single y l) : x = y ∧ k = l :=
  (single_inj.mp h).resolve_right (fun hz => hk hz.1)

theorem packet_injective [Nonempty V] (hP : 2*B < P)
    {a b : V → ℤ} (ha : ∀ v, a v ∈ window B) (hb : ∀ v, b v ∈ window B)
    {k l : K} (hk : k ≠ 0) (h : packet P src dst k a = packet P src dst l b) :
    k = l ∧ a = b := by
  have he (v : V) : reduce P (a v) = reduce P (b v) ∧ k = l :=
    single_rigid hk (congrFun (congrArg Prod.fst h) v)
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨(he v).2, funext (fun w => no_wrap hP (ha w) (hb w) (he w).1)⟩

/-- The forward implication of the short inverse lemma including both projections and
the common scalar. A right inverse alone suffices. -/
theorem graph_short_inverse [Nonempty V] [Nontrivial K] [NoZeroDivisors K]
    {F G : Blocks K V E P} (hP : 4*B < P)
    (hf : Admissible src dst B D F) (hg : Admissible src dst B D G) (h : F * G = 1) :
    ∃ k : K, k ≠ 0 ∧ ∃ a : V → ℤ, Valid src dst B D a ∧ F = packet P src dst k a := by
  obtain ⟨k,hkv,hke⟩ := hf.common
  have hv (v : V) : ∃ a ∈ window B, k ≠ 0 ∧ F.1 v = single (reduce P a) k := by
    obtain ⟨a,ha,l,hl,he⟩ := vertex_short_inverse hP (hf.vertex v) (hg.vertex v)
      (congrFun (congrArg Prod.fst h) v)
    have hc := hkv v
    rw [he,aug_single] at hc
    obtain rfl := (single_rigid hl hc).2
    exact ⟨a,ha,hl,he⟩
  choose a ha hk hv' using hv
  obtain ⟨v⟩ := ‹Nonempty V›
  have he (e : E) : D (a (dst e) - a (src e)) ∧
      F.2 e = single (reduce₂ P (a (src e), a (dst e))) k := by
    obtain ⟨x,hx,l,hl,hx'⟩ := edge_short_inverse hP (hf.edge e) (hg.edge e)
      (congrFun (congrArg Prod.snd h) e)
    have hc := hke e
    rw [hx',aug_single] at hc
    obtain rfl := (single_rigid hl hc).2
    have h1 := hf.fst e
    have h2 := hf.snd e
    rw [hx',mapDomain_single,hv'] at h1 h2
    have h3 : x = (a (src e), a (dst e)) :=
      Prod.ext (no_wrap (by omega : 2*B < P) hx.1.1 (ha _) (single_rigid hl h1).1)
        (no_wrap (by omega : 2*B < P) hx.1.2 (ha _) (single_rigid hl h2).1)
    subst x
    exact ⟨hx.2,hx'⟩
  exact ⟨k,hk v,a,⟨ha,fun e => (he e).1⟩,Prod.ext (funext hv') (funext fun e => (he e).2)⟩

end Graph
/-! ## Exact classification, with arbitrary symmetric difference masks -/

section Bijection

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P B : ℕ} {src dst : E → V} {D : ℤ → Prop}

/-- The pair-level test keeps both multipliers, rather than existentially
forgetting the inverse. Over a field the inverse has no additional choices. -/
def Solution (src dst : E → V) (B : ℕ) (D : ℤ → Prop)
    (FG : Blocks K V E P × Blocks K V E P) : Prop :=
  Admissible src dst B D FG.1 ∧ Admissible src dst B D FG.2 ∧ FG.1 * FG.2 = 1

theorem solution_iff [Nonempty V] (hP : 4*B < P) (hn : ∀ d, D d → D (-d))
    {F G : Blocks K V E P} :
    Solution src dst B D (F,G) ↔
      ∃ k : K, k ≠ 0 ∧ ∃ a : V → ℤ, Valid src dst B D a ∧
        F = packet P src dst k a ∧ G = packet P src dst k⁻¹ (-a) := by
  constructor
  · rintro ⟨hf,hg,h⟩
    obtain ⟨k,hk,a,ha,rfl⟩ := graph_short_inverse hP hf hg h
    refine ⟨k,hk,a,ha,rfl,?_⟩
    have hi := packet_mul_inverse P src dst (mul_inv_cancel₀ hk) a
    exact left_inv_eq_right_inv ((mul_comm _ _).trans h) hi
  · rintro ⟨k,hk,a,ha,rfl,rfl⟩
    exact ⟨packet_admissible P k ha,packet_admissible P k⁻¹ (ha.neg hn),
      packet_mul_inverse P src dst (mul_inv_cancel₀ hk) a⟩

/-- Actual equivalence of types, so counting is allowed whenever the right side is finite. -/
def shortEquiv [Nonempty V] (hP : 4*B < P) (hn : ∀ d, D d → D (-d)) :
    (Kˣ × {a : V → ℤ // Valid src dst B D a}) ≃
      {fg : Blocks K V E P × Blocks K V E P // Solution src dst B D fg} := by
  let f : Kˣ × {a : V → ℤ // Valid src dst B D a} →
      {fg : Blocks K V E P × Blocks K V E P // Solution src dst B D fg} :=
    fun X => ⟨(packet P src dst (X.1 : K) X.2.val,
               packet P src dst (X.1 : K)⁻¹ (-X.2.val)),
      (solution_iff hP hn).mpr ⟨_,X.1.ne_zero,_,X.2.property,rfl,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    obtain ⟨hk,ha⟩ := packet_injective (by omega : 2*B < P) (src := src) (dst := dst)
      x.2.property.bounds y.2.property.bounds x.1.ne_zero
      (l := (y.1 : K)) (congrArg Prod.fst (congrArg Subtype.val h))
    exact Prod.ext (Units.ext hk) (Subtype.ext ha)
  · rintro ⟨⟨F,G⟩,h⟩
    obtain ⟨k,hk,a,ha,rfl,rfl⟩ := (solution_iff hP hn).mp h
    exact ⟨(Units.mk0 k hk,⟨a,ha⟩),Subtype.ext rfl⟩

end Bijection

/-! ## The parity filtration used in the paper -/

/-- An allowed difference modulo m with step budget i and parity p.
The parity is imposed on a witness in ℤ before reduction. -/
def Allowed (m i p : ℕ) (d : ℤ) : Prop :=
  ∃ z ∈ window i, z % 2 = (p : ℤ) % 2 ∧ (z : ZMod m) = (d : ZMod m)

theorem Allowed.neg {m i p : ℕ} {d : ℤ} (h : Allowed m i p d) :
    Allowed m i p (-d) := by
  obtain ⟨z,hz,hp,he⟩ := h
  exact ⟨-z,window_neg hz,by omega,by rw [Int.cast_neg,Int.cast_neg,he]⟩

theorem Allowed.add {m i j p q : ℕ} {d e : ℤ} (hd : Allowed m i p d)
    (he : Allowed m j q e) : Allowed m (i+j) ((p+q)%2) (d+e) := by
  obtain ⟨x,hx,hp,hx'⟩ := hd
  obtain ⟨y,hy,hq,hy'⟩ := he
  exact ⟨x+y,window_add hx hy,by omega,by rw [Int.cast_add,Int.cast_add,hx',hy']⟩

def radius (m i : ℕ) := i * ((m-1)/2)

theorem radius_bound {m i c P : ℕ} (hi : i ≤ c) (hP : 4*c*m < P) :
    4 * radius m i < P := by
  have h := Nat.mul_le_mul hi (show (m-1)/2 ≤ m by omega)
  rw [Nat.mul_assoc] at hP
  unfold radius
  omega

section Flags

variable {K : Type u} [Semiring K] {V : Type v} {E : Type w}
    {P m i j p q : ℕ} {src dst : E → V}

def W (src dst : E → V) (m i p : ℕ) (F : Blocks K V E P) : Prop :=
  Admissible src dst (radius m i) (Allowed m i p) F

/-- The flag product rule applies without any wrap-around hypothesis. Each term
admits a lift given by the sum of its two original lifts. -/
theorem W.mul {F G : Blocks K V E P} (hf : W src dst m i p F) (hg : W src dst m j q G) :
    W src dst m (i+j) ((p+q)%2) (F*G) := by
  unfold W radius at *
  rw [Nat.add_mul]
  exact hf.mul hg (fun _ _ => Allowed.add)

theorem W.mono {F : Blocks K V E P} (hf : W src dst m i p F) (hij : i ≤ j) :
    W src dst m j p F := by
  have hm : radius m i ≤ radius m j := Nat.mul_le_mul_right _ hij
  have hl (a : ℤ) (ha : a ∈ window (radius m i)) : a ∈ window (radius m j) := by
    simp only [window,Set.mem_Icc] at ha ⊢
    omega
  unfold W at *
  refine ⟨?_,?_,hf.fst,hf.snd,hf.common⟩
  · intro v t ht
    obtain ⟨a,ha,he⟩ := hf.vertex v t ht
    exact ⟨a,hl _ ha,he⟩
  · intro e t ht
    obtain ⟨a,⟨⟨hx,hy⟩,d,hd,hdp,hde⟩,he⟩ := hf.edge e t ht
    refine ⟨a,⟨⟨hl _ hx,hl _ hy⟩,d,?_,hdp,hde⟩,he⟩
    simp only [window,Set.mem_Icc] at hd ⊢
    omega

end Flags

section FlagEquiv

variable {K : Type u} [Field K] {V : Type v} [Nonempty V] {E : Type w}
    {P m s c : ℕ} (src dst : E → V)

/-- The paper's short inverse lemma, including uniqueness, at all allowed indices. -/
def oddEquiv (hs : s ≤ c) (hP : 4*c*m < P) :
    (Kˣ × {a : V → ℤ // Valid src dst (radius m s) (Allowed m s 1) a}) ≃
      {fg : Blocks K V E P × Blocks K V E P //
        W src dst m s 1 fg.1 ∧ W src dst m s 1 fg.2 ∧ fg.1 * fg.2 = 1} :=
  shortEquiv (radius_bound hs hP) (fun _ => Allowed.neg)

end FlagEquiv
/-! ## The initial flag values -/

section Zero

variable {K : Type u} [Semiring K] {A : Type v} [AddMonoid A]
    {T : Type w} [AddMonoid T] {V : Type v} {E : Type w}
    {P m p : ℕ} {src dst : E → V}

theorem scalar_of_support_zero {q : A →+ T} {X : Set A} {k : K}
    {f : AddMonoidAlgebra K T} (hf : Supported q X f)
    (hX : ∀ x ∈ X, x = 0) (h : aug f = single 0 k) : f = single 0 k := by
  have hc : f = single 0 (f.coeff 0) := by
    apply coeff_injective
    rw [coeff_single,Finsupp.eq_single_iff]
    refine ⟨?_,rfl⟩
    intro t ht
    obtain ⟨a,ha,rfl⟩ := hf t ht
    rw [hX a ha,map_zero]
    exact Finset.mem_singleton_self _
  rw [hc,aug_single] at h
  rw [hc]
  have he := congrArg (fun g : AddMonoidAlgebra K ℤ => g.coeff 0) h
  simpa only [coeff_single,Finsupp.single_eq_same] using
    congrArg (fun r => single (0 : T) r) he

theorem window_zero_only (x : ℤ) (hx : x ∈ window 0) : x = 0 := by
  simp only [window,Set.mem_Icc] at hx
  omega

theorem initial_scalar {F : Blocks K V E P} (h : W src dst m 0 p F) :
    ∃ k : K, F = packet P src dst k 0 := by
  unfold W radius at h
  rw [Nat.zero_mul] at h
  obtain ⟨k,hv,he⟩ := h.common
  refine ⟨k,Prod.ext ?_ ?_⟩
  · funext v
    change F.1 v = single (reduce P 0) k
    rw [map_zero]
    exact scalar_of_support_zero (h.vertex v) window_zero_only (hv v)
  · funext e
    change F.2 e = single (reduce₂ P 0) k
    rw [map_zero]
    exact scalar_of_support_zero (h.edge e)
      (fun _ hx => Prod.ext (window_zero_only _ hx.1.1) (window_zero_only _ hx.1.2)) (he e)

theorem even_zero_iff {F : Blocks K V E P} :
    W src dst m 0 0 F ↔ ∃ k : K, F = packet P src dst k 0 := by
  refine ⟨initial_scalar,?_⟩
  rintro ⟨k,rfl⟩
  apply packet_admissible
  refine ⟨fun _ => window_zero _,fun _ => ?_⟩
  exact ⟨0,window_zero _,rfl,by simp⟩

theorem odd_zero_iff [Nonempty E] {F : Blocks K V E P} :
    W src dst m 0 1 F ↔ F = 0 := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := initial_scalar h
    obtain ⟨e⟩ := ‹Nonempty E›
    have hk : k = 0 := by
      by_contra hn
      unfold W at h
      obtain ⟨x,hx,_⟩ := h.edge e (reduce₂ P 0)
        (show reduce₂ P 0 ∈ (single (reduce₂ P 0) k).coeff.support from
          by rw [coeff_single,Finsupp.support_single _ hn]; simp)
      obtain ⟨z,hz,hp,_⟩ := hx.2
      have hzero := window_zero_only z hz
      omega
    subst k
    simp [packet]
    exact ⟨rfl,rfl⟩
  · rintro rfl
    unfold W
    constructor
    · intro v t ht
      simp at ht
    · intro e t ht
      simp at ht
    · intro e
      simp
    · intro e
      simp
    · exact ⟨0,by simp [aug],by simp [aug]⟩

end Zero

/-! ## The colouring argument -/

/-- Homomorphism to the residue graph H_s on ℤ/m. -/
def HomTo (src dst : E → V) (m s : ℕ) : Prop :=
  ∃ f : V → ZMod m, ∀ e, ∃ d ∈ window s, d % 2 = 1 ∧
    (d : ZMod m) = f (dst e) - f (src e)

def CycleColouring (src dst : E → V) (m : ℕ) : Prop :=
  ∃ f : V → ZMod m, ∀ e,
    f (dst e) - f (src e) = 1 ∨ f (dst e) - f (src e) = -1

def ThreeColouring (src dst : E → V) : Prop :=
  ∃ f : V → Fin 3, ∀ e, f (src e) ≠ f (dst e)

section Colouring

variable {V : Type v} {E : Type w} {m s c : ℕ} {src dst : E → V}

theorem valid_to_hom {a : V → ℤ} (h : Valid src dst (radius m s) (Allowed m s 1) a) :
    HomTo src dst m s := by
  refine ⟨fun v => (a v : ZMod m),?_⟩
  intro e
  obtain ⟨z,hz,hz',he⟩ := h.steps e
  exact ⟨z,hz,hz',by rw [he,Int.cast_sub]⟩

theorem hom_to_valid (hm : Odd m) (hs : 1 ≤ s) (h : HomTo src dst m s) :
    ∃ a : V → ℤ, Valid src dst (radius m s) (Allowed m s 1) a := by
  obtain ⟨f,hf⟩ := h
  have hm' := Nat.odd_iff.mp hm
  haveI : NeZero m := ⟨by omega⟩
  refine ⟨fun v => (f v).valMinAbs,?_,?_⟩
  · intro v
    have h1 := (f v).natAbs_valMinAbs_le
    have h2 := Nat.mul_le_mul_right ((m-1)/2) hs
    simp only [window, Set.mem_Icc, radius]
    omega
  · intro e
    obtain ⟨d,hd,hp,he⟩ := hf e
    refine ⟨d,hd,hp,?_⟩
    rw [Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,he]

theorem hom_one_iff :
    HomTo src dst m 1 ↔ CycleColouring src dst m := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,fun e => ?_⟩
    obtain ⟨d,hd,hp,he⟩ := hf e
    simp only [window,Set.mem_Icc] at hd
    rcases (by omega : d = 1 ∨ d = -1) with h|h
    · left
      simpa [h] using he.symm
    · right
      simpa [h] using he.symm
  · rintro ⟨f,hf⟩
    refine ⟨f,fun e => ?_⟩
    rcases hf e with h|h
    · exact ⟨1,by simp [window],by decide,by simp [h]⟩
    · exact ⟨-1,by simp [window],by decide,by simp [h]⟩

/-- Even representatives in the doubled residue interval avoid modular division. -/
theorem even_representative (hm : Odd m) (x : ZMod m) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 2*m ∧ r % 2 = 0 ∧ (r : ZMod m) = x := by
  have hm' := Nat.odd_iff.mp hm
  haveI : NeZero m := ⟨by omega⟩
  have hl := x.val_lt
  by_cases h : x.val % 2 = 0
  · exact ⟨x.val,by omega,by omega,by omega,by simp⟩
  · refine ⟨(x.val : ℤ) + m,by omega,by omega,by omega,?_⟩
    simp

def band (c : ℕ) (r : ℤ) : Fin 3 :=
  if r < 2*c then 0 else if r < 4*c then 1 else 2

theorem same_band {r t : ℤ} (hr₀ : 0 ≤ r) (hr : r < 2*(↑(3*c) : ℤ))
    (ht₀ : 0 ≤ t) (ht : t < 2*(↑(3*c) : ℤ)) (h : band c r = band c t) :
    -(2*(c : ℤ)) < t-r ∧ t-r < 2*c := by
  unfold band at h
  split_ifs at h <;> omega

theorem hom_three_colour (hc : Odd c) (hs : s ≤ c) (h : HomTo src dst (3*c) s) :
    ThreeColouring src dst := by
  have hm : Odd (3*c) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hc; omega)
  obtain ⟨f,hf⟩ := h
  choose r hr₀ hr hr₂ he using fun v => even_representative hm (f v)
  refine ⟨fun v => band c (r v),?_⟩
  intro e hsame
  have hb := same_band (hr₀ (src e)) (hr _) (hr₀ (dst e)) (hr _) hsame
  obtain ⟨d,hd,hp,hde⟩ := hf e
  have heq : (↑d : ZMod (3*c)) = ↑(r (dst e) - r (src e)) := by
    rw [Int.cast_sub,he,he,hde]
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
  simp only [window,Set.mem_Icc] at hd
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  have h₁ := hr₂ (src e)
  have h₂ := hr₂ (dst e)
  omega

end Colouring
section Three

variable {V : Type v} {E : Type w} {c : ℕ} {src dst : E → V}

/-- The three residues 0, c and -c form a triangle when c is odd. -/
def tri (c : ℕ) (i : Fin 3) : ZMod (3*c) :=
  if i = 0 then 0 else if i = 1 then ↑c else -↑c

theorem tri_diff (c : ℕ) {i j : Fin 3} (h : i ≠ j) :
    tri c j - tri c i = ↑c ∨ tri c j - tri c i = -↑c := by
  have ht : (↑c : ZMod (3*c)) + ↑c = -↑c := by
    apply eq_neg_of_add_eq_zero_left
    have hx : c + c + c = 3*c := by omega
    rw [← Nat.cast_add,← Nat.cast_add,hx,ZMod.natCast_self]
  have ht' : (-(↑c) : ZMod (3*c)) + (-↑c) = ↑c := by rw [← neg_add,ht,neg_neg]
  unfold tri
  split_ifs <;> first | omega | simp [sub_eq_add_neg,ht,ht']

theorem three_colour_hom (hc : Odd c) (h : ThreeColouring src dst) :
    HomTo src dst (3*c) c := by
  obtain ⟨f,hf⟩ := h
  have hp := Nat.odd_iff.mp hc
  refine ⟨fun v => tri c (f v),fun e => ?_⟩
  rcases tri_diff c (hf e) with h|h
  · exact ⟨↑c,by simp [window],by omega,by simpa only [Int.cast_natCast] using h.symm⟩
  · exact ⟨-↑c,by simp [window],by omega,
      by simpa only [Int.cast_neg,Int.cast_natCast] using h.symm⟩

theorem hom_top_iff (hc : Odd c) :
    HomTo src dst (3*c) c ↔ ThreeColouring src dst :=
  ⟨hom_three_colour hc le_rfl, three_colour_hom hc⟩

end Three

section AlgebraGap

variable {V : Type v} [Nonempty V] {E : Type w} {P m s c : ℕ}
    {src dst : E → V}

/-- Existence of compatible short inverse blocks in the finite group algebra. -/
def Pass (K : Type u) [Semiring K] (P : ℕ) (src dst : E → V) (m s : ℕ) : Prop :=
  ∃ F G : Blocks K V E P, W src dst m s 1 F ∧ W src dst m s 1 G ∧ F * G = 1

theorem pass_iff_hom (K : Type u) [Field K] (hm : Odd m) (hs : 1 ≤ s)
    (hc : s ≤ c) (hP : 4*c*m < P) :
    Pass K P src dst m s ↔ HomTo src dst m s := by
  constructor
  · rintro ⟨F,G,hf,hg,h⟩
    obtain ⟨_,_,a,ha,_⟩ := graph_short_inverse (radius_bound hc hP) hf hg h
    exact valid_to_hom ha
  · intro h
    obtain ⟨a,ha⟩ := hom_to_valid hm hs h
    exact ⟨packet P src dst 1 a,packet P src dst 1 (-a),
      packet_admissible P 1 ha,
      packet_admissible P 1 (ha.neg (fun _ => Allowed.neg)),
      packet_mul_inverse P src dst (one_mul 1) a⟩

theorem pass_zero_impossible (K : Type u) [Field K] [Nonempty E] :
    ¬ Pass K P src dst m 0 := by
  rintro ⟨F,G,hf,_,h⟩
  rw [odd_zero_iff.mp hf,zero_mul] at h
  exact zero_ne_one h

/-- Simultaneous threshold theorem. The small test is exactly cycle colouring.
Some positive threshold at most c passes precisely on 3-colourable inputs. -/
theorem algebra_gap (K : Type u) [Field K] (hc : Odd c) (hP : 4*c*(3*c) < P) :
    (Pass K P src dst (3*c) 1 ↔ CycleColouring src dst (3*c)) ∧
    (Pass K P src dst (3*c) c ↔ ThreeColouring src dst) ∧
    ((∃ s, 1 ≤ s ∧ s ≤ c ∧ Pass K P src dst (3*c) s) ↔ ThreeColouring src dst) := by
  have hc' := Nat.odd_iff.mp hc
  have hm : Odd (3*c) := Nat.odd_iff.mpr (by omega)
  have hp : 1 ≤ c := by omega
  have top : Pass K P src dst (3*c) c ↔ ThreeColouring src dst :=
    (pass_iff_hom K hm hp le_rfl hP).trans (hom_top_iff hc)
  refine ⟨(pass_iff_hom K hm le_rfl hp hP).trans hom_one_iff,top,?_,?_⟩
  · rintro ⟨s,hs,hsc,h⟩
    exact hom_three_colour hc hsc ((pass_iff_hom K hm hs hsc hP).mp h)
  · intro h
    exact ⟨c,hp,le_rfl,top.mpr h⟩

end AlgebraGap

/-! ## Block generators of the regular representation -/

section Regular

variable {K : Type u} [Field K] {A : Type v} [CommRing A] [Module K A]

/-- The ambient linear map intertwines multiplication by the specified element. -/
def Intertwines (f : A →ₗ[K] A) (a : A) : Prop := ∀ x, f (a*x) = a * f x

variable {f : A →ₗ[K] A} {a b : A}

theorem Intertwines.one (f : A →ₗ[K] A) : Intertwines f 1 := by
  intro x
  rw [one_mul,one_mul]

theorem Intertwines.mul (ha : Intertwines f a) (hb : Intertwines f b) :
    Intertwines f (a*b) := by
  intro x
  rw [mul_assoc,ha,hb,mul_assoc]

theorem Intertwines.compl (ha : Intertwines f a) : Intertwines f (1-a) := by
  intro x
  rw [sub_mul,one_mul,map_sub,ha,sub_mul,one_mul]

theorem Intertwines.pow (ha : Intertwines f a) (n : ℕ) : Intertwines f (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one f
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Intertwines.prod {ι : Type*} (s : Finset ι) (g : ι → A)
    (hg : ∀ i, Intertwines f (g i)) : Intertwines f (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one f
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (hg i).mul ih

end Regular

section Bits

variable {K : Type u} [Field K] {V : Type v} {E : Type w} {P n : ℕ}

def bit (K : Type u) [Field K] (P : ℕ) (label : V ⊕ E → Fin n → Bool)
    (i : Fin n) : Blocks K V E P :=
  (fun v => if label (.inl v) i then 1 else 0,
   fun e => if label (.inr e) i then 1 else 0)

def shiftX (K : Type u) [Field K] (V : Type v) (E : Type w) (P : ℕ) : Blocks K V E P :=
  (fun _ => single 1 1,fun _ => single (1,0) 1)

def shiftY (K : Type u) [Field K] (V : Type v) (E : Type w) (P : ℕ) : Blocks K V E P :=
  (fun _ => 1,fun _ => single (0,1) 1)

def isolate (K : Type u) [Field K] (P : ℕ) (label : V ⊕ E → Fin n → Bool)
    (b : V ⊕ E) : Blocks K V E P :=
  ∏ i, if label b i then bit K P label i else 1 - bit K P label i

theorem isolate_intertwines {f : Blocks K V E P →ₗ[K] Blocks K V E P}
    {label : V ⊕ E → Fin n → Bool} (hbit : ∀ i, Intertwines f (bit K P label i))
    (b : V ⊕ E) : Intertwines f (isolate K P label b) := by
  apply Intertwines.prod
  intro i
  split
  · exact hbit i
  · exact (hbit i).compl

theorem test_bits {A : Type*} [CommRing A] (s t : Fin n → Bool) :
    (∏ i, if s i then (if t i then (1:A) else 0)
          else 1 - (if t i then (1:A) else 0)) = if t = s then 1 else 0 := by
  by_cases h : t = s
  · subst t
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases s i <;> simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : s i <;> cases hy : t i <;> simp_all

theorem isolate_vertex (label : V ⊕ E → Fin n → Bool) (b : V ⊕ E) (v : V) :
    (isolate K P label b).1 v = if label (.inl v) = label b then 1 else 0 := by
  simp only [isolate,Prod.fst_prod,Finset.prod_apply,apply_ite Prod.fst,
    Prod.fst_sub,Prod.fst_one,Pi.sub_apply,Pi.one_apply,bit,ite_apply]
  exact test_bits _ _

theorem isolate_edge (label : V ⊕ E → Fin n → Bool) (b : V ⊕ E) (e : E) :
    (isolate K P label b).2 e = if label (.inr e) = label b then 1 else 0 := by
  simp only [isolate,Prod.snd_prod,Finset.prod_apply,apply_ite Prod.snd,
    Prod.snd_sub,Prod.snd_one,Pi.sub_apply,Pi.one_apply,bit,ite_apply]
  exact test_bits _ _

/-- Equal input at one vertex forces equal output there, despite arbitrary
input values elsewhere. -/
theorem vertex_local {f : Blocks K V E P →ₗ[K] Blocks K V E P}
    {label : V ⊕ E → Fin n → Bool} (hl : Function.Injective label)
    (hbit : ∀ i, Intertwines f (bit K P label i)) (v : V) {x y : Blocks K V E P}
    (h : x.1 v = y.1 v) : (f x).1 v = (f y).1 v := by
  have hs : isolate K P label (.inl v) * x = isolate K P label (.inl v) * y := by
    apply Prod.ext
    · funext w
      simp only [Prod.fst_mul,Pi.mul_apply,isolate_vertex]
      split
      next he =>
        have hw := Sum.inl.inj (hl he)
        subst w
        rw [h]
      · rw [zero_mul,zero_mul]
    · funext e
      simp only [Prod.snd_mul,Pi.mul_apply,isolate_edge]
      rw [if_neg (fun he => Sum.inr_ne_inl (hl he)),zero_mul,zero_mul]
  have ht := congrArg f hs
  rw [isolate_intertwines hbit,isolate_intertwines hbit] at ht
  simpa only [Prod.fst_mul,Pi.mul_apply,isolate_vertex,if_true,one_mul] using
    congrFun (congrArg Prod.fst ht) v

theorem edge_local {f : Blocks K V E P →ₗ[K] Blocks K V E P}
    {label : V ⊕ E → Fin n → Bool} (hl : Function.Injective label)
    (hbit : ∀ i, Intertwines f (bit K P label i)) (e : E) {x y : Blocks K V E P}
    (h : x.2 e = y.2 e) : (f x).2 e = (f y).2 e := by
  have hs : isolate K P label (.inr e) * x = isolate K P label (.inr e) * y := by
    apply Prod.ext
    · funext v
      simp only [Prod.fst_mul,Pi.mul_apply,isolate_vertex]
      rw [if_neg (fun he => Sum.inl_ne_inr (hl he)),zero_mul,zero_mul]
    · funext a
      simp only [Prod.snd_mul,Pi.mul_apply,isolate_edge]
      split
      next he =>
        have ha := Sum.inr.inj (hl he)
        subst a
        rw [h]
      · rw [zero_mul,zero_mul]
  have ht := congrArg f hs
  rw [isolate_intertwines hbit,isolate_intertwines hbit] at ht
  simpa only [Prod.snd_mul,Pi.mul_apply,isolate_edge,if_true,one_mul] using
    congrFun (congrArg Prod.snd ht) e

end Bits
section Rigidity

variable {K : Type u} [Field K] {V : Type v} {E : Type w} {P n : ℕ} [NeZero P]

theorem pow_vertex (v : V) (a : ZMod P) :
    ((shiftX K V E P)^a.val).1 v = single a 1 := by
  simp [shiftX,single_pow,nsmul_eq_mul]

theorem pow_edge (e : E) (a b : ZMod P) :
    ((shiftX K V E P)^a.val * (shiftY K V E P)^b.val).2 e = single (a,b) 1 := by
  simp [shiftX,shiftY,nsmul_eq_mul]

theorem regular_vertex {f : Blocks K V E P →ₗ[K] Blocks K V E P}
    {label : V ⊕ E → Fin n → Bool} (hl : Function.Injective label)
    (hbit : ∀ i, Intertwines f (bit K P label i)) (hX : Intertwines f (shiftX K V E P))
    (v : V) (x : Blocks K V E P) : (f x).1 v = x.1 v * (f 1).1 v := by
  have hr (u : AddMonoidAlgebra K (ZMod P)) :
      (f (fun _ => u,0)).1 v = u * (f 1).1 v := by
    induction u using AddMonoidAlgebra.induction_on with
    | hM a =>
      change (f (fun _ => single a 1,0)).1 v = single a 1 * (f 1).1 v
      have hx : f (shiftX K V E P ^ a.val) = shiftX K V E P ^ a.val * f 1 := by
        simpa only [mul_one] using hX.pow a.val 1
      rw [vertex_local hl hbit v (y := shiftX K V E P ^ a.val)
        (pow_vertex v a).symm, hx, Prod.fst_mul, Pi.mul_apply,pow_vertex]
    | hadd a b ha hb =>
      have he : (((fun _ => a+b),0) : Blocks K V E P) = ((fun _ => a),0) + ((fun _ => b),0) := by
        simp [Pi.add_def]
      rw [he,map_add,Prod.fst_add,Pi.add_apply,ha,hb,add_mul]
    | hsmul k a ha =>
      have he : (((fun _ => k • a),0) : Blocks K V E P) = k • ((fun _ => a),0) := by
        simp [Pi.smul_def]
      rw [he,map_smul,Prod.smul_fst,Pi.smul_apply,ha,smul_mul_assoc]
  exact (vertex_local hl hbit v (x := x) (y := (fun _ => x.1 v,0)) rfl).trans (hr _)

theorem regular_edge {f : Blocks K V E P →ₗ[K] Blocks K V E P}
    {label : V ⊕ E → Fin n → Bool} (hl : Function.Injective label)
    (hbit : ∀ i, Intertwines f (bit K P label i)) (hX : Intertwines f (shiftX K V E P))
    (hY : Intertwines f (shiftY K V E P))
    (e : E) (x : Blocks K V E P) : (f x).2 e = x.2 e * (f 1).2 e := by
  have hr (u : AddMonoidAlgebra K (ZMod P × ZMod P)) :
      (f (0,fun _ => u)).2 e = u * (f 1).2 e := by
    induction u using AddMonoidAlgebra.induction_on with
    | hM a =>
      change (f (0,fun _ => single a 1)).2 e = single a 1 * (f 1).2 e
      let z := shiftX K V E P ^ a.1.val * shiftY K V E P ^ a.2.val
      have hx : f z = z * f 1 := by
        simpa only [mul_one] using (hX.pow a.1.val).mul (hY.pow a.2.val) 1
      have he : z.2 e = single a 1 := pow_edge e a.1 a.2
      rw [edge_local hl hbit e (y := z) he.symm,hx,Prod.snd_mul,Pi.mul_apply,he]
    | hadd a b ha hb =>
      have he : ((0,fun _ => a+b) : Blocks K V E P) = (0,fun _ => a) + (0,fun _ => b) := by
        simp [Pi.add_def]
      rw [he,map_add,Prod.snd_add,Pi.add_apply,ha,hb,add_mul]
    | hsmul k a ha =>
      have he : ((0,fun _ => k • a) : Blocks K V E P) = k • (0,fun _ => a) := by
        simp [Pi.smul_def]
      rw [he,map_smul,Prod.smul_snd,Pi.smul_apply,ha,smul_mul_assoc]
  exact (edge_local hl hbit e (x := x) (y := (0,fun _ => x.2 e)) rfl).trans (hr _)

theorem regular_of_generators {f : Blocks K V E P →ₗ[K] Blocks K V E P}
    {label : V ⊕ E → Fin n → Bool} (hl : Function.Injective label)
    (hbit : ∀ i, Intertwines f (bit K P label i)) (hX : Intertwines f (shiftX K V E P))
    (hY : Intertwines f (shiftY K V E P)) (x : Blocks K V E P) :
    f x = f 1 * x := by
  rw [mul_comm]
  exact Prod.ext (funext fun v => regular_vertex hl hbit hX v x)
    (funext fun e => regular_edge hl hbit hX hY e x)

end Rigidity

/-! ## Encoding many tests in two shift graphs -/

abbrev Slots (A : Type v) (n : ℕ) := Fin (n+1) → A
abbrev Ambient (A : Type v) (n : ℕ) := Slots A n × Slots A n

section Shift

variable {A : Type v} [CommRing A] {n : ℕ}

def up (x : Slots A n) : Slots A n :=
  Fin.cases 0 (fun i => x i.castSucc)

def down (x : Slots A n) : Slots A n :=
  Fin.lastCases 0 (fun i => x i.succ)

def horn (d x : Slots A n) : Slots A n := down x + d*x

theorem up_single (i : Fin n) (a : A) :
    up (Pi.single i.castSucc a : Slots A n) = Pi.single i.succ a := by
  funext j
  cases j using Fin.cases with
  | zero => simp [up]
  | succ j => simp [up,Pi.single_apply]

theorem horn_first (d : Slots A n) (hd : d 0 = 0) (a : A) :
    horn d (Pi.single 0 a) = 0 := by
  funext j
  have hz : down (Pi.single (0 : Fin (n+1)) a) j = 0 := by
    cases j using Fin.lastCases with
    | last => simp [down]
    | cast j => simp [down]
  rw [horn,Pi.add_apply,hz,zero_add,Pi.mul_apply]
  by_cases h : j = 0
  · rw [h,hd,zero_mul]
    rfl
  · rw [Pi.single_eq_of_ne h,mul_zero]
    rfl

theorem horn_kernel (d : Slots A n) (hd : d 0 = 0) (x : Slots A n) (h : horn d x = 0) :
    x = Pi.single 0 (x 0) := by
  funext j
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have he := congrFun h i.castSucc
    simp only [horn,Pi.add_apply,down,Fin.lastCases_castSucc,Pi.mul_apply,Pi.zero_apply] at he
    have hz : d i.castSucc * x i.castSucc = 0 := by
      by_cases hi : i.castSucc = 0
      · rw [hi,hd,zero_mul]
      · rw [ih,Pi.single_eq_of_ne hi,mul_zero]
    rw [hz,add_zero] at he
    simpa using he

variable {K : Type u} [Field K] [Module K A]

/-- A commuting operator must have the same action on every slot. -/
theorem rigid_shift (d : Slots A n) (hd : d 0 = 0)
    (Q : Slots A n →ₗ[K] Slots A n)
    (hu : ∀ x, Q (up x) = up (Q x)) (hh : ∀ x, Q (horn d x) = horn d (Q x)) :
    ∃ f : A →ₗ[K] A, (∀ x i, Q x i = f (x i)) ∧ ∀ i, Intertwines f (d i) := by
  let f : A →ₗ[K] A := (LinearMap.proj 0).comp
    (Q.comp (LinearMap.single K (fun _ : Fin (n+1) => A) 0))
  have hsingle (a : A) (i : Fin (n+1)) : Q (Pi.single i a) = Pi.single i (f a) := by
    induction i using Fin.induction with
    | zero =>
      apply horn_kernel d hd
      rw [← hh,horn_first d hd,map_zero]
    | succ i ih =>
      rw [← up_single,hu,ih,up_single]
  have hq (x : Slots A n) (i : Fin (n+1)) : Q x i = f (x i) := by
    have he : x = ∑ j, (Pi.single j (x j) : Slots A n) :=
      funext fun j => by rw [Finset.sum_apply,Fintype.sum_pi_single]
    calc
      Q x i = Q (∑ j, Pi.single j (x j)) i := congrArg (fun y => Q y i) he
      _ = f (x i) := by
        rw [map_sum,Finset.sum_apply]
        simp_rw [hsingle]
        exact Fintype.sum_pi_single i (fun j => f (x j))
  refine ⟨f,hq,?_⟩
  intro i a
  let x : Slots A n := fun _ => a
  have he := congrFun (hh x) i
  simp only [hq,horn,Pi.add_apply,Pi.mul_apply,map_add] at he
  have hd' : f (down x i) = down (Q x) i := by
    cases i using Fin.lastCases with
    | last => simp [down]
    | cast j => simp [down,hq]
  rw [hd'] at he
  exact add_left_cancel he

/-- The five inclusions on the fixed markers, written on ambient vectors. -/
structure Keeps (d : Slots A n) (G : Ambient A n →ₗ[K] Ambient A n) : Prop where
  first : ∀ x, (G (x,0)).2 = 0
  second : ∀ x, (G (0,x)).1 = 0
  diag : ∀ x, (G (x,x)).1 = (G (x,x)).2
  above : ∀ x, (G (x,up x)).2 = up (G (x,up x)).1
  below : ∀ x, (G (x,horn d x)).2 = horn d (G (x,horn d x)).1

theorem rigid_markers {d : Slots A n} (hd : d 0 = 0)
    {G : Ambient A n →ₗ[K] Ambient A n} (h : Keeps d G) :
    ∃ f : A →ₗ[K] A,
      (∀ x, G x = (fun i => f (x.1 i), fun i => f (x.2 i))) ∧
      ∀ i, Intertwines f (d i) := by
  let Q : Slots A n →ₗ[K] Slots A n := (LinearMap.fst K _ _).comp
    (G.comp (LinearMap.inl K _ _))
  have h1 (x y : Slots A n) : (G (x,y)).1 = Q x := by
    have he : (x,y) = (x,0) + (0,y) := by simp
    rw [he,map_add,Prod.fst_add,h.second,add_zero]
    rfl
  have h2 (x y : Slots A n) : (G (x,y)).2 = Q y := by
    have he : (x,y) = (x,0) + (0,y) := by simp
    have hz : (G (0,y)).2 = (G (y,y)).2 := by
      have hy : (y,y) = (y,0) + (0,y) := by simp
      rw [hy,map_add,Prod.snd_add,h.first,zero_add]
    rw [he,map_add,Prod.snd_add,h.first,zero_add,hz,← h.diag,h1]
  have hu (x : Slots A n) : Q (up x) = up (Q x) := by rw [← h2 x,h.above,h1]
  have hh (x : Slots A n) : Q (horn d x) = horn d (Q x) := by rw [← h2 x,h.below,h1]
  obtain ⟨f,hf,hg⟩ := rigid_shift d hd Q hu hh
  exact ⟨f,fun x => Prod.ext ((h1 x.1 x.2).trans (funext (hf x.1)))
    ((h2 x.1 x.2).trans (funext (hf x.2))),hg⟩

end Shift

/-! ## Exact five-marker equivalence on the ambient space -/

section Scale

variable {A : Type v} [CommRing A] {n : ℕ}

def broadcast (n : ℕ) (F : A) : Ambient A n := (fun _ => F,fun _ => F)

omit [CommRing A] in
theorem broadcast_injective (n : ℕ) : Function.Injective (broadcast (A := A) n) := by
  intro x y h
  exact congrFun (congrArg Prod.fst h) 0

theorem broadcast_mul (n : ℕ) (F G : A) :
    broadcast n (F * G) = broadcast n F * broadcast n G := rfl

theorem broadcast_one (n : ℕ) : broadcast n (1 : A) = 1 := rfl

theorem up_smul (F : A) (x : Slots A n) :
    up (fun i => F * x i) = fun i => F * (up x i) := by
  funext i
  cases i using Fin.cases <;> simp [up]

theorem horn_smul (d : Slots A n) (F : A) (x : Slots A n) :
    horn d (fun i => F * x i) = fun i => F * (horn d x i) := by
  have h : down (fun i => F * x i) = fun i => F * (down x i) := by
    funext i
    cases i using Fin.lastCases <;> simp [down]
  funext i
  simp only [horn,Pi.add_apply,Pi.mul_apply,h,mul_add]
  rw [mul_left_comm (d i) F]

variable (K : Type u) [Field K] [Module K A] [SMulCommClass K A A]

def scale (n : ℕ) (F : A) : Ambient A n →ₗ[K] Ambient A n :=
  LinearMap.mulLeft K (broadcast n F)

theorem scale_apply (F : A) (x : Ambient A n) :
    scale K n F x = (fun i => F * x.1 i,fun i => F * x.2 i) := rfl

theorem keeps_scale (d : Slots A n) (F : A) : Keeps d (scale K n F) where
  first _ := by simp [scale,broadcast]
  second _ := by simp [scale,broadcast]
  diag _ := rfl
  above x := (up_smul F x).symm
  below x := (horn_smul d F x).symm

theorem scale_inverse_iff (n : ℕ) {F G : A} :
    (∀ x, scale K n F (scale K n G x) = x) ↔ F * G = 1 := by
  constructor
  · intro h
    have hu := h 1
    change broadcast n F * (broadcast n G * 1) = 1 at hu
    rw [mul_one] at hu
    exact broadcast_injective n hu
  · intro h x
    change broadcast n F * (broadcast n G * x) = x
    rw [← mul_assoc,← broadcast_mul,h,broadcast_one,one_mul]

theorem scale_injective (n : ℕ) : Function.Injective (scale (A := A) K n) := by
  intro x y h
  have he := LinearMap.congr_fun h 1
  change broadcast n x * 1 = broadcast n y * 1 at he
  rw [mul_one,mul_one] at he
  exact broadcast_injective n he

end Scale

section Generators

variable {K : Type u} [Field K] {V : Type v} {E : Type w} {P n : ℕ}

def generators (K : Type u) [Field K] (P : ℕ) (label : V ⊕ E → Fin n → Bool) :
    Slots (Blocks K V E P) (n+2) :=
  Fin.cases 0 (Fin.lastCases (shiftY K V E P)
    (Fin.lastCases (shiftX K V E P) (bit K P label)))

/-- Every ambient endomorphism preserving all five markers is regular multiplication
on all slots by a unique tuple. -/
theorem five_markers_iff [NeZero P] {label : V ⊕ E → Fin n → Bool}
    (hl : Function.Injective label)
    (G : Ambient (Blocks K V E P) (n+2) →ₗ[K] Ambient (Blocks K V E P) (n+2)) :
    Keeps (generators K P label) G ↔ ∃! F, G = scale K (n+2) F := by
  constructor
  · intro h
    obtain ⟨f,hf,hg⟩ := rigid_markers (by simp [generators] : generators K P label 0 = 0) h
    have hb (i : Fin n) : Intertwines f (bit K P label i) := by
      simpa only [generators,Fin.cases_succ,Fin.lastCases_castSucc] using
        hg i.castSucc.castSucc.succ
    have hx : Intertwines f (shiftX K V E P) := by
      simpa only [generators,Fin.cases_succ,Fin.lastCases_castSucc,Fin.lastCases_last] using
        hg (Fin.last n).castSucc.succ
    have hy : Intertwines f (shiftY K V E P) := by
      simpa only [generators,Fin.cases_succ,Fin.lastCases_last] using hg (Fin.last (n+1)).succ
    have he : G = scale K (n+2) (f 1) := by
      apply LinearMap.ext
      intro x
      rw [hf,scale_apply K]
      exact Prod.ext (funext (fun i => regular_of_generators hl hb hx hy (x.1 i)))
        (funext (fun i => regular_of_generators hl hb hx hy (x.2 i)))
    exact ⟨f 1,he,fun F hF => scale_injective K _ (hF.symm.trans he)⟩
  · rintro ⟨F,rfl,_⟩
    exact keeps_scale K _ F

end Generators

/-! ## The changing arm as an actual submodule -/

section LinearFlags

variable {K : Type u} [Field K] {A : Type v} [AddMonoid A] {T : Type w} [AddMonoid T]
    {q : A →+ T} {X : Set A} {f g : AddMonoidAlgebra K T}

omit [AddMonoid A] [AddMonoid T] in
theorem domain_scalar (g : A → T) (k : K) (x : AddMonoidAlgebra K A) :
    mapDomain g (k • x) = k • mapDomain g x := by
  apply coeff_injective
  exact Finsupp.mapDomain_smul (f := g) k x.coeff

theorem Supported.add (hf : Supported q X f) (hg : Supported q X g) :
    Supported q X (f + g) := by
  intro t ht
  by_cases h : t ∈ f.coeff.support
  · exact hf t h
  · apply hg t
    rw [Finsupp.mem_support_iff,coeff_add,Finsupp.add_apply,
        Finsupp.notMem_support_iff.mp h,zero_add] at ht
    exact Finsupp.mem_support_iff.mpr ht

theorem Supported.smul (hf : Supported q X f) (k : K) : Supported q X (k • f) := by
  intro t ht
  apply hf t
  rw [Finsupp.mem_support_iff]
  intro he
  rw [Finsupp.mem_support_iff,coeff_smul_apply,he,smul_zero] at ht
  exact ht rfl

variable {V : Type v} {E : Type w} {P m i p : ℕ} {src dst : E → V}

theorem W.zero : W src dst m i p (0 : Blocks K V E P) := by
  unfold W
  exact ⟨by simp [Supported],by simp [Supported],by simp,by simp,
    ⟨0,by simp [aug],by simp [aug]⟩⟩

theorem W.add {F G : Blocks K V E P} (hf : W src dst m i p F) (hg : W src dst m i p G) :
    W src dst m i p (F+G) := by
  unfold W at *
  obtain ⟨k,hk,hk'⟩ := hf.common
  obtain ⟨l,hl,hl'⟩ := hg.common
  refine ⟨fun v => (hf.vertex v).add (hg.vertex v),
    fun e => (hf.edge e).add (hg.edge e),?_,?_,⟨k+l,?_,?_⟩⟩
  · intro e
    simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply,mapDomain_add,hf.fst,hg.fst]
  · intro e
    simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply,mapDomain_add,hf.snd,hg.snd]
  · intro v
    change aug (F.1 v + G.1 v) = _
    rw [show aug (F.1 v + G.1 v) = aug (F.1 v) + aug (G.1 v) from mapDomain_add _ _ _,
      hk,hl,single_add]
  · intro e
    change aug (F.2 e + G.2 e) = _
    rw [show aug (F.2 e + G.2 e) = aug (F.2 e) + aug (G.2 e) from mapDomain_add _ _ _,
      hk',hl',single_add]

theorem W.smul {F : Blocks K V E P} (hf : W src dst m i p F) (k : K) :
    W src dst m i p (k • F) := by
  unfold W at *
  obtain ⟨l,hl,hl'⟩ := hf.common
  refine ⟨fun v => (hf.vertex v).smul k,fun e => (hf.edge e).smul k,?_,?_,⟨k • l,?_,?_⟩⟩
  · intro e
    simp only [Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,domain_scalar,hf.fst]
  · intro e
    simp only [Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,domain_scalar,hf.snd]
  · intro v
    change aug (k • F.1 v) = _
    rw [show aug (k • F.1 v) = k • aug (F.1 v) from domain_scalar _ _ _,hl,smul_single]
  · intro e
    change aug (k • F.2 e) = _
    rw [show aug (k • F.2 e) = k • aug (F.2 e) from domain_scalar _ _ _,hl',smul_single]

theorem W.one : W src dst m 0 0 (1 : Blocks K V E P) := by
  rw [even_zero_iff]
  refine ⟨1,Prod.ext ?_ ?_⟩
  · funext v
    change 1 = single (reduce P 0) (1 : K)
    rw [map_zero]
    rfl
  · funext e
    change 1 = single (reduce₂ P 0) (1 : K)
    rw [map_zero]
    rfl

end LinearFlags

abbrev Space (K : Type u) [Field K] (V : Type v) (E : Type w) (P n : ℕ) :=
  Ambient (Blocks K V E P) (n+2)

def colA (n : ℕ) : Fin (n+2+1) := ⟨1,by omega⟩
def colB (n : ℕ) : Fin (n+2+1) := ⟨2,by omega⟩

theorem distinct_cols (n : ℕ) : colA n ≠ colB n := by simp [colA,colB]

section Moving

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n i j s : ℕ} {src dst : E → V} {b : Bool}

structure Moving (src dst : E → V) (m i : ℕ) (b : Bool) (x : Space K V E P n) : Prop where
  last : x.2 = 0
  a : W src dst m i b.toNat (x.1 (colA n))
  c : W src dst m i (!b).toNat (x.1 (colB n))
  other : ∀ j, j ≠ colA n → j ≠ colB n → x.1 j = 0

def moving (K : Type u) [Field K] (P n : ℕ) (src dst : E → V) (m i : ℕ)
    (b : Bool) : Submodule K (Space K V E P n) where
  carrier := {x | Moving src dst m i b x}
  zero_mem' := ⟨rfl,.zero,.zero,fun _ _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    change Moving src dst m i b x at hx
    change Moving src dst m i b y at hy
    exact ⟨by rw [Prod.snd_add,hx.last,hy.last,add_zero],hx.a.add hy.a,hx.c.add hy.c,
      fun r h1 h2 => by rw [Prod.fst_add,Pi.add_apply,hx.other r h1 h2,hy.other r h1 h2,add_zero]⟩
  smul_mem' := by
    intro k x hx
    change Moving src dst m i b x at hx
    exact ⟨by rw [Prod.smul_snd,hx.last,smul_zero],hx.a.smul k,hx.c.smul k,
      fun r h1 h2 => by rw [Prod.smul_fst,Pi.smul_apply,hx.other r h1 h2,smul_zero]⟩

theorem Moving.mono {x : Space K V E P n} (hx : Moving src dst m i b x) (hij : i ≤ j) :
    Moving src dst m j b x :=
  ⟨hx.last,hx.a.mono hij,hx.c.mono hij,hx.other⟩

theorem moving_scale {F : Blocks K V E P} (hf : W src dst m s 1 F)
    {x : Space K V E P n} (hx : Moving src dst m i b x) (hij : s+i ≤ j) :
    Moving src dst m j (!b) (scale K (n+2) F x) := by
  have h1 : (1 + b.toNat) % 2 = (!b).toNat := by cases b <;> decide
  have h2 : (1 + (!b).toNat) % 2 = (!(!b)).toNat := by cases b <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · funext r
    change F * x.2 r = 0
    rw [hx.last,Pi.zero_apply,mul_zero]
  · rw [← h1]
    exact (hf.mul hx.a).mono hij
  · rw [← h2]
    exact (hf.mul hx.c).mono hij
  · intro r ha hc
    change F * x.1 r = 0
    rw [hx.other r ha hc,mul_zero]

theorem read_initial {F : Blocks K V E P}
    (h : ∀ x, Moving src dst m 0 b x → Moving src dst m s (!b) (scale K (n+2) F x)) :
    W src dst m s 1 F := by
  cases b
  · let x : Space K V E P n := (Pi.single (colA n) 1,0)
    have hx : Moving src dst m 0 false x := by
      refine ⟨rfl,?_,?_,?_⟩
      · simp only [x,Pi.single_eq_same]
        exact W.one
      · simp only [x,Pi.single_eq_of_ne (Ne.symm (distinct_cols n))]
        exact W.zero
      · intro r ha _
        exact Pi.single_eq_of_ne ha _
    have hm := (h x hx).a
    change W src dst m s 1 (F * x.1 (colA n)) at hm
    simpa only [x,Pi.single_eq_same,mul_one] using hm
  · let x : Space K V E P n := (Pi.single (colB n) 1,0)
    have hx : Moving src dst m 0 true x := by
      refine ⟨rfl,?_,?_,?_⟩
      · simp only [x,Pi.single_eq_of_ne (distinct_cols n)]
        exact W.zero
      · simp only [x,Pi.single_eq_same]
        exact W.one
      · intro r _ hc
        exact Pi.single_eq_of_ne hc _
    have hm := (h x hx).c
    change W src dst m s 1 (F * x.1 (colB n)) at hm
    simpa only [x,Pi.single_eq_same,mul_one] using hm

end Moving

/-! ## Six flags and the terminal comparison condition -/

inductive Arm
  | first
  | second
  | diag
  | above
  | below
  | flip
  deriving DecidableEq

section Arms

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n i j s : ℕ} {src dst : E → V} {b : Bool}

def upLinear (K : Type u) [Field K] {A : Type*} [CommRing A] [Module K A] (r : ℕ) :
    Slots A r →ₗ[K] Slots A r where
  toFun := up
  map_add' := by
    intro x y
    funext i
    cases i using Fin.cases <;> simp [up]
  map_smul' := by
    intro k x
    funext i
    cases i using Fin.cases <;> simp [up]

def hornLinear (K : Type u) [Field K] {A : Type*} [CommRing A] [Module K A]
    [SMulCommClass K A A] {r : ℕ} (d : Slots A r) : Slots A r →ₗ[K] Slots A r where
  toFun := horn d
  map_add' := by
    intro x y
    have he : down (x+y) = down x + down y := by
      funext i
      cases i using Fin.lastCases <;> simp [down]
    rw [horn,he,mul_add,horn,horn,add_add_add_comm]
  map_smul' := by
    intro k x
    have he : down (k • x) = k • down x := by
      funext i
      cases i using Fin.lastCases <;> simp [down]
    rw [horn,he,mul_smul_comm,horn,RingHom.id_apply,smul_add]

def branch (K : Type u) [Field K] (P : ℕ) (src dst : E → V) (m : ℕ)
    (label : V ⊕ E → Fin n → Bool) (b : Bool) (a : Arm) (i : ℕ) :
    Submodule K (Space K V E P n) :=
  match a with
  | .first => LinearMap.ker (LinearMap.snd K _ _)
  | .second => LinearMap.ker (LinearMap.fst K _ _)
  | .diag => LinearMap.graph (LinearMap.id : _ →ₗ[K] _)
  | .above => LinearMap.graph (upLinear K (n+2))
  | .below => LinearMap.graph (hornLinear K (generators K P label))
  | .flip => moving K P n src dst m i b

variable {label : V ⊕ E → Fin n → Bool}

theorem branch_mono (a : Arm) (hij : i ≤ j) :
    branch K P src dst m label b a i ≤ branch K P src dst m label b a j := by
  cases a
  all_goals try exact le_rfl
  intro x hx
  exact Moving.mono hx hij

/-- Both comparison directions have this form, using the two settings of b. -/
def AtStart (src dst : E → V) (m : ℕ) (label : V ⊕ E → Fin n → Bool) (s : ℕ)
    (b : Bool) (G : Space K V E P n →ₗ[K] Space K V E P n) : Prop :=
  ∀ a x, x ∈ branch K P src dst m label b a 0 →
    G x ∈ branch K P src dst m label (!b) a s

theorem AtStart.extract [NeZero P] (hl : Function.Injective label)
    {G : Space K V E P n →ₗ[K] Space K V E P n} (h : AtStart src dst m label s b G) :
    ∃ F : Blocks K V E P, G = scale K (n+2) F ∧ W src dst m s 1 F := by
  have hk : Keeps (generators K P label) G :=
    ⟨fun x => h .first (x,0) rfl, fun x => h .second (0,x) rfl,
     fun x => Eq.symm (h .diag (x,x) rfl), fun x => h .above (x,up x) rfl,
     fun x => h .below (x,horn (generators K P label) x) rfl⟩
  obtain ⟨F,rfl,_⟩ := (five_markers_iff hl G).mp hk
  exact ⟨F,rfl,read_initial (b := b) (n := n) (h .flip)⟩

theorem branch_scale {F : Blocks K V E P} (hf : W src dst m s 1 F)
    (a : Arm) {x : Space K V E P n}
    (hx : x ∈ branch K P src dst m label b a i) (hij : s+i ≤ j) :
    scale K (n+2) F x ∈ branch K P src dst m label (!b) a j := by
  have h := keeps_scale K (generators K P label) F
  obtain ⟨u,v⟩ := x
  cases a with
  | first =>
    change v = 0 at hx
    subst v
    exact h.first _
  | second =>
    change u = 0 at hx
    subst u
    exact h.second _
  | diag =>
    change v = u at hx
    subst v
    exact (h.diag _).symm
  | above =>
    change v = up u at hx
    subst v
    exact h.above _
  | below =>
    change v = horn (generators K P label) u at hx
    subst v
    exact h.below _
  | flip => exact moving_scale hf hx hij

theorem atStart_iff [NeZero P] (hl : Function.Injective label)
    {G : Space K V E P n →ₗ[K] Space K V E P n} :
    AtStart src dst m label s b G ↔
    ∃ F : Blocks K V E P, G = scale K (n+2) F ∧ W src dst m s 1 F := by
  refine ⟨AtStart.extract hl,?_⟩
  rintro ⟨F,rfl,hf⟩ a x hx
  exact branch_scale hf a hx (by omega)

end Arms

/-! ## Closed-left extension on the real plane -/

abbrev Point := ℝ × ℝ

def shift (d : ℝ) (p : Point) : Point := (p.1 + d, p.2 + d)

theorem shift_zero (p : Point) : shift 0 p = p := by simp [shift]
theorem shift_le {d : ℝ} (hd : 0 ≤ d) (p : Point) : p ≤ shift d p :=
  ⟨le_add_of_nonneg_right hd,le_add_of_nonneg_right hd⟩

theorem shift_mono (d : ℝ) {p q : Point} (hp : p ≤ q) : shift d p ≤ shift d q :=
  ⟨add_le_add_left hp.1 d,add_le_add_left hp.2 d⟩

def Arm.index : Arm → ℕ
  | .first => 0
  | .second => 1
  | .diag => 2
  | .above => 3
  | .below => 4
  | .flip => 5

theorem Arm.index_injective : Function.Injective Arm.index := by
  intro a b he
  cases a <;> cases b <;> simp_all [Arm.index]

def anchor (g : ℕ) (a : Arm) : Point :=
  ((a.index : ℝ) * (g+1), (5 - (a.index : ℝ)) * (g+1))

def elapsed (g : ℕ) (p : Point) (a : Arm) : ℝ :=
  min (p.1 - (anchor g a).1) (p.2 - (anchor g a).2)

def Full (g : ℕ) (p : Point) : Prop :=
  (∃ a b, a ≠ b ∧ anchor g a ≤ p ∧ anchor g b ≤ p) ∨
  (∃ a, shift g (anchor g a) ≤ p)

section Geometry

variable {g : ℕ} {p q : Point} {a b : Arm} {d : ℝ}

theorem Full.mono (hp : Full g p) (hpq : p ≤ q) : Full g q := by
  rcases hp with ⟨a,b,hab,ha,hb⟩|⟨a,ha⟩
  · exact .inl ⟨a,b,hab,ha.trans hpq,hb.trans hpq⟩
  · exact .inr ⟨a,ha.trans hpq⟩

theorem elapsed_nonneg (ha : anchor g a ≤ p) : 0 ≤ elapsed g p a :=
  le_min (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)

theorem elapsed_mono (a : Arm) (hpq : p ≤ q) : elapsed g p a ≤ elapsed g q a :=
  min_le_min (sub_le_sub_right hpq.1 _) (sub_le_sub_right hpq.2 _)

theorem elapsed_shift (g : ℕ) (p : Point) (a : Arm) (d : ℝ) :
    elapsed g (shift d p) a = d + elapsed g p a := by
  simp only [elapsed,shift]
  rw [← min_add_add_left]
  congr 1 <;> linarith

theorem elapsed_anchor (g : ℕ) (d : ℝ) (a : Arm) :
    elapsed g (shift d (anchor g a)) a = d := by
  simp [elapsed_shift,show elapsed g (anchor g a) a = 0 by simp [elapsed]]

theorem anchor_only (hd : d < g) (ha : anchor g b ≤ shift d (anchor g a)) : b = a := by
  have h0 : (0:ℝ) ≤ g := Nat.cast_nonneg g
  have h1 := ha.1
  have h2 := ha.2
  simp only [anchor,shift] at h1 h2
  apply Arm.index_injective
  rcases lt_trichotomy b.index a.index with h|h|h
  · have hn : (b.index : ℝ) + 1 ≤ a.index := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hl := mul_le_mul_of_nonneg_right hn (show (0:ℝ) ≤ g+1 by linarith)
    linarith
  · exact h
  · have hn : (a.index : ℝ) + 1 ≤ b.index := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hl := mul_le_mul_of_nonneg_right hn (show (0:ℝ) ≤ g+1 by linarith)
    linarith

theorem anchor_not_full (hd : d < g) (a : Arm) : ¬ Full g (shift d (anchor g a)) := by
  rintro (⟨i,j,hij,hi,hj⟩|⟨i,hi⟩)
  · exact hij ((anchor_only hd hi).trans (anchor_only hd hj).symm)
  · have h0 := shift_le (Nat.cast_nonneg (α := ℝ) g) (anchor g i)
    have he := anchor_only hd (h0.trans hi)
    subst i
    exact hd.not_ge (le_of_add_le_add_left hi.1)

end Geometry

abbrev Plan (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] :=
  Arm → ℕ → Submodule K A

abbrev Bifiltration (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] :=
  Point → Submodule K A

section Plane

variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {g : ℕ} {p q : Point} {a : Arm} {d : ℝ}

open scoped Classical in
def plane (g : ℕ) (B : Plan K A) : Bifiltration K A := fun p =>
  if Full g p then ⊤ else
  if h : ∃ a, anchor g a ≤ p then B h.choose ⌊elapsed g p h.choose⌋₊ else ⊥

theorem plane_full (B : Plan K A) (hf : Full g p) : plane g B p = ⊤ := by
  simp [plane,hf]

theorem plane_empty (B : Plan K A) (hf : ¬ Full g p)
    (ha : ¬ ∃ a, anchor g a ≤ p) : plane g B p = ⊥ := by
  simp [plane,hf,ha]

theorem plane_proper (B : Plan K A) (hf : ¬ Full g p) (ha : anchor g a ≤ p) :
    plane g B p = B a ⌊elapsed g p a⌋₊ := by
  have he : ∃ i, anchor g i ≤ p := ⟨a,ha⟩
  have hh : he.choose = a := by
    by_contra hn
    exact hf (.inl ⟨_,_,hn,he.choose_spec,ha⟩)
  rw [plane,if_neg hf,dif_pos he,hh]

theorem plane_anchor (B : Plan K A) (hd : 0 ≤ d) (hg : d < g) (a : Arm) :
    plane g B (shift d (anchor g a)) = B a ⌊d⌋₊ := by
  rw [plane_proper B (anchor_not_full hg a) (shift_le hd _),elapsed_anchor]

theorem plane_start (B : Plan K A) (hg : 0 < g) (a : Arm) :
    plane g B (anchor g a) = B a 0 := by
  have hp := plane_anchor B le_rfl (show (0:ℝ) < g by exact_mod_cast hg) a
  simpa [shift_zero] using hp

theorem plane_transport {B C : Plan K A} (f : A →ₗ[K] A)
    (hd : 0 ≤ d) (hpq : shift d p ≤ q)
    (h : ∀ a i j x, ⌊d⌋₊ + i ≤ j → x ∈ B a i → f x ∈ C a j) :
    ∀ x, x ∈ plane g B p → f x ∈ plane g C q := by
  intro x hx
  by_cases hf : Full g q
  · rw [plane_full C hf]
    exact Submodule.mem_top
  have hle := (shift_le hd p).trans hpq
  have hp : ¬ Full g p := fun h' => hf (h'.mono hle)
  by_cases ha : ∃ a, anchor g a ≤ p
  · obtain ⟨a,ha⟩ := ha
    rw [plane_proper B hp ha] at hx
    rw [plane_proper C hf (ha.trans hle)]
    apply h _ _ _ _ _ hx
    apply Nat.le_floor
    rw [Nat.cast_add]
    have hm := elapsed_mono (g := g) a hpq
    rw [elapsed_shift] at hm
    exact (add_le_add (Nat.floor_le hd) (Nat.floor_le (elapsed_nonneg ha))).trans hm
  · rw [plane_empty B hp ha,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

theorem plane_mono {B : Plan K A} (h : ∀ a, Monotone (B a)) : Monotone (plane g B) := by
  intro p q hpq x hx
  apply plane_transport (B := B) (C := B) (LinearMap.id : A →ₗ[K] A)
    (d := 0) le_rfl (by simpa [shift_zero] using hpq) _ x hx
  intro a i j y hij hy
  exact h a (le_trans (Nat.le_add_left _ _) hij) hy

theorem plane_late (B C : Plan K A) (hd : (g : ℝ) ≤ d) (p : Point) :
    plane g B p ≤ plane g C (shift d p) := by
  by_cases ha : ∃ a, anchor g a ≤ p
  · obtain ⟨a,ha⟩ := ha
    have hf : Full g (shift d p) := .inr ⟨a,⟨add_le_add ha.1 hd,add_le_add ha.2 hd⟩⟩
    rw [plane_full C hf]
    exact le_top
  · have hf : ¬ Full g p := by
      rintro (⟨i,_,_,hi,_⟩|⟨i,hi⟩)
      · exact ha ⟨i,hi⟩
      · exact ha ⟨i,(shift_le (Nat.cast_nonneg _) _).trans hi⟩
    rw [plane_empty B hf ha]
    exact bot_le

end Plane

/-! ## Pointwise interleavings of subspace bifiltrations -/

section Inter

variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]

/-- Naturality of maps between nested subspaces, expressed on input vectors
which agree in the ambient space. For monotone M and N, this is the usual square. -/
structure Comparison (M N : Bifiltration K A) (d : ℝ) where
  app : ∀ p, M p →ₗ[K] N (shift d p)
  natural : ∀ {p q : Point}, p ≤ q → ∀ (x : M p) (y : M q), x.val = y.val →
    (app p x).val = (app q y).val

/-- The composites are the inclusion maps, so the underlying vectors are unchanged. -/
structure Interleaving (M N : Bifiltration K A) (d : ℝ) where
  f : Comparison M N d
  g : Comparison N M d
  gf : ∀ p x, (g.app (shift d p) (f.app p x)).val = x.val
  fg : ∀ p y, (f.app (shift d p) (g.app p y)).val = y.val

def Moves (M N : Bifiltration K A) (d : ℝ) (F : A →ₗ[K] A) : Prop :=
  ∀ p x, x ∈ M p → F x ∈ N (shift d p)

structure AmbientPair (M N : Bifiltration K A) (d : ℝ) where
  F : A →ₗ[K] A
  G : A →ₗ[K] A
  hF : Moves M N d F
  hG : Moves N M d G
  GF : ∀ x, G (F x) = x
  FG : ∀ y, F (G y) = y

variable {M N : Bifiltration K A} {d : ℝ} {q : Point}

theorem comparison_ext {f g : Comparison M N d}
    (h : ∀ p x, (f.app p x).val = (g.app p x).val) : f = g := by
  have he : f.app = g.app := funext fun p => LinearMap.ext fun x => Subtype.ext (h p x)
  cases f; cases g
  congr

theorem interleaving_ext {x y : Interleaving M N d} (hf : x.f = y.f) (hg : x.g = y.g) :
    x = y := by
  cases x; cases y
  congr

theorem ambient_ext {x y : AmbientPair M N d} (hf : x.F = y.F) (hg : x.G = y.G) :
    x = y := by
  cases x; cases y
  congr

def restrictMap (F : A →ₗ[K] A) (h : Moves M N d F) : Comparison M N d where
  app p := (F.comp (M p).subtype).codRestrict (N (shift d p)) (fun x => h p x x.property)
  natural _ _ _ hxy := congrArg F hxy

def pullTop (h : M q = ⊤) : A →ₗ[K] M q :=
  (LinearMap.id : A →ₗ[K] A).codRestrict (M q) (fun _ => by rw [h]; exact Submodule.mem_top)

def terminal (f : Comparison M N d) (h : M q = ⊤) : A →ₗ[K] A :=
  (N (shift d q)).subtype.comp ((f.app q).comp (pullTop h))

/-- The common upper bound p ⊔ q compares any point with the chosen full fibre. -/
theorem terminal_action (hm : Monotone M) (f : Comparison M N d)
    (hq : M q = ⊤) (p : Point) (x : M p) :
    terminal f hq x.val = (f.app p x).val := by
  let z : M (p ⊔ q) := ⟨x.val,hm le_sup_left x.property⟩
  exact (f.natural le_sup_right (pullTop hq x.val) z rfl).trans
    (f.natural le_sup_left x z rfl).symm

theorem terminal_moves (hm : Monotone M) (f : Comparison M N d) (hq : M q = ⊤) :
    Moves M N d (terminal f hq) := by
  intro p x hx
  exact (terminal_action hm f hq p ⟨x,hx⟩).symm ▸ (f.app p ⟨x,hx⟩).property

def toAmbient (hm : Monotone M) (hn : Monotone N) (hq : M q = ⊤) (hr : N q = ⊤)
    (w : Interleaving M N d) : AmbientPair M N d where
  F := terminal w.f hq
  G := terminal w.g hr
  hF := terminal_moves hm w.f hq
  hG := terminal_moves hn w.g hr
  GF x := (terminal_action hn w.g hr (shift d q) (w.f.app q (pullTop hq x))).trans
    (w.gf q (pullTop hq x))
  FG y := (terminal_action hm w.f hq (shift d q) (w.g.app q (pullTop hr y))).trans
    (w.fg q (pullTop hr y))

def fromAmbient (w : AmbientPair M N d) : Interleaving M N d where
  f := restrictMap w.F w.hF
  g := restrictMap w.G w.hG
  gf _ x := w.GF x.val
  fg _ y := w.FG y.val

def terminalEquiv (hm : Monotone M) (hn : Monotone N) (hq : M q = ⊤) (hr : N q = ⊤) :
    Interleaving M N d ≃ AmbientPair M N d where
  toFun := toAmbient hm hn hq hr
  invFun := fromAmbient
  left_inv w := interleaving_ext (comparison_ext (terminal_action hm w.f hq))
    (comparison_ext (terminal_action hn w.g hr))
  right_inv _ := ambient_ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)

def planeEquiv {g : ℕ} {B C : Plan K A}
    (hb : ∀ a, Monotone (B a)) (hc : ∀ a, Monotone (C a)) :
    Interleaving (plane g B) (plane g C) d ≃ AmbientPair (plane g B) (plane g C) d :=
  terminalEquiv (plane_mono hb) (plane_mono hc)
    (plane_full B (.inr ⟨.first,le_rfl⟩)) (plane_full C (.inr ⟨.first,le_rfl⟩))

def lateInterleaving (g : ℕ) (hd : (g:ℝ) ≤ d) (B C : Plan K A) :
    Interleaving (plane g B) (plane g C) d :=
  fromAmbient ⟨LinearMap.id,LinearMap.id,
    fun p _ hx => plane_late B C hd p hx,
    fun p _ hx => plane_late C B hd p hx,
    fun _ => rfl,fun _ => rfl⟩

end Inter

/-! ## Classification of actual real-shift interleavings -/

/-- The two diagrams are obtained by setting b to false and true. -/
def model (K : Type u) [Field K] {V : Type v} {E : Type w} {n : ℕ}
    (P : ℕ) (src dst : E → V) (m c : ℕ) (label : V ⊕ E → Fin n → Bool) (b : Bool) :
    Bifiltration K (Space K V E P n) :=
  plane (c+1) (branch K P src dst m label b)

section Exact

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool}
    {d : ℝ} {b : Bool}

theorem model_mono : Monotone (model K P src dst m c label b) :=
  plane_mono (fun a _ _ h => branch_mono a h)

theorem floor_small (hd : 0 ≤ d) (hg : d < ((c+1 : ℕ) : ℝ)) : ⌊d⌋₊ ≤ c := by
  have h : (⌊d⌋₊ : ℝ) < (((c+1 : ℕ) : ℝ) : ℝ) := lt_of_le_of_lt (Nat.floor_le hd) hg
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

theorem moves_extract [NeZero P] (hl : Function.Injective label)
    (hd : 0 ≤ d) (hg : d < ((c+1 : ℕ) : ℝ))
    {G : Space K V E P n →ₗ[K] Space K V E P n}
    (h : Moves (model K P src dst m c label b) (model K P src dst m c label (!b)) d G) :
    ∃ F : Blocks K V E P, G = scale K (n+2) F ∧ W src dst m ⌊d⌋₊ 1 F := by
  apply AtStart.extract (b := b) hl
  intro a x hx
  have he := h (anchor (c+1) a) x
  unfold model at he
  rw [plane_start _ (Nat.succ_pos c),plane_anchor _ hd hg] at he
  exact he hx

theorem scale_moves (label : V ⊕ E → Fin n → Bool) (b : Bool) (c : ℕ)
    (hd : 0 ≤ d) {F : Blocks K V E P} (hf : W src dst m ⌊d⌋₊ 1 F) :
    Moves (model K P src dst m c label b) (model K P src dst m c label (!b)) d
      (scale K (n+2) F) := by
  intro p
  exact plane_transport _ hd le_rfl (fun a _ _ _ hij hx => branch_scale hf a hx hij)

abbrev InversePairs (K : Type u) [Field K] (P : ℕ) (src dst : E → V) (m s : ℕ) :=
  {fg : Blocks K V E P × Blocks K V E P //
    W src dst m s 1 fg.1 ∧ W src dst m s 1 fg.2 ∧ fg.1 * fg.2 = 1}

def scalePair (label : V ⊕ E → Fin n → Bool) (c : ℕ) (hd : 0 ≤ d)
    (x : InversePairs K P src dst m ⌊d⌋₊) :
    AmbientPair (model K P src dst m c label false) (model K P src dst m c label true) d :=
  ⟨scale K (n+2) x.val.1, scale K (n+2) x.val.2,
    scale_moves label false c hd x.property.1, scale_moves label true c hd x.property.2.1,
    (scale_inverse_iff K _).mpr ((mul_comm _ _).trans x.property.2.2),
    (scale_inverse_iff K _).mpr x.property.2.2⟩

theorem bijective_scalePair [NeZero P] (hl : Function.Injective label)
    (hd : 0 ≤ d) (hg : d < ((c+1 : ℕ) : ℝ)) :
    Function.Bijective (scalePair (K := K) (P := P) (src := src) (dst := dst)
      (m := m) label c hd) := by
  constructor
  · intro x y he
    exact Subtype.ext (Prod.ext
      (scale_injective K (n+2) (congrArg AmbientPair.F he))
      (scale_injective K (n+2) (congrArg AmbientPair.G he)))
  · intro w
    obtain ⟨F,hF,hf⟩ := moves_extract (b := false) hl hd hg w.hF
    obtain ⟨G,hG,hg'⟩ := moves_extract (b := true) hl hd hg w.hG
    have hi : F * G = 1 := by
      apply (scale_inverse_iff K (n+2)).mp
      rw [← hF,← hG]
      exact w.FG
    exact ⟨⟨(F,G),hf,hg',hi⟩,ambient_ext hF.symm hG.symm⟩

/-- This equivalence does not yet need the product-window bound on P. -/
def pairEquiv [NeZero P] (hl : Function.Injective label) (hd : 0 ≤ d) (hg : d < ((c+1 : ℕ) : ℝ)) :
    InversePairs K P src dst m ⌊d⌋₊ ≃
    Interleaving (model K P src dst m c label false) (model K P src dst m c label true) d :=
  (Equiv.ofBijective _ (bijective_scalePair hl hd hg)).trans
    (planeEquiv (fun a _ _ h => branch_mono a h) (fun a _ _ h => branch_mono a h)).symm

/-- All short interleavings, including noninteger shifts, over arbitrary fields. -/
def classification [Nonempty V] (hl : Function.Injective label) (hP : 4*c*m < P)
    (hd : 0 ≤ d) (hg : d < ((c+1 : ℕ) : ℝ)) :
    (Kˣ × {a : V → ℤ // Valid src dst (radius m ⌊d⌋₊) (Allowed m ⌊d⌋₊ 1) a}) ≃
    Interleaving (model K P src dst m c label false) (model K P src dst m c label true) d := by
  haveI : NeZero P := ⟨by omega⟩
  exact (oddEquiv src dst (floor_small hd hg) hP).trans (pairEquiv hl hd hg)

/-- Input to the graph colouring hardness reduction. -/
def feasible (K : Type u) [Field K] (P : ℕ) (src dst : E → V) (m c : ℕ)
    (label : V ⊕ E → Fin n → Bool) : Set ℝ :=
  {d | 0 ≤ d ∧ Nonempty (Interleaving
    (model K P src dst m c label false) (model K P src dst m c label true) d)}

theorem feasible_short_iff [NeZero P] (hl : Function.Injective label)
    (hd : 0 ≤ d) (hg : d < ((c+1 : ℕ) : ℝ)) :
    d ∈ feasible K P src dst m c label ↔ Pass K P src dst m ⌊d⌋₊ := by
  constructor
  · rintro ⟨_,⟨w⟩⟩
    let x := (pairEquiv hl hd hg).symm w
    exact ⟨x.val.1,x.val.2,x.property⟩
  · rintro ⟨F,G,hf,hg',hi⟩
    exact ⟨hd,⟨(pairEquiv hl hd hg) ⟨(F,G),hf,hg',hi⟩⟩⟩

theorem feasible_late (hg : (((c+1 : ℕ) : ℝ) : ℝ) ≤ d) :
    d ∈ feasible K P src dst m c label :=
  ⟨(Nat.cast_nonneg _).trans hg,⟨lateInterleaving (c+1) hg _ _⟩⟩

end Exact

/-! ## Exact distance and promised gap -/

section Distances

variable {V : Type v} {E : Type w} {src dst : E → V} {P m n c s t : ℕ}
    {label : V ⊕ E → Fin n → Bool} {d : ℝ}

theorem HomTo.mono (h : HomTo src dst m s) (hst : s ≤ t) : HomTo src dst m t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun e => ?_⟩
  obtain ⟨z,hz,hp,he⟩ := hf e
  refine ⟨z,?_,hp,he⟩
  simp only [window,Set.mem_Icc] at hz ⊢
  omega

theorem HomTo.odd_budget (h : HomTo src dst m s) (hs : 1 ≤ s) :
    ∃ j ≤ s, Odd j ∧ HomTo src dst m j := by
  by_cases ho : Odd s
  · exact ⟨s,le_rfl,ho,h⟩
  rw [Nat.odd_iff] at ho
  obtain ⟨f,hf⟩ := h
  refine ⟨s-1,by omega,Nat.odd_iff.mpr (by omega),f,fun e => ?_⟩
  obtain ⟨z,hz,hp,he⟩ := hf e
  refine ⟨z,?_,hp,he⟩
  simp only [window,Set.mem_Icc] at hz ⊢
  omega

def candidates (src dst : E → V) (m c : ℕ) : Set ℕ :=
  {j | j = c+1 ∨ (Odd j ∧ j ≤ c ∧ HomTo src dst m j)}

theorem candidates_nonempty (src dst : E → V) (m c : ℕ) :
    (candidates src dst m c).Nonempty := ⟨c+1,Or.inl rfl⟩

variable [Nonempty V] [Nonempty E] (K : Type u) [Field K]

theorem feasible_iff (hl : Function.Injective label) (hm : Odd m) (hP : 4*c*m < P) :
    d ∈ feasible K P src dst m c label ↔
    ∃ j ∈ candidates src dst m c, (j : ℝ) ≤ d := by
  haveI : NeZero P := ⟨by omega⟩
  constructor
  · intro h
    have hd := h.1
    by_cases hg : (↑(c+1 : ℕ) : ℝ) ≤ d
    · exact ⟨c+1,Or.inl rfl,hg⟩
    have hg' := lt_of_not_ge hg
    have hp := (feasible_short_iff hl hd hg').mp h
    have hs : 1 ≤ ⌊d⌋₊ := by
      by_contra hn
      rw [show ⌊d⌋₊ = 0 by omega] at hp
      exact pass_zero_impossible K hp
    have hc := floor_small hd hg'
    have he := (pass_iff_hom K hm hs hc hP).mp hp
    obtain ⟨j,hj,hjo,hgj⟩ := he.odd_budget hs
    exact ⟨j,Or.inr ⟨hjo,hj.trans hc,hgj⟩,(Nat.cast_le.mpr hj).trans (Nat.floor_le hd)⟩
  · rintro ⟨j,hj,hjd⟩
    have hd := (Nat.cast_nonneg j).trans hjd
    by_cases hg : (↑(c+1 : ℕ) : ℝ) ≤ d
    · exact feasible_late hg
    have hg' := lt_of_not_ge hg
    rcases hj with h|⟨ho,_,hh⟩
    · exact False.elim (hg (h ▸ hjd))
    have hs : j ≤ ⌊d⌋₊ := Nat.le_floor hjd
    have hp : 1 ≤ ⌊d⌋₊ := by rw [Nat.odd_iff] at ho; omega
    exact (feasible_short_iff hl hd hg').mpr
      ((pass_iff_hom K hm hp (floor_small hd hg') hP).mpr (hh.mono hs))

theorem least_shift (hl : Function.Injective label) (hm : Odd m) (hP : 4*c*m < P) :
    IsLeast (feasible K P src dst m c label) (↑(sInf (candidates src dst m c)) : ℝ) := by
  constructor
  · exact (feasible_iff K hl hm hP).mpr
      ⟨_,Nat.sInf_mem (candidates_nonempty src dst m c),le_rfl⟩
  · intro d hd
    obtain ⟨j,hj,hjd⟩ := (feasible_iff K hl hm hP).mp hd
    exact (Nat.cast_le.mpr (Nat.sInf_le hj)).trans hjd

/-- Ordinary real infimum. The finite upper bound is provided by the full region. -/
def distance (P : ℕ) (src dst : E → V) (m c : ℕ) (label : V ⊕ E → Fin n → Bool) : ℝ :=
  sInf (feasible K P src dst m c label)

theorem distance_formula (hl : Function.Injective label) (hm : Odd m) (hP : 4*c*m < P) :
    distance K P src dst m c label = ↑(sInf (candidates src dst m c)) :=
  (least_shift K hl hm hP).csInf_eq

/-- Exact promise gap for the explicit real bifiltrations. External complexity
of the promise colouring problem is independent of this mathematical implication. -/
theorem real_gap (hl : Function.Injective label) (hc : Odd c) (hP : 4*c*(3*c) < P) :
    (CycleColouring src dst (3*c) → distance K P src dst (3*c) c label = 1) ∧
    (¬ ThreeColouring src dst → distance K P src dst (3*c) c label = (c:ℝ)+1) := by
  have hc' := Nat.odd_iff.mp hc
  have hm : Odd (3*c) := Nat.odd_iff.mpr (by omega)
  have hp := Nat.sInf_mem (candidates_nonempty src dst (3*c) c)
  rw [distance_formula K hl hm hP]
  constructor
  · intro h
    have h1 : 1 ∈ candidates src dst (3*c) c :=
      Or.inr ⟨by exact Nat.odd_iff.mpr rfl,by omega,hom_one_iff.mpr h⟩
    have hl' := Nat.sInf_le h1
    have he : sInf (candidates src dst (3*c) c) = 1 := by
      rcases hp with hx|⟨ho,_,_⟩
      · omega
      · rw [Nat.odd_iff] at ho
        omega
    rw [he,Nat.cast_one]
  · intro h
    rcases hp with hx|⟨_,hs,hh⟩
    · rw [hx,Nat.cast_add,Nat.cast_one]
    · exact False.elim (h (hom_three_colour hc hs hh))

end Distances

/-! ## Rigidity of unshifted morphisms -/

section Bricks

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool} {b u : Bool}

/-- Initial-value test for an endomorphism. -/
theorem read_same {F : Blocks K V E P}
    (h : ∀ x, Moving src dst m 0 b x → Moving src dst m 0 b (scale K (n+2) F x)) :
    W src dst m 0 0 F := by
  cases b
  · let x : Space K V E P n := (Pi.single (colA n) 1,0)
    have hx : Moving src dst m 0 false x := by
      refine ⟨rfl,?_,?_,?_⟩
      · simp only [x,Pi.single_eq_same]
        exact W.one
      · simp only [x,Pi.single_eq_of_ne (Ne.symm (distinct_cols n))]
        exact W.zero
      · intro r ha _
        exact Pi.single_eq_of_ne ha _
    have hm := (h x hx).a
    change W src dst m 0 0 (F * x.1 (colA n)) at hm
    simpa only [x,Pi.single_eq_same,mul_one] using hm
  · let x : Space K V E P n := (Pi.single (colB n) 1,0)
    have hx : Moving src dst m 0 true x := by
      refine ⟨rfl,?_,?_,?_⟩
      · simp only [x,Pi.single_eq_of_ne (distinct_cols n)]
        exact W.zero
      · simp only [x,Pi.single_eq_same]
        exact W.one
      · intro r _ hc
        exact Pi.single_eq_of_ne hc _
    have hm := (h x hx).c
    change W src dst m 0 0 (F * x.1 (colB n)) at hm
    simpa only [x,Pi.single_eq_same,mul_one] using hm

theorem scalar_packet (k : K) :
    packet P src dst k 0 = k • (1 : Blocks K V E P) := by
  apply Prod.ext
  · funext v
    change single (reduce P 0) k = k • (1 : AddMonoidAlgebra K (ZMod P))
    rw [map_zero,one_def,smul_single,smul_eq_mul,mul_one]
  · funext e
    change single (reduce₂ P 0) k = k • (1 : AddMonoidAlgebra K (ZMod P × ZMod P))
    rw [map_zero,one_def,smul_single,smul_eq_mul,mul_one]

theorem scale_scalar (k : K) (x : Space K V E P n) :
    scale K (n+2) (k • (1 : Blocks K V E P)) x = k • x := by
  change (k • (1 : Space K V E P n)) * x = k • x
  rw [smul_mul_assoc,one_mul]

theorem model_top (K : Type u) [Field K] (P : ℕ) (src dst : E → V) (m c : ℕ)
    (label : V ⊕ E → Fin n → Bool) (b : Bool) :
    model K P src dst m c label b (shift (c+1 : ℕ) (anchor (c+1) .first)) = ⊤ :=
  plane_full _ (.inr ⟨_,le_rfl⟩)

theorem zero_comparison [NeZero P] [Nonempty E] (hl : Function.Injective label)
    (f : Comparison (model K P src dst m c label b) (model K P src dst m c label (!b)) 0)
    (p : Point) (x : model K P src dst m c label b p) : (f.app p x).val = 0 := by
  have ht := model_top K P src dst m c label b
  have hm := terminal_moves model_mono f ht
  obtain ⟨F,hF,hf⟩ := moves_extract (b := b) hl le_rfl (by exact_mod_cast Nat.succ_pos c) hm
  rw [Nat.floor_zero,odd_zero_iff] at hf
  rw [← terminal_action model_mono f ht,hF,hf]
  change (0 : Space K V E P n) * x.val = 0
  exact zero_mul _

theorem scalar_endomorphism [NeZero P] (hl : Function.Injective label)
    (f : Comparison (model K P src dst m c label b) (model K P src dst m c label b) 0) :
    ∃ k : K, ∀ p x, (f.app p x).val = k • x.val := by
  have ht := model_top K P src dst m c label b
  let G := terminal f ht
  have hs (a : Arm) (x : Space K V E P n) :
      x ∈ branch K P src dst m label b a 0 → G x ∈ branch K P src dst m label b a 0 := by
    have he := terminal_moves model_mono f ht (anchor (c+1) a) x
    rw [shift_zero] at he
    unfold model at he
    rw [plane_start _ (Nat.succ_pos c)] at he
    exact he
  have hk : Keeps (generators K P label) G :=
    ⟨fun x => hs .first (x,0) rfl,fun x => hs .second (0,x) rfl,
      fun x => Eq.symm (hs .diag (x,x) rfl),fun x => hs .above (x,up x) rfl,
      fun x => hs .below (x,horn (generators K P label) x) rfl⟩
  obtain ⟨F,hF,_⟩ := (five_markers_iff hl G).mp hk
  have hm : W src dst m 0 0 F := by
    apply read_same (b := b) (n := n)
    rw [← hF]
    exact hs .flip
  obtain ⟨k,hk'⟩ := even_zero_iff.mp hm
  refine ⟨k,fun p x => ?_⟩
  rw [← terminal_action model_mono f ht]
  change G x.val = _
  rw [hF,hk',scalar_packet,scale_scalar]

end Bricks

/-! ## Local identification on every chain -/

section Swap

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool} {b : Bool}
    {p q : Point}

def flipSlot (n : ℕ) := Equiv.swap (colA n) (colB n)

def swapSpace (K : Type u) [Field K] (V : Type v) (E : Type w) (P n : ℕ) :
    Space K V E P n ≃ₗ[K] Space K V E P n where
  toFun x := (fun i => x.1 (flipSlot n i),x.2)
  invFun x := (fun i => x.1 (flipSlot n i),x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by simp [flipSlot]
  right_inv x := by simp [flipSlot]

theorem Moving.swap {x : Space K V E P n} {i : ℕ} (hx : Moving src dst m i b x) :
    Moving src dst m i (!b) (swapSpace K V E P n x) := by
  refine ⟨hx.last,?_,?_,?_⟩
  · change W src dst m i (!b).toNat (x.1 (Equiv.swap (colA n) (colB n) (colA n)))
    rw [Equiv.swap_apply_left]
    exact hx.c
  · change W src dst m i (!(!b)).toNat (x.1 (Equiv.swap (colA n) (colB n) (colB n)))
    rw [Equiv.swap_apply_right,Bool.not_not]
    exact hx.a
  · intro r hr hs
    change x.1 (Equiv.swap (colA n) (colB n) r) = 0
    rw [Equiv.swap_apply_of_ne_of_ne hr hs]
    exact hx.other r hr hs

/-- The moving arm is the only place at which the two diagram values can differ. -/
def Changing (c : ℕ) (p : Point) : Prop :=
  ¬ Full (c+1) p ∧ anchor (c+1) .flip ≤ p

/-- The four fixed markers that may obstruct the slot permutation. -/
def Obstruction (c : ℕ) (p : Point) : Prop :=
  ¬ Full (c+1) p ∧ ∃ a : Arm, a ≠ .flip ∧ a ≠ .first ∧ anchor (c+1) a ≤ p

theorem model_unchanged (h : ¬ Changing c p) :
    model K P src dst m c label false p = model K P src dst m c label true p := by
  unfold model
  by_cases hf : Full (c+1) p
  · rw [plane_full _ hf,plane_full _ hf]
  by_cases ha : ∃ a, anchor (c+1) a ≤ p
  · obtain ⟨a,ha⟩ := ha
    rw [plane_proper _ hf ha,plane_proper _ hf ha]
    cases a
    all_goals try rfl
    exact False.elim (h ⟨hf,ha⟩)
  · rw [plane_empty _ hf ha,plane_empty _ hf ha]

theorem swap_safe (h : ¬ Obstruction c p) {x : Space K V E P n}
    (hx : x ∈ model K P src dst m c label b p) :
    swapSpace K V E P n x ∈ model K P src dst m c label (!b) p := by
  unfold model at *
  by_cases hf : Full (c+1) p
  · rw [plane_full _ hf]
    exact Submodule.mem_top
  by_cases ha : ∃ a, anchor (c+1) a ≤ p
  · obtain ⟨a,ha⟩ := ha
    rw [plane_proper _ hf ha] at hx ⊢
    by_cases hu : a = .flip
    · subst a
      exact Moving.swap hx
    by_cases hv : a = .first
    · subst a
      exact hx
    exact False.elim (h ⟨hf,a,hu,hv,ha⟩)
  · rw [plane_empty _ hf ha,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

theorem swap_safe_iff (h : ¬ Obstruction c p) (x : Space K V E P n) :
    x ∈ model K P src dst m c label false p ↔
    swapSpace K V E P n x ∈ model K P src dst m c label true p := by
  refine ⟨swap_safe h,?_⟩
  intro hx
  exact (swapSpace K V E P n).symm_apply_apply x ▸ swap_safe h hx

theorem change_obstruction_incomparable (hp : Changing c p) (hq : Obstruction c q) :
    ¬ (p ≤ q ∨ q ≤ p) := by
  obtain ⟨hp',hp⟩ := hp
  obtain ⟨hq',a,ha,_,hq⟩ := hq
  rintro (h|h)
  · exact hq' (.inl ⟨a,.flip,ha,hq,hp.trans h⟩)
  · exact hp' (.inl ⟨a,.flip,ha,hq.trans h,hp⟩)

/-- A single ambient linear equivalence works simultaneously over any prescribed chain. -/
theorem chain_identification (S : Set Point)
    (hs : ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p) :
    ∃ f : Space K V E P n ≃ₗ[K] Space K V E P n,
      ∀ p ∈ S, ∀ x, x ∈ model K P src dst m c label false p ↔
        f x ∈ model K P src dst m c label true p := by
  by_cases h : ∃ p ∈ S, Changing c p
  · obtain ⟨p,hp,hc⟩ := h
    exact ⟨swapSpace K V E P n,fun q hq =>
      swap_safe_iff (fun h' => change_obstruction_incomparable hc h' (hs p hp q hq))⟩
  · refine ⟨LinearEquiv.refl K _,fun p hp x => ?_⟩
    rw [model_unchanged (fun h' => h ⟨p,hp,h'⟩)]
    rfl

end Swap

/-! ## All intersections of fibres have equal dimensions -/

section Intersection

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c i : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool} {b : Bool}
    {p q : Point}

theorem colA_ne_zero (n : ℕ) : colA n ≠ 0 := by simp [colA]
theorem colB_ne_zero (n : ℕ) : colB n ≠ 0 := by simp [colB,Fin.ext_iff]

theorem Moving.vanish {x : Space K V E P n} (h : Moving src dst m i b x)
    (ha : x.1 (colA n) = 0) (hc : x.1 (colB n) = 0) : x = 0 := by
  refine Prod.ext (funext fun j => ?_) h.last
  by_cases hu : j = colA n
  · subst j
    exact ha
  by_cases hv : j = colB n
  · subst j
    exact hc
  exact h.other _ hu hv

theorem Moving.up_zero (hn : 0 < n) {x : Space K V E P n} (h : Moving src dst m i b x)
    (hx : up x.1 = 0) : x = 0 := by
  have he (r : Fin (n+2)) : x.1 r.castSucc = 0 := by
    simpa [up] using congrFun hx r.succ
  exact h.vanish (he ⟨1,by omega⟩) (he ⟨2,by omega⟩)

theorem Moving.horn_zero {x : Space K V E P n} (h : Moving src dst m i b x)
    (hx : horn (generators K P label) x.1 = 0) : x = 0 := by
  have he := horn_kernel _ (by simp [generators]) _ hx
  apply h.vanish
  · rw [he,Pi.single_eq_of_ne (colA_ne_zero n)]
  · rw [he,Pi.single_eq_of_ne (colB_ne_zero n)]

theorem disjoint_moving (hn : 0 < n) (hp : Changing c p) (hq : Obstruction c q)
    {x : Space K V E P n}
    (hx : x ∈ model K P src dst m c label b p)
    (hy : x ∈ model K P src dst m c label b q) : x = 0 := by
  obtain ⟨hp',hp⟩ := hp
  obtain ⟨hq',a,ha,hb,hq⟩ := hq
  unfold model at hx hy
  rw [plane_proper _ hp' hp] at hx
  rw [plane_proper _ hq' hq] at hy
  change Moving src dst m _ b x at hx
  cases a with
  | first => exact False.elim (hb rfl)
  | second => exact Prod.ext hy hx.last
  | diag =>
    change x.2 = x.1 at hy
    exact Prod.ext (hy.symm.trans hx.last) hx.last
  | above =>
    change x.2 = up x.1 at hy
    exact hx.up_zero hn (hy.symm.trans hx.last)
  | below =>
    change x.2 = horn (generators K P label) x.1 at hy
    exact hx.horn_zero (hy.symm.trans hx.last)
  | flip => exact False.elim (ha rfl)

theorem positive_slots [Nonempty V] [Nonempty E] (hl : Function.Injective label) : 0 < n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨e⟩ := ‹Nonempty E›
  by_contra hn
  apply Sum.inl_ne_inr (a := v) (b := e)
  apply hl
  funext i
  exact False.elim (hn (Nat.zero_lt_of_lt i.isLt))

/-- The intersection-identifying map can depend on the queried subset. -/
theorem intersection_identification (hn : 0 < n) (S : Set Point) :
    ∃ f : Space K V E P n ≃ₗ[K] Space K V E P n,
      ∀ x, (∀ p ∈ S, x ∈ model K P src dst m c label false p) ↔
           (∀ p ∈ S, f x ∈ model K P src dst m c label true p) := by
  by_cases h : ∃ p ∈ S, Changing c p
  · obtain ⟨p,hp,hc⟩ := h
    by_cases h' : ∃ q ∈ S, Obstruction c q
    · obtain ⟨q,hq,ho⟩ := h'
      refine ⟨LinearEquiv.refl K _,fun x => ?_⟩
      change (∀ t ∈ S, x ∈ model K P src dst m c label false t) ↔
             (∀ t ∈ S, x ∈ model K P src dst m c label true t)
      constructor
      · intro hx t _
        rw [disjoint_moving hn hc ho (hx p hp) (hx q hq)]
        exact Submodule.zero_mem _
      · intro hx t _
        rw [disjoint_moving hn hc ho (hx p hp) (hx q hq)]
        exact Submodule.zero_mem _
    · refine ⟨swapSpace K V E P n,fun x => ?_⟩
      have hs (t : Point) (ht : t ∈ S) : ¬ Obstruction c t := fun he => h' ⟨t,ht,he⟩
      exact ⟨fun hx t ht => (swap_safe_iff (hs t ht) x).mp (hx t ht),
        fun hx t ht => (swap_safe_iff (hs t ht) x).mpr (hx t ht)⟩
  · refine ⟨LinearEquiv.refl K _,fun x => ?_⟩
    have hs (t : Point) (ht : t ∈ S) :
        model K P src dst m c label false t = model K P src dst m c label true t :=
      model_unchanged (fun he => h ⟨t,ht,he⟩)
    exact ⟨fun hx t ht => (hs t ht) ▸ hx t ht,fun hx t ht => (hs t ht).symm ▸ hx t ht⟩

def common {A : Type*} [AddCommGroup A] [Module K A] (M : Bifiltration K A) (S : Set Point) :
    Submodule K A := ⨅ p ∈ S, M p

theorem mem_common {A : Type*} [AddCommGroup A] [Module K A] {M : Bifiltration K A}
    {S : Set Point} {x : A} : x ∈ common M S ↔ ∀ p ∈ S, x ∈ M p := by
  simp only [common,Submodule.mem_iInf]

theorem intersection_equiv (hn : 0 < n) (S : Set Point) :
    Nonempty (common (model K P src dst m c label false) S ≃ₗ[K]
      common (model K P src dst m c label true) S) := by
  obtain ⟨f,hf⟩ := intersection_identification (K := K) (P := P)
    (src := src) (dst := dst) (m := m) (c := c) (label := label) hn S
  refine ⟨f.ofSubmodules _ _ ?_⟩
  ext x
  rw [Submodule.mem_map,mem_common]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (hf a).mp (mem_common.mp ha)
  · intro hx
    obtain ⟨a,rfl⟩ := f.surjective x
    exact ⟨a,mem_common.mpr ((hf a).mpr hx),rfl⟩

theorem intersection_finrank [Nonempty V] [Nonempty E] (hl : Function.Injective label)
    (S : Set Point) :
    Module.finrank K (common (model K P src dst m c label false) S) =
    Module.finrank K (common (model K P src dst m c label true) S) := by
  obtain ⟨e⟩ := intersection_equiv (K := K) (P := P)
    (src := src) (dst := dst) (m := m) (c := c) (label := label) (positive_slots hl) S
  exact e.finrank_eq

end Intersection

/-! ## Concrete limits, colimits and generalized ranks -/

section Limits

open scoped Classical
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]

/-- Zigzag connectivity in the inherited order, with no finiteness assumption. -/
def Linked (S : Set Point) : Prop :=
  ∀ p q : S, Relation.ReflTransGen (fun x y : S => x ≤ y ∨ y ≤ x) p q

/-- A concrete inverse limit of an inclusion diagram. -/
def sections (M : Bifiltration K A) (S : Set Point) :
    Submodule K (∀ p : S, M p.val) where
  carrier := {x | ∀ p q : S, p ≤ q → (x p).val = (x q).val}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy p q h
    exact congrArg₂ (· + ·) (hx p q h) (hy p q h)
  smul_mem' := by
    intro k x hx p q h
    exact congrArg (k • ·) (hx p q h)

abbrev Total (M : Bifiltration K A) (S : Set Point) :=
  DirectSum S (fun p : S => ↥(M p.val))

def place (M : Bifiltration K A) (S : Set Point) (p : S) :
    M p.val →ₗ[K] Total M S := DirectSum.lof K S (fun i : S => ↥(M i.val)) p

/-- Identify equal vectors transported along each comparable pair of the index set. -/
def relations (M : Bifiltration K A) (S : Set Point) : Submodule K (Total M S) :=
  Submodule.span K {z | ∃ p q : S, p ≤ q ∧ ∃ (x : M p.val) (y : M q.val),
    x.val = y.val ∧ z = place M S p x - place M S q y}

/-- The colimit is the quotient of the direct sum by the image of the relations. -/
abbrev Colim (M : Bifiltration K A) (S : Set Point) := Total M S ⧸ relations M S

def totalToAmbient (M : Bifiltration K A) (S : Set Point) : Total M S →ₗ[K] A :=
  DirectSum.toModule K S A (fun p : S => (M p.val).subtype)

theorem total_place (M : Bifiltration K A) (S : Set Point) (p : S) (x : M p.val) :
    totalToAmbient M S (place M S p x) = x.val := by
  unfold totalToAmbient place
  rw [DirectSum.toModule_lof]
  rfl

def colimToAmbient (M : Bifiltration K A) (S : Set Point) : Colim M S →ₗ[K] A :=
  (relations M S).liftQ (totalToAmbient M S) (by
    apply Submodule.span_le.mpr
    rintro z ⟨p,q,_,x,y,he,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,total_place,total_place,he,sub_self])

def compare (M : Bifiltration K A) (S : Set Point) (p : S) :
    sections M S →ₗ[K] Colim M S :=
  (relations M S).mkQ.comp ((place M S p).comp ((LinearMap.proj p).comp (sections M S).subtype))

theorem compare_ambient (M : Bifiltration K A) (S : Set Point) (p : S) (x : sections M S) :
    colimToAmbient M S (compare M S p x) = (x.val p).val := by
  unfold colimToAmbient compare
  simp only [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.liftQ_apply,total_place]
  rfl

variable {M : Bifiltration K A} {S : Set Point}

theorem section_constant (hS : Linked S) (x : sections M S) (p q : S) :
    (x.val p).val = (x.val q).val := by
  induction hS p q with
  | refl => rfl
  | @tail q r _ h ih =>
    rcases h with h|h
    · exact ih.trans (x.property q r h)
    · exact ih.trans (x.property r q h).symm

theorem compare_le (M : Bifiltration K A) {p q : S} (h : p ≤ q) :
    compare M S p = compare M S q := by
  apply LinearMap.ext
  intro x
  change (relations M S).mkQ (place M S p (x.val p)) =
    (relations M S).mkQ (place M S q (x.val q))
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨p,q,h,_,_,x.property p q h,rfl⟩

theorem compare_independent (M : Bifiltration K A) (hS : Linked S) (p q : S) :
    compare M S p = compare M S q := by
  induction hS p q with
  | refl => rfl
  | tail _ h ih =>
    rcases h with h|h
    · exact ih.trans (compare_le M h)
    · exact ih.trans (compare_le M h).symm

def sectionEquiv (M : Bifiltration K A) (hS : Linked S) (p : S) :
    sections M S ≃ₗ[K] common M S where
  toFun x := ⟨(x.val p).val, mem_common.mpr (fun q hq => by
    rw [section_constant hS x p ⟨q,hq⟩]
    exact (x.val ⟨q,hq⟩).property)⟩
  invFun y := ⟨(fun q => ⟨y.val,mem_common.mp y.property q q.property⟩),fun _ _ _ => rfl⟩
  left_inv x := Subtype.ext (funext fun q => Subtype.ext (section_constant hS x p q))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compare_injective (M : Bifiltration K A) (hS : Linked S) (p : S) :
    Function.Injective (compare M S p) := by
  intro x y h
  apply (sectionEquiv M hS p).injective
  apply Subtype.ext
  exact (compare_ambient M S p x).symm.trans
    ((congrArg (colimToAmbient M S) h).trans (compare_ambient M S p y))

/-- The standard generalized rank of a connected inclusion diagram. -/
def generalizedRank (M : Bifiltration K A) (S : Set Point) (p : S) : ℕ :=
  Module.finrank K (LinearMap.range (compare M S p))

theorem generalizedRank_eq (M : Bifiltration K A) (hS : Linked S) (p : S) :
    generalizedRank M S p = Module.finrank K (common M S) :=
  (LinearEquiv.ofInjective _ (compare_injective M hS p)).finrank_eq.symm.trans
    (sectionEquiv M hS p).finrank_eq

end Limits

section EqualRanks

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool}

theorem equal_generalized_ranks [Nonempty V] [Nonempty E] (hl : Function.Injective label)
    (S : Set Point) (hS : Linked S) (p : S) :
    generalizedRank (model K P src dst m c label false) S p =
    generalizedRank (model K P src dst m c label true) S p := by
  rw [generalizedRank_eq _ hS,generalizedRank_eq _ hS,intersection_finrank hl]

end EqualRanks

/-! ## Finiteness, dimensions and the common critical grid -/

section Finite

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool} {b : Bool}

theorem labels_exist (V : Type v) (E : Type w) [Fintype V] [Fintype E] :
    ∃ label : V ⊕ E → Fin (Nat.clog 2 (Fintype.card V + Fintype.card E)) → Bool,
      Function.Injective label := by
  have hle : Fintype.card (V ⊕ E) ≤
      Fintype.card (Fin (Nat.clog 2 (Fintype.card V + Fintype.card E)) → Bool) := by
    rw [Fintype.card_sum,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨f,f.injective⟩

theorem ring_dim (K : Type u) [Field K] (T : Type*) [Fintype T] :
    Module.finrank K (AddMonoidAlgebra K T) = Fintype.card T :=
  (AddMonoidAlgebra.coeffLinearEquiv K).finrank_eq.trans (Module.finrank_finsupp_self K)

theorem ring_finite (K : Type u) [Field K] (T : Type*) [Fintype T] :
    FiniteDimensional K (AddMonoidAlgebra K T) :=
  FiniteDimensional.of_injective (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
    (AddMonoidAlgebra.coeffLinearEquiv K).injective

theorem space_finite (K : Type u) [Field K] (V : Type v) (E : Type w)
    [Fintype V] [Fintype E] (P n : ℕ) [NeZero P] :
    FiniteDimensional K (Space K V E P n) := by
  haveI := ring_finite K (ZMod P)
  haveI := ring_finite K (ZMod P × ZMod P)
  unfold Space Ambient Slots Blocks
  infer_instance

theorem pfd [Fintype V] [Fintype E] [NeZero P] (p : Point) :
    FiniteDimensional K (model K P src dst m c label b p) := by
  haveI := space_finite K V E P n
  infer_instance

theorem space_dim (K : Type u) [Field K] (V : Type v) (E : Type w)
    [Fintype V] [Fintype E] (P n : ℕ) [NeZero P] :
    Module.finrank K (Space K V E P n) =
    2 * (n+3) * (Fintype.card V * P + Fintype.card E * (P*P)) := by
  haveI := ring_finite K (ZMod P)
  haveI := ring_finite K (ZMod P × ZMod P)
  unfold Space Ambient Slots Blocks
  simp only [Module.finrank_prod,Module.finrank_pi_fintype,ring_dim,
    Fintype.card_prod,ZMod.card,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  rw [← two_mul,← mul_assoc]

end Finite

section Grid

variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {p q : Point} {g : ℕ} {a : Arm}

/-- A fixed coordinate grid: six anchors and g+1 offsets in each coordinate. -/
def SameCell (g : ℕ) (p q : Point) : Prop :=
  ∀ a i, i ≤ g →
    ((anchor g a).1 + (i:ℝ) ≤ p.1 ↔ (anchor g a).1 + (i:ℝ) ≤ q.1) ∧
    ((anchor g a).2 + (i:ℝ) ≤ p.2 ↔ (anchor g a).2 + (i:ℝ) ≤ q.2)

theorem SameCell.symm (h : SameCell g p q) : SameCell g q p :=
  fun a i hi => ⟨(h a i hi).1.symm,(h a i hi).2.symm⟩

theorem SameCell.shifted (h : SameCell g p q) (a : Arm) (i : ℕ) (hi : i ≤ g) :
    shift i (anchor g a) ≤ p ↔ shift i (anchor g a) ≤ q :=
  and_congr (h a i hi).1 (h a i hi).2

theorem SameCell.base (h : SameCell g p q) (a : Arm) :
    anchor g a ≤ p ↔ anchor g a ≤ q := by
  simpa only [Nat.cast_zero,shift_zero] using h.shifted a 0 (Nat.zero_le g)

theorem SameCell.full (h : SameCell g p q) (hf : Full g p) : Full g q := by
  rcases hf with ⟨i,j,hij,hi,hj⟩|⟨i,hi⟩
  · exact .inl ⟨i,j,hij,(h.base i).mp hi,(h.base j).mp hj⟩
  · exact .inr ⟨i,(h.shifted i _ le_rfl).mp hi⟩

theorem shifted_iff_elapsed (d : ℝ) :
    shift d (anchor g a) ≤ p ↔ d ≤ elapsed g p a := by
  rw [elapsed,le_min_iff]
  change ((anchor g a).1 + d ≤ p.1 ∧ (anchor g a).2 + d ≤ p.2) ↔ _
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem SameCell.floor_le (h : SameCell g p q) (hf : ¬Full g p) (ha : anchor g a ≤ p) :
    ⌊elapsed g p a⌋₊ ≤ ⌊elapsed g q a⌋₊ := by
  have he : elapsed g p a < g := lt_of_not_ge (fun h' =>
    hf (.inr ⟨a,(shifted_iff_elapsed _).mpr h'⟩))
  have hi := Nat.floor_le_of_le he.le
  apply Nat.le_floor
  rw [← shifted_iff_elapsed]
  exact (h.shifted _ _ hi).mp ((shifted_iff_elapsed _).mpr (Nat.floor_le (elapsed_nonneg ha)))

theorem plane_fixed_grid (B : Plan K A) (h : SameCell g p q) :
    plane g B p = plane g B q := by
  by_cases hf : Full g p
  · rw [plane_full _ hf,plane_full _ (h.full hf)]
  have hf' : ¬Full g q := fun he => hf (h.symm.full he)
  by_cases ha : ∃ a, anchor g a ≤ p
  · obtain ⟨i,hi⟩ := ha
    have hj := (h.base i).mp hi
    rw [plane_proper _ hf hi,plane_proper _ hf' hj]
    rw [le_antisymm (h.floor_le hf hi) (h.symm.floor_le hf' hj)]
  · have hb : ¬ ∃ a, anchor g a ≤ q := fun ⟨i,hi⟩ => ha ⟨i,(h.base i).mpr hi⟩
    rw [plane_empty _ hf ha,plane_empty _ hf' hb]

end Grid

/-! ## Betti numbers from the concrete two-variable Koszul differentials -/

section Betti

variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {X Y Z T : Submodule K A}

/-- The first differential sends (y,z) to y-z. -/
def dOne (hy : Y ≤ X) (hz : Z ≤ X) : (Y × Z) →ₗ[K] X :=
  (Submodule.inclusion hy).coprod (-(Submodule.inclusion hz))

/-- The second differential lands in the kernel of dOne. -/
def dTwo (hy : Y ≤ X) (hz : Z ≤ X) (hty : T ≤ Y) (htz : T ≤ Z) :
    T →ₗ[K] LinearMap.ker (dOne hy hz) :=
  ((Submodule.inclusion hty).prod (Submodule.inclusion htz)).codRestrict _ (by
    intro t
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change t.val + -t.val = 0
    exact add_neg_cancel _)

theorem dTwo_injective (hy : Y ≤ X) (hz : Z ≤ X) (hty : T ≤ Y) (htz : T ≤ Z) :
    Function.Injective (dTwo hy hz hty htz) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : LinearMap.ker (dOne hy hz) => z.val.1.val) h)

theorem dOne_equal (hy : Y ≤ X) (hz : Z ≤ X) (x : LinearMap.ker (dOne hy hz)) :
    x.val.1.val = x.val.2.val := by
  have he := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  change x.val.1.val + -x.val.2.val = 0 at he
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

def dOneEquiv (hy : Y ≤ X) (hz : Z ≤ X) :
    LinearMap.ker (dOne hy hz) ≃ₗ[K] ↥(Y ⊓ Z : Submodule K A) where
  toFun x := ⟨x.val.1.val,x.val.1.property, by
    rw [dOne_equal hy hz x]
    exact x.val.2.property⟩
  invFun x := ⟨(⟨x.val,x.property.1⟩,⟨x.val,x.property.2⟩),by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change x.val + -x.val = 0
    exact add_neg_cancel _⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Subtype.ext (dOne_equal hy hz x)))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Homology dimensions in degrees 0, 1, 2. -/
def koszul (hy : Y ≤ X) (hz : Z ≤ X) (hty : T ≤ Y) (htz : T ≤ Z) : ℕ × ℕ × ℕ :=
  (Module.finrank K (X ⧸ LinearMap.range (dOne hy hz)),
   Module.finrank K (LinearMap.ker (dOne hy hz) ⧸ LinearMap.range (dTwo hy hz hty htz)),
   Module.finrank K (LinearMap.ker (dTwo hy hz hty htz)))

theorem koszul_formula [FiniteDimensional K A]
    (hy : Y ≤ X) (hz : Z ≤ X) (hty : T ≤ Y) (htz : T ≤ Z) :
    koszul hy hz hty htz =
      (Module.finrank K X + Module.finrank K (Y ⊓ Z : Submodule K A) -
        (Module.finrank K Y + Module.finrank K Z),
       Module.finrank K (Y ⊓ Z : Submodule K A) - Module.finrank K T,0) := by
  have h0 := (LinearMap.range (dOne hy hz)).finrank_quotient_add_finrank
  have h1 := (LinearMap.range (dTwo hy hz hty htz)).finrank_quotient_add_finrank
  have h2 := (dOne hy hz).finrank_range_add_finrank_ker
  have h3 := (dOneEquiv hy hz).finrank_eq
  have h4 := LinearMap.finrank_range_of_inj (dTwo_injective hy hz hty htz)
  rw [Module.finrank_prod] at h2
  unfold koszul
  apply Prod.ext
  · change Module.finrank K (X ⧸ LinearMap.range (dOne hy hz)) = _
    simp only
    omega
  · apply Prod.ext
    · simp only
      omega
    · simp only
      have h5 := (dTwo hy hz hty htz).finrank_range_add_finrank_ker
      omega

theorem common_one (M : Bifiltration K A) (p : Point) : common M {p} = M p := by
  ext x
  simp [mem_common]

theorem common_two (M : Bifiltration K A) (p q : Point) :
    common M {p,q} = M p ⊓ M q := by
  ext x
  simp [mem_common]

end Betti

section EqualBetti

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool}

def modelBetti (K : Type u) [Field K] (P : ℕ) (src dst : E → V) (m c : ℕ)
    (label : V ⊕ E → Fin n → Bool) (b : Bool) {x y z t : Point}
    (hy : y ≤ x) (hz : z ≤ x) (hty : t ≤ y) (htz : t ≤ z) : ℕ × ℕ × ℕ :=
  let hm := model_mono (K := K) (P := P) (src := src) (dst := dst)
    (m := m) (c := c) (label := label) (b := b)
  koszul (hm hy) (hm hz) (hm hty) (hm htz)

/-- Every square agrees. In particular this applies at every grade of the
integer lattice, including points with zero neighbouring fibres. -/
theorem equal_betti (K : Type u) [Field K] (P m c : ℕ) (src dst : E → V)
    [Fintype V] [Fintype E] [Nonempty V] [Nonempty E] [NeZero P] (hl : Function.Injective label)
    {x y z t : Point} (hy : y ≤ x) (hz : z ≤ x) (hty : t ≤ y) (htz : t ≤ z) :
    modelBetti K P src dst m c label false hy hz hty htz =
    modelBetti K P src dst m c label true hy hz hty htz := by
  haveI := space_finite K V E P n
  have h₁ (p : Point) : Module.finrank K (model K P src dst m c label false p) =
      Module.finrank K (model K P src dst m c label true p) := by
    have he := intersection_finrank (K := K) (P := P) (src := src)
      (dst := dst) (m := m) (c := c) hl {p}
    rw [common_one,common_one] at he
    exact he
  have h₂ := intersection_finrank (K := K) (P := P) (src := src)
    (dst := dst) (m := m) (c := c) hl {y,z}
  rw [common_two,common_two] at h₂
  simp only [modelBetti,koszul_formula]
  rw [h₁ x,h₁ y,h₁ z,h₁ t,h₂]

end EqualBetti

/-! ## Exact multiplicity at shift one -/

section Counting

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P m n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool}

abbrev CycleMaps (src dst : E → V) (m : ℕ) :=
  {f : V → ZMod m // ∀ e, f (dst e) - f (src e) = 1 ∨ f (dst e) - f (src e) = -1}

def cycleEquiv (src dst : E → V) (hm : Odd m) :
    {a : V → ℤ // Valid src dst (radius m 1) (Allowed m 1 1) a} ≃ CycleMaps src dst m := by
  have ho := Nat.odd_iff.mp hm
  haveI : NeZero m := ⟨by omega⟩
  let f : {a : V → ℤ // Valid src dst (radius m 1) (Allowed m 1 1) a} → CycleMaps src dst m :=
    fun a => ⟨(fun v => (a.val v : ZMod m)),by
      intro e
      obtain ⟨d,hd,hp,he⟩ := a.property.steps e
      simp only [window,Set.mem_Icc] at hd
      rcases (by omega : d = 1 ∨ d = -1) with h|h
      · left
        simpa [h] using he.symm
      · right
        simpa [h] using he.symm⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    apply Subtype.ext
    funext v
    exact no_wrap (show 2*radius m 1 < m by simp only [radius,one_mul]; omega)
      (x.property.bounds v) (y.property.bounds v) (congrFun (congrArg Subtype.val he) v)
  · rintro ⟨g,hg⟩
    refine ⟨⟨fun v => (g v).valMinAbs,?_,?_⟩,?_⟩
    · intro v
      have h := (g v).natAbs_valMinAbs_le
      simp only [window,Set.mem_Icc,radius,one_mul]
      omega
    · intro e
      rcases hg e with h|h
      · refine ⟨1,by simp [window],by decide,?_⟩
        rw [Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,h,Int.cast_one]
      · refine ⟨-1,by simp [window],by decide,?_⟩
        rw [Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,h,Int.cast_neg,Int.cast_one]
    · exact Subtype.ext (funext fun v => ZMod.coe_valMinAbs (g v))

def multiplicityEquiv [Nonempty V] (hl : Function.Injective label) (hm : Odd m)
    (hc : 1 ≤ c) (hP : 4*c*m < P) :
    Interleaving (model K P src dst m c label false) (model K P src dst m c label true) 1 ≃
      Kˣ × CycleMaps src dst m := by
  let e := classification (K := K) (src := src) (dst := dst) hl hP
    (d := 1) zero_le_one (by exact_mod_cast Nat.lt_succ_of_le hc)
  have e' : Interleaving (model K P src dst m c label false)
      (model K P src dst m c label true) 1 ≃
      Kˣ × {a : V → ℤ // Valid src dst (radius m 1) (Allowed m 1 1) a} := by
    simpa only [Nat.floor_one] using e.symm
  exact e'.trans (Equiv.prodCongr (Equiv.refl _) (cycleEquiv src dst hm))

/-- The number is measured on the actual graph used to build the diagrams. -/
theorem one_interleaving_count [Nonempty V] (hl : Function.Injective label) (hm : Odd m)
    (hc : 1 ≤ c) (hP : 4*c*m < P) :
    Nat.card (Interleaving (model K P src dst m c label false)
      (model K P src dst m c label true) 1) =
    (Nat.card K - 1) * Nat.card (CycleMaps src dst m) := by
  rw [Nat.card_congr (multiplicityEquiv hl hm hc hP),Nat.card_prod,Nat.card_units]

end Counting

/-! ## Sharpness of the local four-radius hypothesis -/

section LocalBound

variable {K : Type u} [Field K] {V : Type v} {E : Type w}
    {P n m c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool} {d : ℝ}

/-- A smaller period than in the uniform construction suffices for a single test. -/
def localClassification [Nonempty V] (hl : Function.Injective label)
    (hP : 4 * radius m ⌊d⌋₊ < P) (hd : 0 ≤ d) (hg : d < ((c+1:ℕ) : ℝ)) :
    (Kˣ × {a : V → ℤ // Valid src dst (radius m ⌊d⌋₊) (Allowed m ⌊d⌋₊ 1) a}) ≃
    Interleaving (model K P src dst m c label false) (model K P src dst m c label true) d := by
  haveI : NeZero P := ⟨by omega⟩
  let e : (Kˣ × {a : V → ℤ // Valid src dst (radius m ⌊d⌋₊) (Allowed m ⌊d⌋₊ 1) a}) ≃
      InversePairs K P src dst m ⌊d⌋₊ :=
    shortEquiv hP (fun _ => Allowed.neg)
  exact e.trans (pairEquiv hl hd hg)

theorem packet_mul (P : ℕ) (src dst : E → V) (k l : K) (a b : V → ℤ) :
    packet P src dst k a * packet P src dst l b = packet P src dst (k*l) (a+b) := by
  apply Prod.ext
  · funext v
    change single (reduce P (a v)) k * single (reduce P (b v)) l =
      single (reduce P (a v + b v)) (k*l)
    rw [single_mul_single,map_add]
  · funext e
    let x := (a (src e),a (dst e))
    let y := (b (src e),b (dst e))
    change single (reduce₂ P x) k * single (reduce₂ P y) l = single (reduce₂ P (x+y)) (k*l)
    rw [single_mul_single,map_add]

theorem packet_congr (k : K) {a b : V → ℤ}
    (h : ∀ v, reduce P (a v) = reduce P (b v)) :
    packet P src dst k a = packet P src dst k b := by
  apply Prod.ext
  · funext v
    exact congrArg (fun z => single z k) (h v)
  · funext e
    exact congrArg (fun z => single z k) (Prod.ext (h (src e)) (h (dst e)))

end LocalBound

namespace Boundary

/-- The single oriented edge from false to true. -/
def src : Unit → Bool := fun _ => false
def dst : Unit → Bool := fun _ => true

def assignment (a b : ℤ) : Bool → ℤ := fun v => if v then b else a

abbrev Ring (P : ℕ) := Blocks (ZMod 2) Bool Unit P

def mon (P : ℕ) (a b : ℤ) : Ring P := packet P src dst 1 (assignment a b)

theorem mon_mul (P : ℕ) (a b c d : ℤ) :
    mon P a b * mon P c d = mon P (a+c) (b+d) := by
  have he : assignment a b + assignment c d = assignment (a+c) (b+d) := by
    funext v
    cases v <;> rfl
  rw [mon,mon,packet_mul,he,one_mul]
  rfl

theorem mon_inverse (P : ℕ) :
    mon P 0 1 * mon P 0 (-1) = 1 := by
  have he : assignment 0 (-1) = -assignment 0 1 := by
    funext v
    cases v <;> simp [assignment]
  rw [mon,mon,he]
  exact packet_mul_inverse _ _ _ (one_mul 1) _

theorem twice_zero {P : ℕ} (x : Ring P) : x + x = 0 := by
  have he : (1:ZMod 2) + 1 = 0 := by decide
  calc
    x+x = ((1:ZMod 2) + 1) • x := by rw [add_smul,one_smul]
    _ = 0 := by rw [he,zero_smul]

theorem square_add {P : ℕ} (x y : Ring P) :
    (x+y)*(x+y) = x*x + y*y := by
  calc
    _ = (x*x + y*y) + (x*y + x*y) := by ring
    _ = _ := by rw [twice_zero,add_zero]

def reflect (P B : ℕ) : Ring P := 1 + (mon P B 0 + mon P (-(B : ℤ)) 0)

theorem reflect_square {P B : ℕ} (hp : P = 4*B) : reflect P B * reflect P B = 1 := by
  have he : mon P B 0 * mon P B 0 = mon P (-(B : ℤ)) 0 * mon P (-(B : ℤ)) 0 := by
    rw [mon_mul,mon_mul]
    apply packet_congr
    intro v
    cases v
    · apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      unfold assignment
      refine ⟨-1,?_⟩
      simp only [Bool.false_eq_true,if_false]
      omega
    · rfl
  rw [reflect,square_add,square_add,he,twice_zero,add_zero,one_mul]

def forward (P B : ℕ) : Ring P := mon P 0 1 * reflect P B
def backward (P B : ℕ) : Ring P := mon P 0 (-1) * reflect P B

theorem boundary_inverse {P B : ℕ} (hp : P = 4*B) :
    forward P B * backward P B = 1 := by
  rw [forward,backward,mul_mul_mul_comm,mon_inverse,reflect_square hp,one_mul]

theorem mask_step {m B : ℕ} (hm : Odd m) (hb : B = radius m 4)
    {a b : ℤ} (ha : a = 0 ∨ a = B ∨ a = -(B:ℤ)) (hs : b = 1 ∨ b = -1)
    (h₀ : 1 < m) :
    Valid src dst (radius m 4) (Allowed m 4 1) (assignment a b) := by
  have ho := Nat.odd_iff.mp hm
  unfold radius at hb
  have he : (B:ℤ) = 2*(m:ℤ)-2 := by omega
  constructor
  · intro v
    cases v <;> simp [assignment,window,radius] <;> omega
  · intro e
    change Allowed m 4 1 (b-a)
    rcases ha with h|h|h
    · exact ⟨b,by simp only [window,Set.mem_Icc]; omega,by omega,by simp [h]⟩
    · refine ⟨b+2,by simp only [window,Set.mem_Icc]; omega,by omega,?_⟩
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      exact ⟨-2,by omega⟩
    · refine ⟨b-2,by simp only [window,Set.mem_Icc]; omega,by omega,?_⟩
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      exact ⟨2,by omega⟩

theorem mask_three {m B P : ℕ} (hm : Odd m) (hb : B = radius m 4)
    {b : ℤ} (hs : b = 1 ∨ b = -1) (h₀ : 1 < m) :
    W src dst m 4 1 (mon P 0 b * reflect P B) := by
  have hv (a : ℤ) (ha : a = 0 ∨ a = B ∨ a = -(B:ℤ)) :
      W src dst m 4 1 (mon P a b) :=
    packet_admissible P (1 : ZMod 2) (mask_step hm hb ha hs h₀)
  simp only [reflect,mul_add,mul_one,mon_mul,zero_add,add_zero]
  exact W.add (hv 0 (Or.inl rfl))
    (W.add (hv B (Or.inr (Or.inl rfl))) (hv _ (Or.inr (Or.inr rfl))))

end Boundary
namespace Boundary

theorem many_terms {P B : ℕ} (hp : P = 4*B) (hb : 0 < B) :
    ¬ ∃ t k, (forward P B).1 false = single t k := by
  let z := reduce P (↑B : ℤ)
  let t := reduce P (-(↑B : ℤ))
  have hi : Set.InjOn (reduce P) (window B) := no_wrap (by omega)
  have hz : z ≠ 0 := by
    intro h
    have h' := hi (show (B:ℤ) ∈ window B by simp [window])
      (window_zero _) (h.trans (map_zero _).symm)
    omega
  have ht : t ≠ 0 := by
    intro h
    have h' := hi (show -(B:ℤ) ∈ window B by simp [window])
      (window_zero _) (h.trans (map_zero _).symm)
    omega
  have hzt : z ≠ t := by
    intro h
    have h' := hi (show (B:ℤ) ∈ window B by simp [window])
      (show -(B:ℤ) ∈ window B by simp [window]) h
    omega
  have he : (forward P B).1 false = single 0 1 + (single z 1 + single t 1) := by
    simp only [forward,reflect,mul_add,mul_one,mon_mul,zero_add,add_zero]
    change single (reduce P 0) (1 : ZMod 2) + (single z 1 + single t 1) = _
    rw [map_zero]
  have ha : ((forward P B).1 false).coeff 0 = 1 := by
    rw [he]
    simp [hz.symm,ht.symm]
  have hc : ((forward P B).1 false).coeff z = 1 := by
    rw [he]
    simp [hz,hzt]
  rintro ⟨x,k,h⟩
  have hx : x = 0 := by
    by_contra hn
    rw [h,coeff_single,Finsupp.single_eq_of_ne (Ne.symm hn)] at ha
    exact zero_ne_one ha
  subst x
  rw [h,coeff_single,Finsupp.single_eq_of_ne hz] at hc
  exact zero_ne_one hc

/-- The endpoint P = 4B can fail in characteristic two even on the full odd mask
of a one-edge graph. The index is 4, so c ≥ 5 may be used in the paper's setting. -/
theorem four_radius_is_strict {m B P : ℕ} (hm : Odd m) (h₀ : 1 < m)
    (hb : B = radius m 4) (hp : P = 4*B) :
    ∃ F G : Ring P, W src dst m 4 1 F ∧ W src dst m 4 1 G ∧ F*G = 1 ∧
      ¬ ∃ t k, F.1 false = single t k := by
  have ho := Nat.odd_iff.mp hm
  have hb' : 0 < B := by unfold radius at hb; omega
  exact ⟨forward P B,backward P B,mask_three hm hb (Or.inl rfl) h₀,
    mask_three hm hb (Or.inr rfl) h₀,boundary_inverse hp,many_terms hp hb'⟩

end Boundary

/-! ## Approximation as a mathematical implication, independent of complexity axioms -/

section Factors

variable {K : Type u} [Field K] {V : Type v} [Nonempty V] {E : Type w} [Nonempty E]
    {P n c : ℕ} {src dst : E → V} {label : V ⊕ E → Fin n → Bool}

theorem factor_choice (A : ℝ) : ∃ c : ℕ, Odd c ∧ A*A < (c:ℝ) + 1 := by
  obtain ⟨u,hu⟩ := exists_nat_gt (A*A)
  refine ⟨2*u+1,Nat.odd_iff.mpr (by omega),?_⟩
  have hp : (0:ℝ) ≤ u := Nat.cast_nonneg _
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith

/-- A two-sided multiplicative estimate decides the colouring promise. -/
theorem threshold_decodes (hl : Function.Injective label) (hc : Odd c) (hP : 4*c*(3*c) < P)
    {A a : ℝ} (hA : 1 ≤ A) (hgap : A*A < (c:ℝ)+1)
    (hlo : distance K P src dst (3*c) c label ≤ A*a)
    (hhi : a ≤ A * distance K P src dst (3*c) c label) :
    (CycleColouring src dst (3*c) → a ≤ A) ∧
    (¬ThreeColouring src dst → A < a) := by
  obtain ⟨h₁,h₂⟩ := real_gap (src := src) (dst := dst) K hl hc hP
  constructor
  · intro h
    rw [h₁ h,mul_one] at hhi
    exact hhi
  · intro h
    rw [h₂ h] at hlo
    by_contra! he
    exact (not_lt.mpr (hlo.trans (mul_le_mul_of_nonneg_left he (by linarith)))) hgap

end Factors

namespace Four

/-- The unoriented edges of a tetrahedron, ordered by their endpoints. -/
abbrev Edges := {p : Fin 4 × Fin 4 // p.1 < p.2}
def src (e : Edges) := e.val.1
def dst (e : Edges) := e.val.2
instance : Nonempty Edges := ⟨⟨(0,1),by decide⟩⟩

theorem no_three : ¬ ThreeColouring src dst := by
  rintro ⟨f,hf⟩
  have hi : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact False.elim (hf ⟨(i,j),h'⟩ h)
    · exact h'
    · exact False.elim (hf ⟨(j,i),h'⟩ h.symm)
  have h := Fintype.card_le_of_injective f hi
  simp at h

/-- An unconditional family of equal generalized ranks with arbitrarily large finite
interleaving distance, using the same four-vertex input graph and four label bits. -/
theorem unbounded (K : Type u) [Field K] (A : ℝ) :
    ∃ (c P : ℕ) (label : Fin 4 ⊕ Edges → Fin 4 → Bool),
      Odd c ∧ 4*c*(3*c) < P ∧ Function.Injective label ∧
      A < distance K P src dst (3*c) c label ∧
      ∀ S : Set Point, Linked S → ∀ p : S,
        generalizedRank (model K P src dst (3*c) c label false) S p =
        generalizedRank (model K P src dst (3*c) c label true) S p := by
  obtain ⟨r,hr⟩ := exists_nat_gt A
  let c := 2*r+1
  have hc : Odd c := Nat.odd_iff.mpr (by unfold c; omega)
  let P := 4*c*(3*c)+1
  have hP : 4*c*(3*c) < P := Nat.lt_succ_self _
  have hle : Fintype.card (Fin 4 ⊕ Edges) ≤ Fintype.card (Fin 4 → Bool) := by
    decide
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨c,P,f,hc,hP,f.injective,?_,fun S hs p => equal_generalized_ranks f.injective S hs p⟩
  rw [(real_gap K f.injective hc hP).2 no_three]
  have hp : (0:ℝ) ≤ r := Nat.cast_nonneg _
  unfold c
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith

end Four

#print axioms TensorTDA.ShortInverse.support_card_one
#print axioms TensorTDA.ShortInverse.laurent_monomial
#print axioms TensorTDA.ShortInverse.lift_supported
#print axioms TensorTDA.ShortInverse.reflect_product_one
#print axioms TensorTDA.ShortInverse.short_monomial
#print axioms TensorTDA.ShortInverse.no_wrap
#print axioms TensorTDA.ShortInverse.no_wrap₂
#print axioms TensorTDA.ShortInverse.vertex_short_inverse
#print axioms TensorTDA.ShortInverse.edge_short_inverse
#print axioms TensorTDA.ShortInverse.aug_sum
#print axioms TensorTDA.ShortInverse.graph_short_inverse
#print axioms TensorTDA.ShortInverse.solution_iff
#print axioms TensorTDA.ShortInverse.shortEquiv
#print axioms TensorTDA.ShortInverse.W.mul
#print axioms TensorTDA.ShortInverse.W.mono
#print axioms TensorTDA.ShortInverse.oddEquiv
#print axioms TensorTDA.ShortInverse.even_zero_iff
#print axioms TensorTDA.ShortInverse.odd_zero_iff
#print axioms TensorTDA.ShortInverse.algebra_gap
#print axioms TensorTDA.ShortInverse.regular_of_generators
#print axioms TensorTDA.ShortInverse.rigid_shift
#print axioms TensorTDA.ShortInverse.rigid_markers
#print axioms TensorTDA.ShortInverse.five_markers_iff
#print axioms TensorTDA.ShortInverse.moving_scale
#print axioms TensorTDA.ShortInverse.read_initial
#print axioms TensorTDA.ShortInverse.atStart_iff
#print axioms TensorTDA.ShortInverse.plane_transport
#print axioms TensorTDA.ShortInverse.terminalEquiv
#print axioms TensorTDA.ShortInverse.model_mono
#print axioms TensorTDA.ShortInverse.pairEquiv
#print axioms TensorTDA.ShortInverse.classification
#print axioms TensorTDA.ShortInverse.feasible_iff
#print axioms TensorTDA.ShortInverse.least_shift
#print axioms TensorTDA.ShortInverse.distance_formula
#print axioms TensorTDA.ShortInverse.real_gap
#print axioms TensorTDA.ShortInverse.zero_comparison
#print axioms TensorTDA.ShortInverse.scalar_endomorphism
#print axioms TensorTDA.ShortInverse.chain_identification
#print axioms TensorTDA.ShortInverse.intersection_finrank
#print axioms TensorTDA.ShortInverse.compare_independent
#print axioms TensorTDA.ShortInverse.compare_injective
#print axioms TensorTDA.ShortInverse.generalizedRank_eq
#print axioms TensorTDA.ShortInverse.equal_generalized_ranks
#print axioms TensorTDA.ShortInverse.labels_exist
#print axioms TensorTDA.ShortInverse.pfd
#print axioms TensorTDA.ShortInverse.space_dim
#print axioms TensorTDA.ShortInverse.plane_fixed_grid
#print axioms TensorTDA.ShortInverse.koszul_formula
#print axioms TensorTDA.ShortInverse.equal_betti
#print axioms TensorTDA.ShortInverse.cycleEquiv
#print axioms TensorTDA.ShortInverse.multiplicityEquiv
#print axioms TensorTDA.ShortInverse.one_interleaving_count
#print axioms TensorTDA.ShortInverse.localClassification
#print axioms TensorTDA.ShortInverse.Boundary.four_radius_is_strict
#print axioms TensorTDA.ShortInverse.factor_choice
#print axioms TensorTDA.ShortInverse.threshold_decodes
#print axioms TensorTDA.ShortInverse.Four.no_three
#print axioms TensorTDA.ShortInverse.Four.unbounded

end TensorTDA.ShortInverse
