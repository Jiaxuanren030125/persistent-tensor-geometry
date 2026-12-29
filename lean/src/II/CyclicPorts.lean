import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Cyclic ports for bounded-dimensional gap constructions

The algebra of the local tiles of LocalGaps.tex. We use the group ring
of a finite cyclic additive group for a cyclic polynomial algebra.
The preliminary lifting lemmas are adapted from R1 ShortInverse.lean,
with no build dependency on that file. All later arguments allow the
product of two odd support windows to exceed the usual no-wrap range.

The principal statements are matrix_gap, matrix_exact, algebra_gap and
ring_algebra_gap. The scalar and shear calculations concern the same
local matrices. No functor on the full real plane is defined in this
file. The geometric realization and complexity input are separate
arguments in the article.
-/

noncomputable section
namespace TensorTDA.R2.CyclicPorts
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
/-! ## Odd steps across a single cyclic coordinate -/

abbrev window (B : ℕ) : Set ℤ := Set.Icc (-(B : ℤ)) B
abbrev reduce (P : ℕ) := Int.castAddHom (ZMod P)


def Step (s : ℕ) (d : ℤ) : Prop :=
  -(s : ℤ) ≤ d ∧ d ≤ s ∧ d % 2 = 1

def EvenWindow (s : ℕ) (d : ℤ) : Prop :=
  -(2*(s : ℤ)) ≤ d ∧ d ≤ 2*s ∧ d % 2 = 0

section Parity

variable {m s : ℕ}

/-- The product of two odd windows has *even* support.  Four times the
radius may exceed m.  What matters here is 4s < 2m. -/
theorem parity_no_wrap (hm : Odd m) (hb : 2*s < m) :
    Set.InjOn (reduce m) {d | EvenWindow s d} := by
  intro a ha b hb' he
  obtain ⟨ha₁,ha₂,ha₃⟩ := ha
  obtain ⟨hb₁,hb₂,hb₃⟩ := hb'
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp he
  have hhalf : (m : ℤ) ∣ (b-a)/2 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    apply (Nat.coprime_two_right.mpr hm).dvd_of_dvd_mul_left
    have hx : b-a = 2*((b-a)/2) := by omega
    have hdiv := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast,hx,Int.natAbs_mul] at hdiv
    exact hdiv
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hhalf (by omega)
  omega

theorem parity_short_inverse {K : Type u} [Field K]
    {f g : AddMonoidAlgebra K (ZMod m)}
    (hm : Odd m) (hb : 2*s < m)
    (hf : Supported (reduce m) {d | Step s d} f)
    (hg : Supported (reduce m) {d | Step s d} g)
    (h : f*g = 1) :
    ∃ d, Step s d ∧ ∃ a : K, a ≠ 0 ∧ f = single (d : ZMod m) a := by
  apply short_monomial hf hg (S := {d | EvenWindow s d}) _ _ (parity_no_wrap hm hb) h
  · change EvenWindow s 0
    unfold EvenWindow
    omega
  · intro x hx y hy
    change Step s x at hx
    change Step s y at hy
    change EvenWindow s (x+y)
    unfold Step at *
    unfold EvenWindow
    omega

end Parity

/-! ## A three-colouring at every odd modulus m ≥ 3s -/

def HomTo {V : Type v} {E : Type w} (src dst : E → V) (m s : ℕ) : Prop :=
  ∃ f : V → ZMod m, ∀ e, ∃ d, Step s d ∧
    (d : ZMod m) = f (dst e) - f (src e)

def ThreeColouring {V : Type v} {E : Type w} (src dst : E → V) : Prop :=
  ∃ f : V → Fin 3, ∀ e, f (src e) ≠ f (dst e)

section Colouring
variable {V : Type v} {E : Type w} {src dst : E → V} {m s : ℕ}

/-- Doubling the period supplies even representatives for odd m. -/
theorem even_representative (hm : Odd m) (x : ZMod m) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 2*m ∧ r % 2 = 0 ∧ (r : ZMod m) = x := by
  have hm' := Nat.odd_iff.mp hm
  haveI : NeZero m := ⟨by omega⟩
  have hl := x.val_lt
  by_cases h : x.val % 2 = 0
  · exact ⟨x.val,by omega,by omega,by omega,by simp⟩
  · refine ⟨(x.val : ℤ) + m,by omega,by omega,by omega,?_⟩
    simp

def band (m s : ℕ) (r : ℤ) : Fin 3 :=
  if r < (m:ℤ)-s then 0 else if r < 2*((m:ℤ)-s) then 1 else 2

theorem same_band (hs : 3*s ≤ m) {r t : ℤ} (hr₀ : 0 ≤ r) (hr : r < 2*m)
    (ht₀ : 0 ≤ t) (ht : t < 2*m) (h : band m s r = band m s t) :
    -((m:ℤ)-s) < t-r ∧ t-r < (m:ℤ)-s := by
  unfold band at h
  split_ifs at h <;> omega

theorem hom_three_colour (hm : Odd m) (hs : 3*s ≤ m) (h : HomTo src dst m s) :
    ThreeColouring src dst := by
  obtain ⟨f,hf⟩ := h
  choose r hr₀ hr hr₂ he using fun v => even_representative hm (f v)
  refine ⟨fun v => band m s (r v),?_⟩
  intro e hsame
  have hb := same_band hs (hr₀ (src e)) (hr _) (hr₀ (dst e)) (hr _) hsame
  obtain ⟨d,⟨hl,hu,hp⟩,hde⟩ := hf e
  have heq : (↑d : ZMod m) = ↑(r (dst e) - r (src e)) := by
    rw [Int.cast_sub,he,he,hde]
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  have h₁ := hr₂ (src e)
  have h₂ := hr₂ (dst e)
  omega

end Colouring


/-! ## Reading the three evaluation maps

R is the cyclic algebra in T, B the cyclic algebra in t over R.
Each is given in the monomial basis.  Alpha and beta use the first B
summand, gamma the second. -/

abbrev RingT (k : Type u) [CommRing k] (m : ℕ) := AddMonoidAlgebra k (ZMod m)
abbrev RingB (k : Type u) [CommRing k] (m : ℕ) := AddMonoidAlgebra (RingT k m) (ZMod m)
abbrev PairB (k : Type u) [CommRing k] (m : ℕ) := RingB k m × RingB k m

section Evaluations

variable {k : Type u} [CommRing k] {L : Type v} [Field L] {m s : ℕ}

/-- Evaluation at t = 1. -/
def alpha : RingB k m →+* RingT k m :=
  liftNCRingHom (RingHom.id _) (1 : Multiplicative (ZMod m) →* RingT k m) (fun _ _ => Commute.all _ _)

/-- Evaluation at t = T. -/
def beta : RingB k m →+* RingT k m :=
  liftNCRingHom (RingHom.id _) (of k (ZMod m)) (fun _ _ => Commute.all _ _)

@[simp] theorem alpha_single (i : ZMod m) (a : RingT k m) :
    alpha (single i a) = a := by
  rw [alpha,liftNCRingHom_single]
  exact mul_one _

@[simp] theorem beta_single (i : ZMod m) (a : RingT k m) :
    beta (single i a) = a * single i 1 := by
  rw [beta,liftNCRingHom_single]
  rfl

/-- The character n ↦ ζ^n, as a homomorphism from the cyclic group. -/
def charOf {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ m) : Multiplicative (ZMod m) →* L where
  toFun i := ((hζ.zmodEquivZPowers i.toAdd).toMul.val : L)
  map_one' := by
    change ((hζ.zmodEquivZPowers 0).toMul.val : L) = 1
    rw [map_zero]
    rfl
  map_mul' a b := by
    change ((hζ.zmodEquivZPowers (a.toAdd+b.toAdd)).toMul.val : L) = _
    rw [map_add]
    rfl

theorem charOf_injective {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective (charOf hζ) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  apply hζ.zmodEquivZPowers.injective
  apply Additive.toMul.injective
  exact Subtype.ext (Units.ext h)

theorem charOf_int {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ m) (d : ℤ) :
    charOf hζ (.ofAdd (d : ZMod m)) = ((ζ ^ d : Lˣ) : L) := by
  change ((hζ.zmodEquivZPowers (d : ZMod m)).toMul.val : L) = _
  rw [hζ.zmodEquivZPowers_apply_coe_int]
  rfl

/-- Evaluation of the T-algebra over a possibly larger field. -/
def atChar (ι : k →+* L) (χ : Multiplicative (ZMod m) →* L) : RingT k m →+* L :=
  liftNCRingHom ι χ (fun _ _ => Commute.all _ _)

@[simp] theorem atChar_single (ι : k →+* L) (χ : Multiplicative (ZMod m) →* L)
    (i : ZMod m) (a : k) :
    atChar ι χ (single i a) = ι a * χ (.ofAdd i) :=
  liftNCRingHom_single ι χ (fun _ _ => Commute.all _ _) i a

/-- Projection to scalar coefficients preserves the support upper bound.
It need not detect every nonzero coefficient. -/
theorem Supported.project {A : Type w} [AddMonoid A] {q : A →+ ZMod m} {W : Set A}
    {f : RingB k m} (hf : Supported q W f) (ev : RingT k m →+* L) :
    Supported q W (mapRingHom _ ev f) := by
  intro i hi
  apply hf
  rw [Finsupp.mem_support_iff] at hi ⊢
  rw [coeff_mapRingHom] at hi
  exact fun h => hi (by rw [h,map_zero])

theorem commute_alpha (ev : RingT k m →+* L) (f : RingB k m) :
    ev (alpha f) = atChar (RingHom.id L) (1 : Multiplicative (ZMod m) →* L)
      (mapRingHom _ ev f) := by
  let a : RingB k m →+* L := ev.comp alpha
  let b : RingB k m →+* L :=
    (atChar (RingHom.id L) (1 : Multiplicative (ZMod m) →* L)).comp (mapRingHom _ ev)
  have h : a = b := by
    apply RingHom.coe_addMonoidHom_injective
    apply AddMonoidAlgebra.addMonoidHom_ext
    intro i x
    change ev (alpha (single i x)) = atChar (RingHom.id L)
      (1 : Multiplicative (ZMod m) →* L) (mapRingHom _ ev (single i x))
    rw [alpha_single,mapRingHom_single,atChar_single]
    exact (mul_one _).symm
  exact DFunLike.congr_fun h f

theorem commute_beta (ι : k →+* L) (χ : Multiplicative (ZMod m) →* L) (f : RingB k m) :
    atChar ι χ (beta f) =
      atChar (RingHom.id L) χ (mapRingHom _ (atChar ι χ) f) := by
  let a : RingB k m →+* L := (atChar ι χ).comp beta
  let b : RingB k m →+* L :=
    (atChar (RingHom.id L) χ).comp (mapRingHom _ (atChar ι χ))
  have h : a = b := by
    apply RingHom.coe_addMonoidHom_injective
    apply AddMonoidAlgebra.addMonoidHom_ext
    intro i x
    change atChar ι χ (beta (single i x)) = atChar (RingHom.id L) χ
      (mapRingHom _ (atChar ι χ) (single i x))
    rw [beta_single,map_mul,atChar_single,map_one,one_mul,mapRingHom_single,atChar_single]
    rfl
  exact DFunLike.congr_fun h f

/-- Exactly the odd support mask, imposed on the outer (t) variable. -/
def Short (s : ℕ) (f : RingB k m) : Prop := Supported (reduce m) {d | Step s d} f

/-- No claim is made that f itself is a monomial. Only its specialization must be. -/
theorem short_ports (ι : k →+* L) (χ : Multiplicative (ZMod m) →* L)
    {f g : RingB k m} (hm : Odd m) (hs : 2*s < m)
    (hf : Short s f) (hg : Short s g) (hinv : f*g = 1) :
    ∃ d, Step s d ∧ atChar ι χ (alpha f) ≠ 0 ∧
      atChar ι χ (beta f) = atChar ι χ (alpha f) * χ (.ofAdd (d : ZMod m)) := by
  let he := atChar ι χ
  obtain ⟨d,hd,a,ha,hmono⟩ := parity_short_inverse hm hs
    (Supported.project hf he) (Supported.project hg he)
    (by rw [← map_mul,hinv,map_one])
  refine ⟨d,hd,?_⟩
  rw [commute_alpha,commute_beta]
  dsimp [he] at hmono
  rw [hmono,atChar_single,atChar_single]
  change a * 1 ≠ 0 ∧ a * _ = a * 1 * _
  rw [mul_one]
  exact ⟨ha,rfl⟩

/-- The displayed ratio statement of the short inverse lemma. -/
theorem primitive_ratio (ι : k →+* L) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ m)
    {f g : RingB k m} (hm : Odd m) (hs : 2*s < m)
    (hf : Short s f) (hg : Short s g) (hinv : f*g = 1) :
    ∃ d, Step s d ∧ atChar ι (charOf hζ) (alpha f) ≠ 0 ∧
       atChar ι (charOf hζ) (beta f) / atChar ι (charOf hζ) (alpha f)
          = ((ζ ^ d : Lˣ) : L) := by
  obtain ⟨d,hd,hn,he⟩ := short_ports ι (charOf hζ) hm hs hf hg hinv
  exact ⟨d,hd,hn,by rw [he,charOf_int,mul_comm, mul_div_cancel_right₀ _ hn]⟩

end Evaluations


/-! ## Decoding the port values without choosing paths in a graph -/

section Orbits
variable {L : Type v} [Field L] {m s : ℕ}
variable {V : Type w} {E : Type z} {src dst : E → V}

/-- Two values in L differ by the character of a cyclic step. -/
def orbit (χ : Multiplicative (ZMod m) →* L) : Setoid L where
  r x y := ∃ i : ZMod m, y = x * χ (.ofAdd i)
  iseqv :=
    { refl := fun x => ⟨0,by change x = x * χ 1; rw [map_one,mul_one]⟩
      symm := by
        rintro x y ⟨i,rfl⟩
        refine ⟨-i,?_⟩
        rw [mul_assoc,← map_mul]
        change x = x * χ (.ofAdd (i + -i))
        rw [add_neg_cancel]
        change x = x * χ 1
        rw [map_one,mul_one]
      trans := by
        rintro x y z ⟨i,rfl⟩ ⟨j,rfl⟩
        exact ⟨i+j,by rw [mul_assoc,← map_mul]; rfl⟩ }

/-- A coordinate on each nonzero orbit. This is an existence argument
on arbitrary label sets. -/
theorem orbit_coordinates (χ : Multiplicative (ZMod m) →* L)
    (hi : Function.Injective χ) :
    ∃ a : L → ZMod m, ∀ x y : L, x ≠ 0 → ∀ d : ZMod m,
      y = x * χ (.ofAdd d) → d = a y - a x := by
  classical
  let cl := Quotient.mk (orbit χ)
  have hrep (x : L) : ∃ i : ZMod m, x = (cl x).out * χ (.ofAdd i) :=
    Quotient.exact (Quotient.out_eq (cl x))
  choose a ha using hrep
  refine ⟨a,?_⟩
  intro x y hx d h
  have he : cl x = cl y := Quotient.sound (show (orbit χ).r x y from ⟨d,h⟩)
  have hn : (cl x).out ≠ 0 := by
    intro hzero
    exact hx ((ha x).trans (by rw [hzero,zero_mul]))
  have hz : (cl x).out * χ (.ofAdd (a x + d)) =
      (cl x).out * χ (.ofAdd (a y)) := by
    calc
      _ = (cl x).out * χ (.ofAdd (a x) * .ofAdd d) := rfl
      _ = x * χ (.ofAdd d) := by rw [map_mul,← mul_assoc,← ha x]
      _ = y := h.symm
      _ = _ := by rw [he]; exact ha y
  have hh : a x + d = a y :=
    Multiplicative.ofAdd.injective (hi (mul_left_cancel₀ hn hz))
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)

/-- It suffices to know adjacent ratios at one fixed primitive character.
No connectivity assumptions are necessary. -/
theorem ratios_to_hom (χ : Multiplicative (ZMod m) →* L) (hi : Function.Injective χ)
    (a : V → L)
    (h : ∀ e, ∃ d, Step s d ∧ a (src e) ≠ 0 ∧
      a (dst e) = a (src e) * χ (.ofAdd (d : ZMod m))) :
    HomTo src dst m s := by
  obtain ⟨g,hg⟩ := orbit_coordinates χ hi
  refine ⟨fun v => g (a v),?_⟩
  intro e
  obtain ⟨d,hd,hn,he⟩ := h e
  exact ⟨d,hd,hg _ _ hn _ he⟩

end Orbits


/-! ## The algebraic constraints in a rectangular family of squares -/

inductive Kind where
  | diagonal
  | edge
  | free

section Wires

variable {V : Type v} {E : Type w} (src dst : E → V)

/-- Both orientations of an undirected edge use the edge readout. -/
def adjacent (u v : V) : Prop :=
  ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

open Classical in
def kind (u v : V) : Kind :=
  if u = v then Kind.diagonal else
    if adjacent src dst u v then Kind.edge else Kind.free

theorem edge_kind (h : ∀ e, src e ≠ dst e) (e : E) :
    kind src dst (src e) (dst e) = Kind.edge := by
  have ha : adjacent src dst (src e) (dst e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  simp [kind,h e,ha]

end Wires

section SquareTest

variable {k : Type u} [CommRing k] {m s : ℕ}

def horiz (f : PairB k m) : RingT k m := alpha f.1

def vert (z : Kind) (f : PairB k m) : RingT k m :=
  match z with
  | .diagonal => alpha f.1
  | .edge => beta f.1
  | .free => alpha f.2

def OddPorts (s : ℕ) (f : PairB k m) : Prop := Short s f.1 ∧ Short s f.2

def Square (s : ℕ) (z : Kind) (a b : RingT k m) : Prop :=
  ∃ f g : PairB k m, f * g = 1 ∧ OddPorts s f ∧ OddPorts s g ∧
    horiz f = a ∧ vert z f = b

variable {V : Type v} {E : Type w} {src dst : E → V}

/-- After identifying the two labels on each diagonal cell. -/
def Grid (K : Type u) [CommRing K] (src dst : E → V) (m s : ℕ) : Prop :=
  ∃ a : V → RingT K m, ∀ u v, Square s (kind src dst u v) (a u) (a v)

/-- Raw tile constraints. Arbitrary copies of a port value propagate along a row
or a column. A diagonal readout forces the row and column labels to agree. -/
def Tiles (K : Type u) [CommRing K] (src dst : E → V) (m s : ℕ) : Prop :=
  ∃ f g : V → V → PairB K m,
    (∀ x y, f x y * g x y = 1 ∧ OddPorts s (f x y) ∧ OddPorts s (g x y)) ∧
    (∀ x y z, horiz (f x y) = horiz (f x z)) ∧
    (∀ x y z, vert (kind src dst x y) (f x y) = vert (kind src dst z y) (f z y))

theorem tiles_iff_grid : Tiles k src dst m s ↔ Grid k src dst m s := by
  constructor
  · rintro ⟨f,g,h,r,d⟩
    refine ⟨fun i => horiz (f i i),?_⟩
    intro x y
    refine ⟨f x y,g x y,(h x y).1,(h x y).2.1,(h x y).2.2,r x y x,?_⟩
    rw [d x y y]
    simp [kind,vert,horiz]
  · rintro ⟨a,ha⟩
    unfold Square at ha
    choose f g hp hf hg he hv using ha
    exact ⟨f,g,fun x y => ⟨hp x y,hf x y,hg x y⟩,
      fun x y z => (he x y).trans (he x z).symm,
      fun x y z => (hv x y).trans (hv z y).symm⟩

end SquareTest

section Specialize
variable {k : Type u} [Field k] {V : Type v} {E : Type w}
  {src dst : E → V} {m s : ℕ}

theorem tiles_to_hom (hloop : ∀ e, src e ≠ dst e) (hm : Odd m) (hs : 2*s < m)
    (hk : (m : k) ≠ 0) (h : Tiles k src dst m s) :
    HomTo src dst m s := by
  obtain ⟨a,ha⟩ := tiles_iff_grid.mp h
  let L := AlgebraicClosure k
  let ι : k →+* L := algebraMap k L
  haveI : NeZero (m : k) := ⟨hk⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) m
  have hp := hζ.isUnit_unit (by omega)
  let χ := charOf hp
  apply ratios_to_hom χ (charOf_injective hp) (fun x => atChar ι χ (a x))
  intro e
  obtain ⟨f,g,hfg,hf,hg,hu,hv⟩ := ha (src e) (dst e)
  rw [edge_kind src dst hloop e] at hv
  change alpha f.1 = a (src e) at hu
  change beta f.1 = a (dst e) at hv
  rw [← hu,← hv]
  exact short_ports ι χ hm hs hf.1 hg.1 (congrArg Prod.fst hfg)

theorem tiles_three (hloop : ∀ e, src e ≠ dst e) (hm : Odd m) (hs : 3*s ≤ m)
    (hk : (m : k) ≠ 0) (h : Tiles k src dst m s) :
    ThreeColouring src dst := by
  have hp := Nat.odd_iff.mp hm
  exact hom_three_colour hm hs (tiles_to_hom hloop hm (by omega) hk h)

/-- At least one of the two projections supports a primitive character,
including in characteristic two. -/
theorem choose_modulus (k : Type u) [Field k] (hm : Odd m) :
    (m : k) ≠ 0 ∨ ((m+2 : ℕ) : k) ≠ 0 := by
  by_contra! h
  obtain ⟨q,hq⟩ := hm
  have htwo : (2 : k) = 0 := by
    have h' := h.2
    rw [Nat.cast_add,Nat.cast_ofNat,h.1,zero_add] at h'
    exact h'
  have h' := h.1
  rw [hq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,htwo,
      zero_mul,zero_add] at h'
  exact one_ne_zero h'

theorem two_moduli_force_three {c : ℕ} (hc : Odd c) (hs : s ≤ c)
    (hloop : ∀ e, src e ≠ dst e)
    (h : Tiles k src dst (3*c) s ∧ Tiles k src dst (3*c+2) s) :
    ThreeColouring src dst := by
  have ho := Nat.odd_iff.mp hc
  have hm : Odd (3*c) := Nat.odd_iff.mpr (by omega)
  rcases choose_modulus k hm with h₁|h₂
  · exact tiles_three hloop hm (by omega) h₁ h.1
  · exact tiles_three hloop (Nat.odd_iff.mpr (by omega)) (by omega) h₂ h.2

end Specialize


/-! ## Constructive positive witnesses and the two-modulus promise gap -/
section Witnesses

variable {k : Type u} [CommRing k] {m s : ℕ}

def scalarLabel (k : Type u) [CommRing k] {m : ℕ} (a : ZMod m) : RingT k m := single a 1

def trial (k : Type u) [CommRing k] {m : ℕ} (a : ZMod m) (d : ℤ) : RingB k m :=
  single (d : ZMod m) (scalarLabel k a)

theorem trial_short (k : Type u) [CommRing k] (a : ZMod m) {d : ℤ} (hd : Step s d) :
    Short s (trial k a d) := by
  intro i hi
  rw [trial,coeff_single] at hi
  exact ⟨d,hd,(Finset.mem_singleton.mp (Finsupp.support_single_subset hi)).symm⟩

theorem trial_inv (k : Type u) [CommRing k] (a : ZMod m) (d : ℤ) :
    trial k a d * trial k (-a) (-d) = 1 := by
  simp only [trial,scalarLabel,single_mul_single,Int.cast_neg,add_neg_cancel,one_mul]
  rfl

theorem trial_beta (k : Type u) [CommRing k] (a : ZMod m) (d : ℤ) :
    beta (trial k a d) = scalarLabel k (a + (d : ZMod m)) := by
  rw [trial,beta_single,scalarLabel,single_mul_single,one_mul]
  rfl

theorem Step.neg {d : ℤ} (hd : Step s d) : Step s (-d) := by
  unfold Step at *
  omega

theorem free_square (k : Type u) [CommRing k] (z : Kind) (a b : ZMod m)
    {d : ℤ} (hd : Step s d)
    (he : z = .edge → a + (d : ZMod m) = b)
    (hdg : z = .diagonal → a = b) :
    Square s z (scalarLabel k a) (scalarLabel k b) := by
  refine ⟨(trial k a d,trial k b d),(trial k (-a) (-d),trial k (-b) (-d)),?_,
    ⟨trial_short _ _ hd,trial_short _ _ hd⟩,⟨trial_short _ _ hd.neg,trial_short _ _ hd.neg⟩,
    alpha_single _ _,?_⟩
  · exact Prod.ext (trial_inv _ _ _) (trial_inv _ _ _)
  · cases z with
    | diagonal => exact (alpha_single _ _).trans (congrArg (scalarLabel k) (hdg rfl))
    | edge => exact (trial_beta k a d).trans (congrArg (scalarLabel k) (he rfl))
    | free => exact alpha_single _ _

variable {V : Type v} {E : Type w} {src dst : E → V}

theorem hom_to_tiles (k : Type u) [CommRing k]
    (hs : 1 ≤ s) (h : HomTo src dst m s) : Tiles k src dst m s := by
  classical
  obtain ⟨a,ha⟩ := h
  refine tiles_iff_grid.mpr ⟨fun i => scalarLabel k (a i),?_⟩
  intro x y
  have h1 : Step s 1 := by unfold Step; omega
  by_cases he : x = y
  · subst y
    rw [show kind src dst x x = .diagonal by simp [kind]]
    exact free_square _ _ _ _ h1 (by simp) (fun _ => rfl)
  by_cases hadj : adjacent src dst x y
  · rw [show kind src dst x y = .edge by simp [kind,he,hadj]]
    obtain ⟨e,hxy⟩ := hadj
    obtain ⟨d,hd,hde⟩ := ha e
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply free_square _ _ _ _ hd _ (by simp)
      exact fun _ => (add_comm _ _).trans (eq_sub_iff_add_eq.mp hde)
    · apply free_square _ _ _ _ hd.neg _ (by simp)
      intro _
      rw [Int.cast_neg,hde,neg_sub,add_sub_cancel]
  · rw [show kind src dst x y = .free by simp [kind,he,hadj]]
    exact free_square _ _ _ _ h1 (by simp) (by simp)

def CycleColouring (src dst : E → V) (m : ℕ) : Prop :=
  ∃ a : V → ZMod m, ∀ e, a (dst e) - a (src e) = 1 ∨ a (dst e) - a (src e) = -1

theorem cycle_iff_hom : CycleColouring src dst m ↔ HomTo src dst m 1 := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,fun e => ?_⟩
    rcases ha e with hp|hn
    · exact ⟨1,by unfold Step; omega,by simp [hp]⟩
    · exact ⟨-1,by unfold Step; omega,by simp [hn]⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,fun e => ?_⟩
    obtain ⟨d,hd,he⟩ := ha e
    unfold Step at hd
    rcases (by omega : d = 1 ∨ d = -1) with h|h
    · exact Or.inl (by simpa [h] using he.symm)
    · exact Or.inr (by simpa [h] using he.symm)

/-- Folding one extra backtrack gives the cycle map for all m. -/
def fold (m : ℕ) (x : ZMod (m+2)) : ZMod m := x.val

theorem fold_succ (x : ZMod (m+2)) :
    fold m (x+1) - fold m x = 1 ∨ fold m (x+1) - fold m x = -1 := by
  have hx := x.val_lt
  have h1 : (1 : ZMod (m+2)).val = 1 := ZMod.val_one'' (by omega)
  unfold fold
  by_cases h : x.val + 1 < m+2
  · left
    rw [ZMod.val_add_of_lt (by omega),h1,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  · right
    have he : x.val+1=m+2 := by omega
    have he' : x.val=m+1 := by omega
    rw [ZMod.val_add,h1,he,Nat.mod_self,he',Nat.cast_zero,Nat.cast_add,ZMod.natCast_self,
        Nat.cast_one,zero_add,zero_sub]

theorem fold_cycle (h : CycleColouring src dst (m+2)) : CycleColouring src dst m := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun v => fold m (a v),fun e => ?_⟩
  dsimp only
  rcases ha e with hp|hn
  · have he : a (dst e) = a (src e)+1 := (sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)
    rw [he]
    exact fold_succ _
  · have he : a (src e) = a (dst e)+1 := by
      have hx : a (src e)-a (dst e) = 1 := by rw [←neg_sub,hn,neg_neg]
      exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
    rw [he,← neg_sub]
    rcases fold_succ (a (dst e)) with h₁|h₂
    · exact Or.inr (by rw [h₁])
    · exact Or.inl (by rw [h₂,neg_neg])

theorem cycle_supplies_tiles (k : Type u) [CommRing k] (c : ℕ)
    (h : CycleColouring src dst (3*c+2)) :
    Tiles k src dst (3*c) 1 ∧ Tiles k src dst (3*c+2) 1 :=
  ⟨hom_to_tiles k le_rfl (cycle_iff_hom.mp (fold_cycle h)),
   hom_to_tiles k le_rfl (cycle_iff_hom.mp h)⟩

end Witnesses


/-! ## The moving flag over the full product algebra -/

abbrev Core (K : Type u) [CommRing K] (c : ℕ) :=
  PairB K (3*c) × PairB K (3*c+2)

abbrev Signal (K : Type u) [CommRing K] (c : ℕ) :=
  RingT K (3*c) × RingT K (3*c+2)

section Product
variable {k : Type u} [CommRing k] {m c i j s : ℕ}

def Within (i : ℕ) (b : Bool) (d : ℤ) : Prop :=
  -(i : ℤ) ≤ d ∧ d ≤ i ∧ d%2 = (if b then 1 else 0)

def Mask (i : ℕ) (b : Bool) (f : RingB k m) : Prop :=
  Supported (reduce m) {d | Within i b d} f

def PairMask (i : ℕ) (b : Bool) (f : PairB k m) : Prop := Mask i b f.1 ∧ Mask i b f.2

def FullMask (i : ℕ) (b : Bool) (f : Core k c) : Prop := PairMask i b f.1 ∧ PairMask i b f.2

def lowerScalar (a : k) (m : ℕ) : RingB k m := single 0 (single 0 a)

def scalar (a : k) (c : ℕ) : Core k c :=
  ((lowerScalar a _,lowerScalar a _),(lowerScalar a _,lowerScalar a _))

/-- The even flag at index zero consists of a common scalar across all four factors. -/
def EvenPart (i : ℕ) (f : Core k c) : Prop :=
  if i = 0 then ∃ a : k, f = scalar a c else FullMask i false f

def OddPart (i : ℕ) (f : Core k c) : Prop := FullMask i true f

theorem Mask.mul {b d : Bool} {f g : RingB k m} (hf : Mask i b f) (hg : Mask j d g) :
    Mask (i+j) (Bool.xor b d) (f*g) := by
  classical
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g ht)
  obtain ⟨u,hu,rfl⟩ := hf x hx
  obtain ⟨v,hv,rfl⟩ := hg y hy
  refine ⟨u+v,?_,map_add _ _ _⟩
  change Within i b u at hu
  change Within j d v at hv
  change Within (i+j) (Bool.xor b d) (u+v)
  cases b <;> cases d <;> simp [Within] at hu hv ⊢ <;> omega

theorem FullMask.mul {b d : Bool} {f g : Core k c}
    (hf : FullMask i b f) (hg : FullMask j d g) :
    FullMask (i+j) (Bool.xor b d) (f*g) :=
  ⟨⟨hf.1.1.mul hg.1.1,hf.1.2.mul hg.1.2⟩,⟨hf.2.1.mul hg.2.1,hf.2.2.mul hg.2.2⟩⟩

theorem scalar_mask (a : k) (m : ℕ) : Mask 0 false (lowerScalar a m) := by
  intro i hi
  rw [lowerScalar,coeff_single] at hi
  exact ⟨0,by simp [Within],(map_zero _).trans (Finset.mem_singleton.mp (Finsupp.support_single_subset hi)).symm⟩

theorem EvenPart.mask {f : Core k c} (h : EvenPart i f) : FullMask i false f := by
  unfold EvenPart at h
  split at h
  · rename_i hi
    subst i
    obtain ⟨a,rfl⟩ := h
    exact ⟨⟨scalar_mask a _,scalar_mask a _⟩,⟨scalar_mask a _,scalar_mask a _⟩⟩
  · exact h

theorem even_one : EvenPart 0 (1 : Core k c) := by
  rw [EvenPart,if_pos rfl]
  exact ⟨1,rfl⟩

theorem Mask.zero (b : Bool) : Mask i b (0 : RingB k m) := by
  intro t ht
  simp at ht

theorem odd_zero : OddPart 0 (0 : Core k c) :=
  ⟨⟨Mask.zero _,Mask.zero _⟩,⟨Mask.zero _,Mask.zero _⟩⟩

theorem odd_at_zero {f : Core k c} (hf : OddPart 0 f) : f = 0 := by
  have hz {n : ℕ} (x : RingB k n) (h : Mask 0 true x) : x = 0 := by
    apply coeff_eq_zero.mp
    apply Finsupp.ext
    intro t
    by_contra ht
    obtain ⟨d,hd,_⟩ := h t (Finsupp.mem_support_iff.mpr ht)
    change Within 0 true d at hd
    simp only [Within,if_true] at hd
    omega
  exact Prod.ext (Prod.ext (hz _ hf.1.1) (hz _ hf.1.2))
    (Prod.ext (hz _ hf.2.1) (hz _ hf.2.2))

theorem OddPart.times_even {f g : Core k c} (hf : OddPart s f) (hg : EvenPart i g) :
    OddPart (i+s) (f*g) := by
  rw [Nat.add_comm]
  exact FullMask.mul hf hg.mask

theorem OddPart.times_odd {f g : Core k c} (hs : 1 ≤ s) (hf : OddPart s f)
    (hg : OddPart i g) : EvenPart (i+s) (f*g) := by
  rw [EvenPart,if_neg (by omega),Nat.add_comm]
  exact FullMask.mul hf hg

abbrev Double (k : Type u) [CommRing k] (c : ℕ) := Core k c × Core k c

def Mflag (i : ℕ) (p : Double k c) : Prop := EvenPart i p.1 ∧ OddPart i p.2

def Nflag (i : ℕ) (p : Double k c) : Prop := OddPart i p.1 ∧ EvenPart i p.2

def act (f : Core k c) (p : Double k c) : Double k c := (f*p.1,f*p.2)

/-- The two inclusions for the moving arm, at all levels that are still proper. -/
def Moves (s : ℕ) (f g : Core k c) : Prop :=
  ∀ i, i+s ≤ c → ∀ p : Double k c,
    (Mflag i p → Nflag (i+s) (act f p)) ∧ (Nflag i p → Mflag (i+s) (act g p))

theorem Moves.short {f g : Core k c} (hs : s ≤ c) (h : Moves s f g) :
    OddPart s f ∧ OddPart s g := by
  have h₁ : Mflag 0 ((1,0) : Double k c) := ⟨even_one,odd_zero⟩
  have h₂ : Nflag 0 ((0,1) : Double k c) := ⟨odd_zero,even_one⟩
  have h₃ := ((h 0 (by omega) _).1 h₁).1
  have h₄ := ((h 0 (by omega) _).2 h₂).2
  simpa only [act,zero_add,mul_one] using And.intro h₃ h₄

theorem moves_of_short {f g : Core k c} (hs : 1 ≤ s)
    (hf : OddPart s f) (hg : OddPart s g) : Moves s f g := by
  intro i _ p
  exact ⟨fun hp => ⟨hf.times_even hp.1,hf.times_odd hs hp.2⟩,
         fun hp => ⟨hg.times_odd hs hp.1,hg.times_even hp.2⟩⟩

end Product


/-! ## Simultaneous tests in both cyclic summands -/
section Test
variable {V : Type v} {E : Type w} {src dst : E → V}
    {k : Type u} [CommRing k] {c s : ℕ}

def row (f : Core k c) : Signal k c := (horiz f.1,horiz f.2)

def column (d : Kind) (f : Core k c) : Signal k c := (vert d f.1,vert d f.2)

def Consistent (src dst : E → V) (f : V → V → Core k c) : Prop :=
  (∀ x y z, row (f x y) = row (f x z)) ∧
  (∀ x y z, column (kind src dst x y) (f x y) = column (kind src dst z y) (f z y))

/-- A finite system when the input graph is finite. Forward and reverse maps
must be inverses and satisfy all moving-arm inclusions. Only forward consistency
is requested here. The reverse port equations are consequences. -/
def FlagPass (K : Type u) [CommRing K] (src dst : E → V) (c s : ℕ) : Prop :=
  ∃ f g : V → V → Core K c, Consistent src dst f ∧
     ∀ x y, f x y * g x y = 1 ∧ Moves s (f x y) (g x y)

theorem row_mul (f g : Core k c) : row (f*g) = row f * row g :=
  Prod.ext (map_mul alpha f.1.1 g.1.1) (map_mul alpha f.2.1 g.2.1)

theorem column_mul (d : Kind) (f g : Core k c) :
    column d (f*g) = column d f * column d g := by
  cases d
  · exact row_mul f g
  · exact Prod.ext (map_mul beta f.1.1 g.1.1) (map_mul beta f.2.1 g.2.1)
  · exact Prod.ext (map_mul alpha f.1.2 g.1.2) (map_mul alpha f.2.2 g.2.2)

@[simp] theorem row_one : row (1 : Core k c) = 1 :=
  Prod.ext (map_one alpha) (map_one alpha)

@[simp] theorem column_one (d : Kind) : column d (1 : Core k c) = 1 := by
  cases d
  · exact row_one
  · exact Prod.ext (map_one beta) (map_one beta)
  · exact Prod.ext (map_one alpha) (map_one alpha)

theorem inv_unique {R : Type z} [CommMonoid R] {a b c d : R}
    (h₁ : a*b = 1) (h₂ : c*d = 1) (e : a = c) : b = d := by
  subst c
  calc
    b = b * (a*d) := by rw [h₂,mul_one]
    _ = d := by rw [←mul_assoc,mul_comm b a,h₁,one_mul]

theorem Consistent.inverse {f g : V → V → Core k c} (h : Consistent src dst f)
    (hfg : ∀ x y, f x y * g x y = 1) : Consistent src dst g := by
  constructor
  · intro x y z
    apply inv_unique _ _ (h.1 x y z)
    · rw [←row_mul,hfg,row_one]
    · rw [←row_mul,hfg,row_one]
  · intro x y z
    apply inv_unique _ _ (h.2 x y z)
    · rw [←column_mul,hfg,column_one]
    · rw [←column_mul,hfg,column_one]

theorem FlagPass.tiles (hs : s ≤ c) (h : FlagPass k src dst c s) :
    Tiles k src dst (3*c) s ∧ Tiles k src dst (3*c+2) s := by
  obtain ⟨f,g,hfg,h⟩ := h
  have hx (x y : V) := (h x y).2.short hs
  exact ⟨⟨fun x y => (f x y).1,fun x y => (g x y).1,
            fun x y => ⟨congrArg Prod.fst (h x y).1,(hx x y).1.1,(hx x y).2.1⟩,
            fun x y z => congrArg Prod.fst (hfg.1 x y z),
            fun x y z => congrArg Prod.fst (hfg.2 x y z)⟩,
         ⟨fun x y => (f x y).2,fun x y => (g x y).2,
            fun x y => ⟨congrArg Prod.snd (h x y).1,(hx x y).1.2,(hx x y).2.2⟩,
            fun x y z => congrArg Prod.snd (hfg.1 x y z),
            fun x y z => congrArg Prod.snd (hfg.2 x y z)⟩⟩

theorem flagPass_of_tiles (hs : 1 ≤ s)
    (h : Tiles k src dst (3*c) s ∧ Tiles k src dst (3*c+2) s) :
    FlagPass k src dst c s := by
  obtain ⟨⟨f,g,h₁,r₁,d₁⟩,⟨u,v,h₂,r₂,d₂⟩⟩ := h
  refine ⟨fun x y => (f x y,u x y),fun x y => (g x y,v x y),
     ⟨fun x y z => Prod.ext (r₁ x y z) (r₂ x y z),
      fun x y z => Prod.ext (d₁ x y z) (d₂ x y z)⟩,?_⟩
  intro x y
  exact ⟨Prod.ext (h₁ x y).1 (h₂ x y).1,
    moves_of_short hs ⟨(h₁ x y).2.1,(h₂ x y).2.1⟩ ⟨(h₁ x y).2.2,(h₂ x y).2.2⟩⟩

theorem no_zero_pass [Nontrivial k] [Nonempty V] : ¬ FlagPass k src dst c 0 := by
  rintro ⟨f,g,_,h⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  have h0 := odd_at_zero ((h x x).2.short (Nat.zero_le _)).1
  have hi := (h x x).1
  rw [h0,zero_mul] at hi
  exact zero_ne_one hi

/-- The positive half works over all commutative coefficient rings. -/
theorem cycle_flagPass (k : Type u) [CommRing k] {c : ℕ}
    (h : CycleColouring src dst (3*c+2)) : FlagPass k src dst c 1 :=
  flagPass_of_tiles le_rfl (cycle_supplies_tiles k c h)

/-- The promise statement for the complete moving flags and port constraints.
The coefficient field is arbitrary and no representation of it is assumed. -/
theorem algebra_gap (k : Type u) [Field k] {c : ℕ} (hc : Odd c)
    [Nonempty V] (hloop : ∀ e, src e ≠ dst e) :
    (¬ FlagPass k src dst c 0) ∧
    (CycleColouring src dst (3*c+2) → FlagPass k src dst c 1) ∧
    (∀ s ≤ c, FlagPass k src dst c s → ThreeColouring src dst) :=
  ⟨no_zero_pass,cycle_flagPass k,
    fun _ hs h => two_moduli_force_three hc hs hloop (h.tiles hs)⟩

end Test


/-! ## Why the six common multiplication graphs determine the regular action -/
section Commutes
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Module k A]
    {D : Type w} [CommRing D] [Module k D]

def Inter (Q : A →ₗ[k] A) (a : A) : Prop := ∀ x, Q (a*x) = a * Q x

variable {Q : A →ₗ[k] A} {a b : A}

theorem Inter.one (Q : A →ₗ[k] A) : Inter Q 1 := by
  intro x
  rw [one_mul,one_mul]

theorem Inter.mul (ha : Inter Q a) (hb : Inter Q b) : Inter Q (a*b) := by
  intro x
  rw [mul_assoc,ha,hb,mul_assoc]

theorem Inter.add (ha : Inter Q a) (hb : Inter Q b) : Inter Q (a+b) := by
  intro x
  rw [add_mul,map_add,ha,hb,add_mul]

theorem Inter.smul [IsScalarTower k A A] (r : k) (ha : Inter Q a) : Inter Q (r • a) := by
  intro x
  rw [smul_mul_assoc,map_smul,ha,smul_mul_assoc]

theorem Inter.pow (ha : Inter Q a) (n : ℕ) : Inter Q (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one Q
  | succ n ih => rw [pow_succ]; exact ih.mul ha

/-- Commuting with the first projection splits off both factors. -/
theorem split_inter {q : A × D →ₗ[k] A × D} (hp : Inter q (1,0)) :
    ∃ Q₁ : A →ₗ[k] A, ∃ Q₂ : D →ₗ[k] D,
      (∀ x, q x = (Q₁ x.1,Q₂ x.2)) ∧
      (∀ t : A × D, Inter q t → Inter Q₁ t.1 ∧ Inter Q₂ t.2) := by
  let Q₁ := (LinearMap.fst k A D).comp (q.comp (LinearMap.inl k A D))
  let Q₂ := (LinearMap.snd k A D).comp (q.comp (LinearMap.inr k A D))
  have hq (x : A × D) : q x = (Q₁ x.1,Q₂ x.2) := by
    have hp' (x : A × D) : (1,0)*x = (x.1,0) := by apply Prod.ext <;> simp
    have h₁ : q (x.1,0) = ((q x).1,0) := by simpa only [hp'] using hp x
    have h₂ : q (0,x.2) = (0,(q x).2) := by
      have e : (0,x.2) = x - (x.1,0) := by apply Prod.ext <;> simp
      rw [e,map_sub,h₁]
      apply Prod.ext <;> simp
    have e₁ := congrArg Prod.fst h₁
    have e₂ := congrArg Prod.snd h₂
    exact Prod.ext e₁.symm e₂.symm
  refine ⟨Q₁,Q₂,hq,fun t ht => ⟨fun x => ?_,fun y => ?_⟩⟩
  · have he := ht (x,0)
    rw [hq,hq (x,0)] at he
    exact congrArg Prod.fst he
  · have he := ht (0,y)
    rw [hq,hq (0,y)] at he
    exact congrArg Prod.snd he

end Commutes

section Regular
variable {k : Type u} [Field k] {m c : ℕ}

/-- T and t on the two nested cyclic coordinates. -/
def genT (k : Type u) [Field k] (m : ℕ) : RingB k m := single 0 (single 1 1)
def gent (k : Type u) [Field k] (m : ℕ) : RingB k m := single 1 1

theorem regular_block [NeZero m] {Q : RingB k m →ₗ[k] RingB k m}
    (hT : Inter Q (genT k m)) (ht : Inter Q (gent k m)) (y : RingB k m) :
    Q y = Q 1 * y := by
  have hconst (a : RingT k m) : Inter Q (single 0 a) := by
    induction a using AddMonoidAlgebra.induction_on with
    | hM i =>
      have hpow : genT k m ^ i.val = single 0 (single i 1) := by
        simp [genT,nsmul_eq_mul]
      rw [← show genT k m ^ i.val = single 0 (of k (ZMod m) (.ofAdd i)) from hpow]
      exact hT.pow _
    | hadd a b ha hb => rw [single_add]; exact ha.add hb
    | hsmul r a ha => rw [← smul_single]; exact ha.smul _
  have hall (a : RingB k m) : Inter Q a := by
    induction a using AddMonoidAlgebra.induction_on with
    | hM i =>
      have hpow : gent k m ^ i.val = single i 1 := by simp [gent,nsmul_eq_mul]
      rw [← show gent k m ^ i.val = of (RingT k m) (ZMod m) (.ofAdd i) from hpow]
      exact ht.pow _
    | hadd a b ha hb => exact ha.add hb
    | hsmul r a ha =>
      have he : r • a = single 0 r * a := by
        apply coeff_injective
        apply Finsupp.ext
        intro i
        simp
      rw [he]
      exact (hconst _).mul ha
  rw [mul_comm]
  simpa only [mul_one] using hall y 1

/-- Four factor idempotents and the two simultaneous translations. -/
inductive Generator where
  | leftA
  | leftB
  | rightA
  | rightB
  | bigT
  | smallt

def both (k : Type u) [Field k] (c : ℕ) (g : ∀ n, RingB k n) : Core k c :=
  ((g _,g _),(g _,g _))

def multiplier (k : Type u) [Field k] (c : ℕ) (d : Generator) : Core k c :=
  match d with
  | .leftA  => ((1,0),(0,0))
  | .leftB  => ((0,1),(0,0))
  | .rightA => ((0,0),(1,0))
  | .rightB => ((0,0),(0,1))
  | .bigT   => both k c (genT k)
  | .smallt => both k c (gent k)

theorem regular_pair [NeZero m] {Q : PairB k m →ₗ[k] PairB k m}
    (hp : Inter Q (1,0)) (hT : Inter Q (genT k m,genT k m))
    (ht : Inter Q (gent k m,gent k m)) (y : PairB k m) : Q y = Q 1 * y := by
  obtain ⟨q,r,he,hi⟩ := split_inter hp
  rw [he,he 1]
  exact Prod.ext (regular_block (hi _ hT).1 (hi _ ht).1 y.1)
    (regular_block (hi _ hT).2 (hi _ ht).2 y.2)

theorem regular_core (hc : 0 < c) {Q : Core k c →ₗ[k] Core k c}
    (h : ∀ d, Inter Q (multiplier k c d)) (y : Core k c) : Q y = Q 1 * y := by
  have hp : Inter Q (1,0) := by
    have he : multiplier k c .leftA + multiplier k c .leftB = (1,0) := by
      simp [multiplier]
    rw [← he]
    exact (h _).add (h _)
  obtain ⟨q,r,he,hi⟩ := split_inter hp
  haveI : NeZero (3*c) := ⟨by omega⟩
  rw [he,he 1]
  exact Prod.ext (regular_pair (hi _ (h .leftA)).1 (hi _ (h .bigT)).1
    (hi _ (h .smallt)).1 y.1) (regular_pair (hi _ (h .rightA)).2
      (hi _ (h .bigT)).2 (hi _ (h .smallt)).2 y.2)

end Regular


/-! ## Common subspaces and the repeated sites
The actual tests at the first and last sites are expressed on their vectors.
A graph constraint has the form (x,Dx) ↦ (y,Dy). -/

abbrev Sites (k : Type u) [Field k] (c w : ℕ) := Fin (w+1) → Double k c
abbrev Op (k : Type u) [Field k] (c w : ℕ) := Sites k c w →ₗ[k] Sites k c w

section Site
variable {k : Type u} [Field k] {c w : ℕ}

structure Keeps (G : Op k c w) : Prop where
  site : ∀ i : Fin (w+1), ∀ p : Double k c, ∀ j, j ≠ i → G (Pi.single i p) j = 0
  left : ∀ a, (G (Pi.single 0 (a,0)) 0).2 = 0
  right : ∀ a, (G (Pi.single 0 (0,a)) 0).1 = 0
  diag : ∀ a, (G (Pi.single 0 (a,a)) 0).1 = (G (Pi.single 0 (a,a)) 0).2
  graph : ∀ d a, (G (Pi.single 0 (a,multiplier k c d * a)) 0).2 =
    multiplier k c d * (G (Pi.single 0 (a,multiplier k c d * a)) 0).1
  next : ∀ i : Fin w, ∀ p : Double k c,
    G (Pi.single i.castSucc p + Pi.single i.succ p) i.castSucc =
    G (Pi.single i.castSucc p + Pi.single i.succ p) i.succ

theorem Keeps.common {G : Op k c w} (h : Keeps G) :
    ∃ q : Double k c →ₗ[k] Double k c, ∀ x i, G x i = q (x i) := by
  let q : Double k c →ₗ[k] Double k c := (LinearMap.proj 0).comp
    (G.comp (LinearMap.single k (fun _ : Fin (w+1) => Double k c) 0))
  have hl (p : Double k c) (i : Fin (w+1)) : G (Pi.single i p) i = q p := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he : i.castSucc ≠ i.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have hx := h.next i p
      rw [map_add,Pi.add_apply,Pi.add_apply,h.site _ _ _ he,
        h.site _ _ _ (Ne.symm he),add_zero,zero_add] at hx
      exact hx.symm.trans ih
  have hsingle (p : Double k c) (i : Fin (w+1)) :
      G (Pi.single i p) = Pi.single i (q p) := by
    funext j
    by_cases he : j = i
    · subst j
      rw [Pi.single_eq_same,hl]
    · rw [Pi.single_eq_of_ne he,h.site _ _ _ he]
  refine ⟨q,?_⟩
  intro x i
  have he : x = ∑ j, (Pi.single j (x j) : Sites k c w) :=
      funext fun j => by rw [Finset.sum_apply,Fintype.sum_pi_single]
  calc
    G x i = G (∑ j, Pi.single j (x j)) i := congrArg (fun y => G y i) he
    _ = q (x i) := by
      rw [map_sum,Finset.sum_apply]
      simp_rw [hsingle]
      exact Fintype.sum_pi_single i (fun j => q (x j))

/-- Derivation of the common regular multiplier from the actual fixed tests. -/
theorem Keeps.regular (hc : 0 < c) {G : Op k c w} (h : Keeps G) :
    ∃ f : Core k c, ∀ x i, G x i = act f (x i) := by
  obtain ⟨q,hq⟩ := h.common
  have h₁ (a : Core k c) : (q (a,0)).2 = 0 := by
    simpa only [hq,Pi.single_eq_same] using h.left a
  have h₂ (a : Core k c) : (q (0,a)).1 = 0 := by
    simpa only [hq,Pi.single_eq_same] using h.right a
  have hd (a : Core k c) : (q (a,a)).1 = (q (a,a)).2 := by
    simpa only [hq,Pi.single_eq_same] using h.diag a
  let Q : Core k c →ₗ[k] Core k c := (LinearMap.fst k _ _).comp
    (q.comp (LinearMap.inl k _ _))
  have ql (a b : Core k c) : (q (a,b)).1 = Q a := by
    have he : (a,b) = (a,0) + (0,b) := by simp
    rw [he,map_add,Prod.fst_add,h₂,add_zero]
    rfl
  have qr (a b : Core k c) : (q (a,b)).2 = Q b := by
    have he : (a,b) = (a,0) + (0,b) := by simp
    have hx : (q (0,b)).2 = (q (b,b)).2 := by
      have hy : (b,b) = (b,0) + (0,b) := by simp
      rw [hy,map_add,Prod.snd_add,h₁,zero_add]
    rw [he,map_add,Prod.snd_add,h₁,zero_add,hx,←hd,ql]
  have hi (d : Generator) : Inter Q (multiplier k c d) := by
    intro a
    simpa only [hq,Pi.single_eq_same,ql,qr] using h.graph d a
  refine ⟨Q 1,?_⟩
  intro x i
  rw [hq]
  exact Prod.ext ((ql _ _).trans (regular_core hc hi _))
    ((qr _ _).trans (regular_core hc hi _))

/-- Actual comparison operator on all repeated sites. -/
def scale (w : ℕ) (f : Core k c) : Op k c w where
  toFun x i := act f (x i)
  map_add' x y := by
    funext i
    apply Prod.ext <;> simp [act,mul_add]
  map_smul' r x := by
    funext i
    apply Prod.ext <;> simp [act]

@[simp] theorem scale_apply (f : Core k c) (x : Sites k c w) (i : Fin (w+1)) :
    scale w f x i = act f (x i) := rfl

theorem scale_keeps (w : ℕ) (f : Core k c) : Keeps (scale w f) := by
  constructor
  · intro i p j h
    rw [scale_apply,Pi.single_eq_of_ne h]
    simp [act]
  · intro a
    simp [act]
  · intro a
    simp [act]
  · intro a
    simp [act]
  · intro d a
    simp only [scale_apply,Pi.single_eq_same,act]
    exact mul_left_comm _ _ _
  · intro i p
    have he : i.castSucc ≠ i.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [scale_apply,scale_apply,Pi.add_apply,Pi.add_apply,Pi.single_eq_same,
      Pi.single_eq_same,Pi.single_eq_of_ne he,Pi.single_eq_of_ne (Ne.symm he),
      add_zero,zero_add]

theorem keeps_iff (hc : 0 < c) {G : Op k c w} :
    Keeps G ↔ ∃ f : Core k c, G = scale w f := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h.regular hc
    exact ⟨f,LinearMap.ext fun x => funext (hf x)⟩
  · rintro ⟨f,rfl⟩
    exact scale_keeps _ _

end Site


/-! ## Equivalence with linear comparison operators on the separated local spaces -/
abbrev WireMap (k : Type u) [Field k] (c : ℕ) := Signal k c →ₗ[k] Signal k c

section Compare
variable {k : Type u} [Field k] {c s w : ℕ}

/-- A graph between the first copy at site zero and a port. -/
def Link (σ : Core k c → Signal k c) (G : Op k c w) (A : WireMap k c) : Prop :=
  ∀ a, A (σ a) = σ ((G (Pi.single 0 (a,0)) 0).1)

def ActsOnFlags (s : ℕ) (G H : Op k c w) : Prop :=
  ∀ i, i+s ≤ c → ∀ p,
    (Mflag i p → Nflag (i+s) (G (Pi.single (Fin.last w) p) (Fin.last w))) ∧
    (Nflag i p → Mflag (i+s) (H (Pi.single (Fin.last w) p) (Fin.last w)))

theorem act_flags_iff (w : ℕ) (f g : Core k c) :
    ActsOnFlags s (scale w f) (scale w g) ↔ Moves s f g := by
  simp only [ActsOnFlags,scale_apply,Pi.single_eq_same,Moves]

/-- Fiberwise linear multiplication on the port signal. -/
def wireScale (a : Signal k c) : WireMap k c where
  toFun x := a*x
  map_add' := mul_add a
  map_smul' r x := by simp

theorem scale_inverse (w : ℕ) {f g : Core k c} (h : f*g = 1) :
    Function.LeftInverse (scale w g) (scale w f) := by
  intro x
  funext i
  have h' : g*f = 1 := (mul_comm _ _).trans h
  apply Prod.ext <;> simp only [scale_apply,act,← mul_assoc,h',one_mul]

theorem wire_inverse {a b : Signal k c} (h : a*b = 1) :
    Function.LeftInverse (wireScale b) (wireScale a) := by
  intro x
  change b * (a*x) = x
  rw [←mul_assoc,mul_comm b a,h,one_mul]

theorem scale_mul_eq_one {f g : Core k c} (h : Function.LeftInverse (scale w g) (scale w f)) :
    f*g = 1 := by
  let x : Sites k c w := fun _ => (1,0)
  have he := congrArg Prod.fst (congrFun (h x) 0)
  change g * (f*1) = 1 at he
  rw [mul_one,mul_comm] at he
  exact he

theorem link_row (w : ℕ) (f : Core k c) : Link row (scale w f) (wireScale (row f)) := by
  intro a
  rw [scale_apply,Pi.single_eq_same]
  exact (row_mul _ _).symm

theorem link_col (w : ℕ) (d : Kind) (f : Core k c) :
    Link (column d) (scale w f) (wireScale (column d f)) := by
  intro a
  rw [scale_apply,Pi.single_eq_same]
  exact (column_mul _ _ _).symm

theorem Link.value {σ : Core k c → Signal k c} {f : Core k c} {A : WireMap k c}
    (hσ : σ 1 = 1) (h : Link σ (scale w f) A) : σ f = A 1 := by
  simpa only [scale_apply,Pi.single_eq_same,act,mul_one,hσ] using (h 1).symm

/-- Core inverse equations, both fixed-marker tests, both moving flags
and the links from the core to the horizontal and vertical maps. -/
structure Cell (s : ℕ) (d : Kind) (G H : Op k c w)
    (R R' D D' : WireMap k c) : Prop where
  keepsG : Keeps G
  keepsH : Keeps H
  inv : Function.LeftInverse H G
  rev : Function.LeftInverse G H
  moving : ActsOnFlags s G H
  horizG : Link row G R
  horizH : Link row H R'
  vertG : Link (column d) G D
  vertH : Link (column d) H D'
  rinv : Function.LeftInverse R' R
  rrev : Function.LeftInverse R R'
  dinv : Function.LeftInverse D' D
  drev : Function.LeftInverse D D'

theorem cell_scale (w : ℕ) (d : Kind) {f g : Core k c}
    (hi : f*g = 1) (hm : Moves s f g) :
    Cell s d (scale w f) (scale w g)
      (wireScale (row f)) (wireScale (row g))
      (wireScale (column d f)) (wireScale (column d g)) := by
  have hr : row f * row g = 1 := by rw [←row_mul,hi,row_one]
  have hd : column d f * column d g = 1 := by rw [←column_mul,hi,column_one]
  exact ⟨scale_keeps _ _,scale_keeps _ _,scale_inverse _ hi,
    scale_inverse _ ((mul_comm _ _).trans hi),(act_flags_iff _ _ _).mpr hm,
    link_row _ _,link_row _ _,link_col _ _ _,link_col _ _ _,
    wire_inverse hr,wire_inverse ((mul_comm _ _).trans hr),
    wire_inverse hd,wire_inverse ((mul_comm _ _).trans hd)⟩

variable {V : Type v} {E : Type z} {src dst : E → V}

/-- The same horizontal map on a whole row and the same vertical map on
a whole column. Each row pair and each column pair are mutual inverses.
Each cell can select its own hidden operators subject to the constraints. -/
def OperatorPass (k : Type u) [Field k] (src dst : E → V) (c w s : ℕ) : Prop :=
  ∃ R R' D D' : V → WireMap k c, ∀ x y, ∃ G H : Op k c w,
    Cell s (kind src dst x y) G H (R x) (R' x) (D y) (D' y)

theorem operator_iff (hc : 0 < c) :
    OperatorPass k src dst c w s ↔ FlagPass k src dst c s := by
  constructor
  · rintro ⟨R,R',D,D',h⟩
    have hex (x y : V) :
        ∃ f g : Core k c, row f = R x 1 ∧ column (kind src dst x y) f = D y 1 ∧
          f*g=1 ∧ Moves s f g := by
      obtain ⟨G,H,hc'⟩ := h x y
      obtain ⟨f,rfl⟩ := (keeps_iff hc).mp hc'.keepsG
      obtain ⟨g,rfl⟩ := (keeps_iff hc).mp hc'.keepsH
      exact ⟨f,g,hc'.horizG.value row_one,hc'.vertG.value (column_one _),
        scale_mul_eq_one hc'.inv,(act_flags_iff _ _ _).mp hc'.moving⟩
    choose f g hr hd hi hm using hex
    exact ⟨f,g,⟨fun x y z => (hr x y).trans (hr x z).symm,
              fun x y z => (hd x y).trans (hd z y).symm⟩, fun x y => ⟨hi x y,hm x y⟩⟩
  · rintro ⟨f,g,hfg,h⟩
    have hg := hfg.inverse (g := g) (fun x y => (h x y).1)
    refine ⟨fun x => wireScale (row (f x x)),fun x => wireScale (row (g x x)),
      fun y => wireScale (column (kind src dst y y) (f y y)),
      fun y => wireScale (column (kind src dst y y) (g y y)),?_⟩
    intro x y
    refine ⟨scale w (f x y),scale w (g x y),?_⟩
    dsimp only
    rw [hfg.1 x x y,hg.1 x x y,hfg.2 y y x,hg.2 y y x]
    exact cell_scale _ _ (h x y).1 (h x y).2

theorem operator_gap (k : Type u) [Field k] {c : ℕ} (w : ℕ) (hc : Odd c)
    [Nonempty V] (hloop : ∀ e, src e ≠ dst e) :
    (¬ OperatorPass k src dst c w 0) ∧
    (CycleColouring src dst (3*c+2) → OperatorPass k src dst c w 1) ∧
    (∀ s ≤ c, OperatorPass k src dst c w s → ThreeColouring src dst) := by
  have hpos : 0 < c := by have := Nat.odd_iff.mp hc; omega
  simp only [operator_iff hpos]
  exact algebra_gap k hc hloop

end Compare


/-! ## Full local matrices and adjacent-square transfer

The ambient coordinates in order are (repeated sites, (west,south),
(east,north)).  Eastern and northern inputs may respectively produce an
additional component in the west and south summands. These are the two
unseen shears of the quotient tests. -/

abbrev Ambient (k : Type u) [Field k] (c w : ℕ) :=
  Sites k c w × (Signal k c × Signal k c) × (Signal k c × Signal k c)
abbrev Total (k : Type u) [Field k] (c w : ℕ) := Ambient k c w →ₗ[k] Ambient k c w

section Geometry
variable {k : Type u} [Field k] {c w s n : ℕ}

/-- Coordinate transfers across horizontal and vertical tile boundaries. -/
def Jx (x : Ambient k c w) : Ambient k c w := (0,(x.2.2.1,0),0)
def Jy (x : Ambient k c w) : Ambient k c w := (0,(0,x.2.2.2),0)

theorem two_crossings (x : Ambient k c w) :
    Jx (Jx x) = 0 ∧ Jx (Jy x) = 0 ∧ Jy (Jx x) = 0 ∧ Jy (Jy x) = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

def coreMap (G : Total k c w) : Op k c w :=
  (LinearMap.fst k _ _).comp (G.comp (LinearMap.inl k _ _))

/-- The coordinate shape enforced by the static coordinate subspaces and
quotients. In particular the last two pieces need not be diagonal. -/
structure Shape (G : Total k c w) : Prop where
  central : ∀ x, G (x,0) = (coreMap G x,0)
  west : ∀ a, ∃ b, G (0,(a,0),0) = (0,(b,0),0)
  south : ∀ a, ∃ b, G (0,(0,a),0) = (0,(0,b),0)
  east : ∀ a, ∃ b d, G (0,0,(a,0)) = (0,(b,0),(d,0))
  north : ∀ a, ∃ b d, G (0,0,(0,a)) = (0,(0,b),(0,d))

/-- Static tests after restriction to the southwest sector and the
northwest/southeast quotients. The right sides are images under the three
explicit evaluation maps, not chosen independent row/column values. -/
structure Static (d : Kind) (G : Total k c w) : Prop where
  shape : Shape G
  keeps : Keeps (coreMap G)
  west : ∀ a, (G (0,(row a,0),0)).2.1.1 =
    row ((coreMap G (Pi.single 0 (a,0)) 0).1)
  south : ∀ a, (G (0,(0,column d a),0)).2.1.2 =
    column d ((coreMap G (Pi.single 0 (a,0)) 0).1)
  east : ∀ a, (G (0,0,(row a,0))).2.2.1 =
    row ((coreMap G (Pi.single 0 (a,0)) 0).1)
  north : ∀ a, (G (0,0,(0,column d a))).2.2.2 =
    column d ((coreMap G (Pi.single 0 (a,0)) 0).1)

/-- One fold for each row and column boundary, in the actual order of the cells. -/
def Crosses (G : Fin (n+1) → Fin (n+1) → Total k c w) : Prop :=
  (∀ x (i : Fin n) p, G x i.succ (Jx p) = Jx (G x i.castSucc p)) ∧
  (∀ y (i : Fin n) p, G i.succ y (Jy p) = Jy (G i.castSucc y p))

theorem neighbour_constant {A : Type v} {a : Fin (n+1) → A}
    (ha : ∀ i : Fin n, a i.castSucc = a i.succ) (i j : Fin (n+1)) : a i = a j := by
  have h₀ (l : Fin (n+1)) : a 0 = a l := by
    induction l using Fin.induction with
    | zero => rfl
    | succ l ih => exact ih.trans (ha l)
  exact (h₀ i).symm.trans (h₀ j)

variable {E : Type v} {src dst : E → Fin (n+1)}

def MatrixPass (k : Type u) [Field k] (src dst : E → Fin (n+1)) (c w s : ℕ) : Prop :=
  ∃ G H : Fin (n+1) → Fin (n+1) → Total k c w,
    Crosses G ∧ Crosses H ∧ ∀ x y,
      Static (kind src dst x y) (G x y) ∧ Static (kind src dst x y) (H x y) ∧
      Function.LeftInverse (H x y) (G x y) ∧ Function.LeftInverse (G x y) (H x y) ∧
      ActsOnFlags s (coreMap (G x y)) (coreMap (H x y))

theorem consistent_of_crosses {G : Fin (n+1) → Fin (n+1) → Total k c w}
    {f : Fin (n+1) → Fin (n+1) → Core k c}
    (h : ∀ x y, Static (kind src dst x y) (G x y))
    (hc : Crosses G) (hf : ∀ x y, coreMap (G x y) = scale w (f x y)) :
    Consistent src dst f := by
  constructor
  · intro x y z
    apply neighbour_constant (a := fun j => row (f x j)) _ y z
    intro i
    have hL := (h x i.castSucc).east 1
    have hR := (h x i.succ).west 1
    have hJ := congrArg (fun t : Ambient k c w => t.2.1.1)
      (hc.1 x i (0,0,(1,0)))
    simp only [hf,scale_apply,Pi.single_eq_same,act,mul_one,row_one] at hL hR
    exact hL.symm.trans (hJ.symm.trans hR)
  · intro x y z
    apply neighbour_constant (a := fun i => column (kind src dst i y) (f i y)) _ x z
    intro i
    have hL := (h i.castSucc y).north 1
    have hR := (h i.succ y).south 1
    have hJ := congrArg (fun t : Ambient k c w => t.2.1.2)
      (hc.2 y i (0,0,(0,1)))
    simp only [hf,scale_apply,Pi.single_eq_same,act,mul_one,column_one] at hL hR
    exact hL.symm.trans (hJ.symm.trans hR)

theorem MatrixPass.flags (hc : 0 < c) (h : MatrixPass k src dst c w s) :
    FlagPass k src dst c s := by
  obtain ⟨G,H,hG,_,hcells⟩ := h
  choose f hf using fun x y => (keeps_iff hc).mp (hcells x y).1.keeps
  choose g hg using fun x y => (keeps_iff hc).mp (hcells x y).2.1.keeps
  refine ⟨f,g,consistent_of_crosses (fun x y => (hcells x y).1) hG hf,?_⟩
  intro x y
  obtain ⟨h₁,_,hi,_,hm⟩ := hcells x y
  have hinv : Function.LeftInverse (coreMap (H x y)) (coreMap (G x y)) := by
    intro u
    have he := hi (u,0)
    rw [h₁.shape.central] at he
    exact congrArg Prod.fst he
  rw [hf,hg] at hm hinv
  exact ⟨scale_mul_eq_one hinv,(act_flags_iff _ _ _).mp hm⟩

/-- Realize the port comparisons by a block diagonal operator. -/
def pack (P : Op k c w) (R D : WireMap k c) : Total k c w where
  toFun x := (P x.1,(R x.2.1.1,D x.2.1.2),(R x.2.2.1,D x.2.2.2))
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    rfl
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul]
    rfl

theorem pack_core (P : Op k c w) (R D : WireMap k c) : coreMap (pack P R D) = P := by
  apply LinearMap.ext
  intro x
  rfl

theorem pack_shape (P : Op k c w) (R D : WireMap k c) : Shape (pack P R D) := by
  constructor
  · intro x
    rw [pack_core]
    simp [pack]
  · intro a
    exact ⟨R a,by simp [pack]⟩
  · intro a
    exact ⟨D a,by simp [pack]⟩
  · intro a
    exact ⟨0,R a,by simp [pack]⟩
  · intro a
    exact ⟨0,D a,by simp [pack]⟩

theorem pack_static {d : Kind} {P : Op k c w} {R D : WireMap k c}
    (hp : Keeps P) (hr : Link row P R) (hd : Link (column d) P D) :
    Static d (pack P R D) := by
  constructor
  · exact pack_shape _ _ _
  · rwa [pack_core]
  · rw [pack_core]
    exact hr
  · rw [pack_core]
    exact hd
  · rw [pack_core]
    exact hr
  · rw [pack_core]
    exact hd

theorem pack_inverse {P Q : Op k c w} {R D R' D' : WireMap k c}
    (hi : Function.LeftInverse Q P) (hr : Function.LeftInverse R' R)
    (hd : Function.LeftInverse D' D) : Function.LeftInverse (pack Q R' D') (pack P R D) := by
  rintro ⟨u,⟨a,b⟩,⟨d,e⟩⟩
  exact Prod.ext (hi u) (Prod.ext (Prod.ext (hr a) (hd b)) (Prod.ext (hr d) (hd e)))

theorem pack_crosses (P : Fin (n+1) → Fin (n+1) → Op k c w)
    (R D : Fin (n+1) → WireMap k c) :
    Crosses (fun x y => pack (P x y) (R x) (D y)) := by
  constructor
  · intro x i p
    simp [Jx,pack]
  · intro y i p
    simp [Jy,pack]

theorem OperatorPass.matrices (h : OperatorPass k src dst c w s) :
    MatrixPass k src dst c w s := by
  obtain ⟨R,R',D,D',h⟩ := h
  choose G H hGH using h
  refine ⟨fun x y => pack (G x y) (R x) (D y),fun x y => pack (H x y) (R' x) (D' y),
    pack_crosses _ _ _,pack_crosses _ _ _,?_⟩
  intro x y
  have hxy := hGH x y
  exact ⟨pack_static hxy.keepsG hxy.horizG hxy.vertG,
    pack_static hxy.keepsH hxy.horizH hxy.vertH,
    pack_inverse hxy.inv hxy.rinv hxy.dinv,pack_inverse hxy.rev hxy.rrev hxy.drev,
    by simpa only [pack_core] using hxy.moving⟩

theorem matrix_iff (hc : 0 < c) :
    MatrixPass k src dst c w s ↔ FlagPass k src dst c s :=
  ⟨MatrixPass.flags hc,fun h => ((operator_iff hc).mpr h).matrices⟩

theorem matrix_gap (k : Type u) [Field k] (w : ℕ) (hc : Odd c)
    (hloop : ∀ e, src e ≠ dst e) :
    (¬ MatrixPass k src dst c w 0) ∧
    (CycleColouring src dst (3*c+2) → MatrixPass k src dst c w 1) ∧
    (∀ s ≤ c, MatrixPass k src dst c w s → ThreeColouring src dst) := by
  have hpos : 0 < c := by have := Nat.odd_iff.mp hc; omega
  simp only [matrix_iff hpos]
  exact algebra_gap k hc hloop

end Geometry


/-! ## Blindness of the prescribed local tests at bounded width -/

section Width
variable {k : Type u} [Field k] {c w : ℕ}

def flip (i : Fin w) : Op k c w where
  toFun x j := if i.val < j.val then (x j).swap else x j
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> rfl
  map_smul' r x := by
    funext j
    simp only [Pi.smul_apply]
    split_ifs <;> rfl

theorem flip_apply (i : Fin w) (x : Sites k c w) (j : Fin (w+1)) :
    flip i x j = if i.val < j.val then (x j).swap else x j := rfl

theorem flip_involutive (i : Fin w) :
    Function.Involutive (flip (k := k) (c := c) i) := by
  intro x
  funext j
  rw [flip_apply,flip_apply]
  split_ifs <;> rfl

theorem flip_single (i : Fin w) (j : Fin (w+1)) (p : Double k c) :
    flip i (Pi.single j p) = Pi.single j (if i.val < j.val then p.swap else p) := by
  funext l
  rw [flip_apply]
  by_cases h : l = j
  · subst l
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h]
    split_ifs <;> rfl

theorem flip_next (i j : Fin w) (hne : j ≠ i) (p : Double k c) :
    ∃ q, flip i (Pi.single j.castSucc p + Pi.single j.succ p) =
      Pi.single j.castSucc q + Pi.single j.succ q := by
  have h : i.val < j.succ.val ↔ i.val < j.castSucc.val := by
    simp only [Fin.val_succ,Fin.val_castSucc]
    omega
  rw [map_add,flip_single,flip_single]
  simp only [h]
  exact ⟨_,rfl⟩

/-- The element none records the moving arm. The other w elements record
the w comparison markers between consecutive sites. A whole site and
all tests supported at site zero are harmless, and are kept unconditionally. -/
structure Invisible (S : Finset (Option (Fin w))) (G : Op k c w) : Prop where
  involution : Function.Involutive G
  keepsSites : ∀ j p, ∃ q, G (Pi.single j p) = Pi.single j q
  fixesFirst : ∀ p, G (Pi.single 0 p) = Pi.single 0 p
  keepsNext : ∀ i : Fin w, some i ∈ S → ∀ p, ∃ q,
    G (Pi.single i.castSucc p + Pi.single i.succ p) =
      Pi.single i.castSucc q + Pi.single i.succ q
  swapsLast : none ∈ S → ∀ p, G (Pi.single (Fin.last w) p) =
    Pi.single (Fin.last w) p.swap

theorem invisible_involution (k : Type u) [Field k] (c : ℕ)
    (S : Finset (Option (Fin w))) (hs : S.card ≤ w) :
    ∃ G : Op k c w, Invisible S G := by
  by_cases h : none ∈ S
  · have hex : ∃ x : Option (Fin w), x ∉ S := by
      by_contra! hh
      have he : S = Finset.univ := Finset.eq_univ_of_forall hh
      rw [he,Finset.card_univ,Fintype.card_option,Fintype.card_fin] at hs
      omega
    obtain ⟨_|j,hj⟩ := hex
    · exact False.elim (hj h)
    refine ⟨flip j,flip_involutive _,fun l p => ⟨_,flip_single _ _ _⟩,?_,?_,?_⟩
    · intro p
      rw [flip_single,if_neg (by simp)]
    · intro i hi p
      exact flip_next j i (fun he => hj (he ▸ hi)) p
    · intro _ p
      rw [flip_single,if_pos (by simp)]
  · refine ⟨LinearMap.id,fun _ => rfl,fun _ p => ⟨p,rfl⟩,fun _ => rfl,
      fun _ _ p => ⟨p,rfl⟩,fun hn => False.elim (h hn)⟩

theorem Invisible.flags {S : Finset (Option (Fin w))} {G : Op k c w}
    (h : Invisible S G) (hm : none ∈ S) :
    ActsOnFlags 0 G G := by
  intro i _ p
  rw [h.swapsLast hm,Pi.single_eq_same,Nat.add_zero]
  exact ⟨fun hp => ⟨hp.2,hp.1⟩,fun hp => ⟨hp.2,hp.1⟩⟩

theorem Invisible.links {S : Finset (Option (Fin w))} {G : Op k c w}
    (h : Invisible S G) (σ : Core k c → Signal k c) : Link σ G LinearMap.id := by
  intro x
  rw [h.fixesFirst,Pi.single_eq_same]
  rfl

end Width


/-! ## The scalar part and the square-zero shears of unshifted maps -/
section Endomorphism
variable {k : Type u} [Field k] {c w n : ℕ}

def sectionPorts (x : Signal k c) : Core k c :=
  ((single 0 x.1,single 0 x.1),(single 0 x.2,single 0 x.2))

theorem section_row (x : Signal k c) : row (sectionPorts x) = x := by
  simp [row,horiz,sectionPorts]

theorem section_column (d : Kind) (x : Signal k c) : column d (sectionPorts x) = x := by
  have he (m : ℕ) (y : RingT k m) : beta (single (0 : ZMod m) y) = y := by
    rw [beta_single]
    exact mul_one _
  cases d <;> simp [column,vert,sectionPorts,he]

theorem lower_scalar (a : k) (m : ℕ) : lowerScalar a m = a • (1 : RingB k m) := by
  change single (0 : ZMod m) (single (0 : ZMod m) a) =
    a • single (0 : ZMod m) (single (0 : ZMod m) (1:k))
  rw [smul_single,smul_single,smul_eq_mul,mul_one]

theorem full_scalar (a : k) (c : ℕ) : scalar a c = a • (1 : Core k c) :=
  Prod.ext (Prod.ext (lower_scalar a _) (lower_scalar a _))
    (Prod.ext (lower_scalar a _) (lower_scalar a _))

theorem scalar_section (a : k) (c : ℕ) : scalar a c = sectionPorts (a • (1 : Signal k c)) := by
  have h (m : ℕ) : single (0 : ZMod m) a = a • (1 : RingT k m) := by
    change single (0 : ZMod m) a = a • single (0 : ZMod m) (1:k)
    rw [smul_single,smul_eq_mul,mul_one]
  simp only [scalar,lowerScalar,sectionPorts,Prod.smul_fst,Prod.smul_snd,Prod.fst_one,
    Prod.snd_one,h]

theorem scale_scalar (a : k) (x : Sites k c w) : scale w (scalar a c) x = a • x := by
  funext i
  rw [scale_apply,full_scalar]
  apply Prod.ext <;> simp only [act,smul_mul_assoc,one_mul,Pi.smul_apply,
    Prod.smul_fst,Prod.smul_snd]

/-- It is enough to test the initial scalar line, in the appropriate copy.
This is necessary for preserving the whole moving flag at delay zero. -/
def SelfInitial (G : Op k c w) : Prop :=
  EvenPart 0 (G (Pi.single (Fin.last w) (1,0)) (Fin.last w)).1 ∨
  EvenPart 0 (G (Pi.single (Fin.last w) (0,1)) (Fin.last w)).2

theorem forced_scalar (hc : 0 < c) {G : Op k c w} (h : Keeps G)
    (hm : SelfInitial G) : ∃ a : k, G = scale w (scalar a c) := by
  obtain ⟨f,rfl⟩ := (keeps_iff hc).mp h
  have he : EvenPart 0 f := by
    simpa only [SelfInitial,scale_apply,Pi.single_eq_same,act,mul_one,or_self] using hm
  rw [EvenPart,if_pos rfl] at he
  obtain ⟨a,rfl⟩ := he
  exact ⟨a,rfl⟩

theorem Static.diagonal_values {G : Total k c w} {d : Kind} {a : k} (h : Static d G)
    (hG : coreMap G = scale w (scalar a c)) (x : Signal k c) :
    (G (0,(x,0),0)).2.1.1 = a • x ∧ (G (0,(0,x),0)).2.1.2 = a • x ∧
    (G (0,0,(x,0))).2.2.1 = a • x ∧ (G (0,0,(0,x))).2.2.2 = a • x := by
  have h₁ := h.west (sectionPorts x)
  have h₂ := h.south (sectionPorts x)
  have h₃ := h.east (sectionPorts x)
  have h₄ := h.north (sectionPorts x)
  simp only [hG,scale_apply,Pi.single_eq_same,act,row_mul,column_mul,section_row,
    section_column,scalar_section,smul_mul_assoc,one_mul] at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- The difference from a scalar map has output only in the two input ports
and kills any vector supported outside the two output ports. -/
def Shear (G : Total k c w) : Prop :=
  ∀ x, (G x).1 = 0 ∧ (G x).2.2 = 0 ∧ (x.2.2 = 0 → G x = 0)

theorem Shear.zero_product {G H : Total k c w} (hG : Shear G) (hH : Shear H) :
    G.comp H = 0 := by
  apply LinearMap.ext
  intro x
  exact (hG (H x)).2.2 (hH x).2.1

theorem Static.shears {G : Total k c w} {d : Kind} {a : k} (h : Static d G)
    (hG : coreMap G = scale w (scalar a c)) : Shear (G - a • LinearMap.id) := by
  rintro ⟨u,⟨b,e⟩,⟨x,y⟩⟩
  have h₀ := h.shape.central u
  rw [hG,scale_scalar] at h₀
  obtain ⟨b',hb⟩ := h.shape.west b
  obtain ⟨e',he⟩ := h.shape.south e
  obtain ⟨p,x',hx⟩ := h.shape.east x
  obtain ⟨q,y',hy⟩ := h.shape.north y
  have hb' := (h.diagonal_values hG b).1
  have he' := (h.diagonal_values hG e).2.1
  have hx' := (h.diagonal_values hG x).2.2.1
  have hy' := (h.diagonal_values hG y).2.2.2
  rw [hb] at hb'
  rw [he] at he'
  rw [hx] at hx'
  rw [hy] at hy'
  dsimp only at hb' he' hx' hy'
  have heq : ((u,(b,e),(x,y)) : Ambient k c w) =
      (u,0) + (0,(b,0),0) + (0,(0,e),0) + (0,0,(x,0)) + (0,0,(0,y)) := by simp
  have eval : G (u,(b,e),(x,y)) = (a • u,(a • b+p,a • e+q),(a • x,a • y)) := by
    rw [heq,map_add,map_add,map_add,map_add,h₀,hb,he,hx,hy,hb',he',hx',hy']
    simp
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,eval]
  refine ⟨by simp,by simp,?_⟩
  intro hzero
  have hx₀ := congrArg Prod.fst hzero
  have hy₀ := congrArg Prod.snd hzero
  change x = 0 at hx₀
  change y = 0 at hy₀
  subst x
  subst y
  have hp : p = 0 := by
    have e₀ := congrArg (fun v : Ambient k c w => v.2.1.1) hx.symm
    change p = (G 0).2.1.1 at e₀
    simpa using e₀
  have hq : q = 0 := by
    have e₀ := congrArg (fun v : Ambient k c w => v.2.1.2) hy.symm
    change q = (G 0).2.1.2 at e₀
    simpa using e₀
  simp [hp,hq]


variable {E : Type v} {src dst : E → Fin (n+1)}

theorem common_shear (hc : 0 < c) {G : Fin (n+1) → Fin (n+1) → Total k c w}
    (h : ∀ x y, Static (kind src dst x y) (G x y)) (hj : Crosses G)
    (hm : ∀ x y, SelfInitial (coreMap (G x y))) :
    ∃ a : k, ∀ x y, Shear (G x y - a • LinearMap.id) := by
  choose a ha using fun x y => forced_scalar hc (h x y).keeps (hm x y)
  have ht := consistent_of_crosses h hj ha
  have hr (x y z : Fin (n+1)) : a x y = a x z := by
    have he := ht.1 x y z
    simp only [scalar_section,section_row] at he
    exact smul_left_injective k (one_ne_zero : (1 : Signal k c) ≠ 0) he
  have hv (x y z : Fin (n+1)) : a x y = a z y := by
    have he := ht.2 x y z
    simp only [scalar_section,section_column] at he
    exact smul_left_injective k (one_ne_zero : (1 : Signal k c) ≠ 0) he
  refine ⟨a 0 0,fun x y => ?_⟩
  rw [← hv x 0 0,← hr x y 0]
  exact (h x y).shears (ha x y)

/-- Classification of the idempotents of the unshifted matrix problem. -/
theorem idempotent_dichotomy (hc : 0 < c) {G : Fin (n+1) → Fin (n+1) → Total k c w}
    (h : ∀ x y, Static (kind src dst x y) (G x y)) (hj : Crosses G)
    (hm : ∀ x y, SelfInitial (coreMap (G x y)))
    (hi : ∀ x y, (G x y).comp (G x y) = G x y) :
    (∀ x y, G x y = 0) ∨ (∀ x y, G x y = LinearMap.id) := by
  obtain ⟨a,ha⟩ := common_shear hc h hj hm
  have eqcore (x y : Fin (n+1)) (p : Ambient k c w) : (G x y p).1 = a • p.1 := by
    have he := (ha x y p).1
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      Prod.fst_sub,Prod.smul_fst] at he
    exact sub_eq_zero.mp he
  have haa : a*a = a := by
    let p : Ambient k c w := (fun _ => (1,0),0)
    have he := congrArg (fun q : Total k c w => (q p).1) (hi 0 0)
    change (G 0 0 (G 0 0 p)).1 = (G 0 0 p).1 at he
    rw [eqcore,eqcore,←mul_smul] at he
    have hp : p.1 ≠ 0 := by
      intro hh
      exact (one_ne_zero : (1 : Core k c) ≠ 0) (congrArg Prod.fst (congrFun hh 0))
    exact smul_left_injective k hp he
  have heq : a * (a-1) = 0 := by rw [mul_sub,haa,mul_one,sub_self]
  rw [mul_eq_zero,sub_eq_zero] at heq
  have calc0 (x y : Fin (n+1)) (p : Ambient k c w) :
      G x y p - a • G x y p - a • (G x y p - a • p) = 0 := by
    have he := congrArg (fun q : Total k c w => q p) ((ha x y).zero_product (ha x y))
    have hid : G x y (G x y p) = G x y p := congrArg (fun q : Total k c w => q p) (hi x y)
    change G x y (G x y p - a • p) - a • (G x y p - a • p) = 0 at he
    rw [map_sub,map_smul,hid] at he
    exact he
  rcases heq with hzero|hone
  · left
    intro x y
    apply LinearMap.ext
    intro p
    have he := calc0 x y p
    rw [hzero,zero_smul,sub_zero,zero_smul,sub_zero] at he
    exact he
  · right
    intro x y
    apply LinearMap.ext
    intro p
    have he := calc0 x y p
    change G x y p = p
    simpa only [hone,one_smul,sub_self,zero_sub,neg_eq_zero,sub_eq_zero] using he

end Endomorphism


/-! ## Exact local dimension, independent of the number of graph vertices -/
section Dimensions

variable (k : Type u) [Field k] (m : ℕ) [NeZero m]

theorem ringT_dim : Module.finrank k (RingT k m) = m := by
  exact (AddMonoidAlgebra.coeffLinearEquiv k).finrank_eq.trans
    ((Module.finrank_finsupp_self k).trans (ZMod.card m))

theorem ringT_finite : FiniteDimensional k (RingT k m) :=
  FiniteDimensional.of_injective (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
    (AddMonoidAlgebra.coeffLinearEquiv k).injective

theorem ringB_dim : Module.finrank k (RingB k m) = m*m := by
  haveI := ringT_finite k m
  refine (AddMonoidAlgebra.coeffLinearEquiv k).finrank_eq.trans ?_
  refine (Finsupp.linearEquivFunOnFinite k (RingT k m) (ZMod m)).finrank_eq.trans ?_
  simp only [Module.finrank_pi_fintype,ringT_dim,ZMod.card,Finset.sum_const,
    Finset.card_univ,smul_eq_mul]

theorem ringB_finite : FiniteDimensional k (RingB k m) := by
  haveI := ringT_finite k m
  exact FiniteDimensional.of_injective (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
    (AddMonoidAlgebra.coeffLinearEquiv k).injective

variable {c : ℕ} (w : ℕ)

theorem ambient_finite (hc : 0 < c) : FiniteDimensional k (Ambient k c w) := by
  haveI : NeZero (3*c) := ⟨by omega⟩
  haveI := ringT_finite k (3*c)
  haveI := ringT_finite k (3*c+2)
  haveI := ringB_finite k (3*c)
  haveI := ringB_finite k (3*c+2)
  unfold Ambient Signal Sites Double Core PairB
  infer_instance

theorem ambient_dim (hc : 0 < c) :
    Module.finrank k (Ambient k c w) =
      4*(w+1)*((3*c)^2+(3*c+2)^2)+4*(6*c+2) := by
  haveI : NeZero (3*c) := ⟨by omega⟩
  haveI := ringT_finite k (3*c)
  haveI := ringT_finite k (3*c+2)
  haveI := ringB_finite k (3*c)
  haveI := ringB_finite k (3*c+2)
  unfold Ambient Signal Sites Double Core PairB
  simp only [Module.finrank_prod,Module.finrank_pi_fintype,ringB_dim,ringT_dim,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

end Dimensions


/-! ## Ring-valued witnesses

Only one projected component over the algebraic closure of one residue
field is needed.  This section concerns the equations for multipliers
and port evaluations, not an assertion of arbitrary geometric
realizability for modules over a ring. -/

section Rings
variable {k : Type u} [CommRing k] {L : Type z} [Field L]
    {V : Type v} {E : Type w} {src dst : E → V} {m s c : ℕ}

/-- A unital map into a field of admissible characteristic suffices. -/
theorem tiles_residue_hom (ι : k →+* L) (hloop : ∀ e, src e ≠ dst e)
    (hm : Odd m) (hs : 2*s < m) (hk : (m:L) ≠ 0)
    (h : Tiles k src dst m s) : HomTo src dst m s := by
  obtain ⟨a,ha⟩ := tiles_iff_grid.mp h
  let j := (algebraMap L (AlgebraicClosure L)).comp ι
  haveI : NeZero (m : L) := ⟨hk⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure L) m
  have hp := hζ.isUnit_unit (by omega)
  let χ := charOf hp
  apply ratios_to_hom χ (charOf_injective hp) (fun x => atChar j χ (a x))
  intro e
  obtain ⟨f,g,hfg,hf,hg,hu,hv⟩ := ha (src e) (dst e)
  rw [edge_kind src dst hloop e] at hv
  change alpha f.1 = a (src e) at hu
  change beta f.1 = a (dst e) at hv
  rw [← hu,← hv]
  exact short_ports j χ hm hs hf.1 hg.1 (congrArg Prod.fst hfg)

theorem ring_flag_implies_three [Nontrivial k] (hc : Odd c) (hs : s ≤ c)
    (hloop : ∀ e, src e ≠ dst e) (h : FlagPass k src dst c s) :
    ThreeColouring src dst := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal k
  letI : Field (k ⧸ I) := Ideal.Quotient.field I
  let ι := Ideal.Quotient.mk I
  have hp := Nat.odd_iff.mp hc
  have hm : Odd (3*c) := Nat.odd_iff.mpr (by omega)
  obtain ⟨ht,hu⟩ := h.tiles hs
  rcases choose_modulus (k ⧸ I) hm with h₁|h₂
  · exact hom_three_colour hm (by omega) (tiles_residue_hom ι hloop hm (by omega) h₁ ht)
  · have hm' : Odd (3*c+2) := Nat.odd_iff.mpr (by omega)
    exact hom_three_colour hm' (by omega) (tiles_residue_hom ι hloop hm' (by omega) h₂ hu)

theorem ring_algebra_gap (K : Type u) [CommRing K] [Nontrivial K] [Nonempty V]
    (hc : Odd c) (hloop : ∀ e, src e ≠ dst e) :
    (¬ FlagPass K src dst c 0) ∧
    (CycleColouring src dst (3*c+2) → FlagPass K src dst c 1) ∧
    (∀ s ≤ c, FlagPass K src dst c s → ThreeColouring src dst) :=
  ⟨no_zero_pass,cycle_flagPass K,fun _ hs h => ring_flag_implies_three hc hs hloop h⟩

end Rings


/-! ## Exact characterization outside one set of residual characteristics

Every short odd step is an odd walk along the cycle. Folding a backtrack
preserves a walk of the same length, even if several steps cancel. -/

section Exact
variable {k : Type u} [Field k] {V : Type v} {E : Type w}
    {src dst : E → V} {m n c w s : ℕ}

theorem fold_walk (x : ZMod (m+2)) (n : ℕ) :
    ∃ r : ℤ, -(n:ℤ) ≤ r ∧ r ≤ n ∧ r%2 = (n:ℤ)%2 ∧
      fold m (x+(n : ZMod (m+2))) - fold m x = (r : ZMod m) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨r,h₁,h₂,h₃,hr⟩ := ih
    have hsub :
        fold m (x+(↑(n+1 : ℕ) : ZMod (m+2))) - fold m x =
          (fold m (x+(n : ZMod (m+2))+1) - fold m (x+(n : ZMod (m+2)))) + (fold m (x+(n : ZMod (m+2))) - fold m x) := by
      rw [Nat.cast_succ,←add_assoc,sub_add_sub_cancel]
    rcases fold_succ (x+(n : ZMod (m+2))) with h|h
    · refine ⟨1+r,by omega,by omega,by omega,?_⟩
      rw [hsub,h,hr,Int.cast_add,Int.cast_one]
    · refine ⟨-1+r,by omega,by omega,by omega,?_⟩
      rw [hsub,h,hr,Int.cast_add,Int.cast_neg,Int.cast_one]

theorem fold_step {x y : ZMod (m+2)} {d : ℤ}
    (hd : Step s d) (he : (d : ZMod (m+2)) = y-x) :
    ∃ r, Step s r ∧ (r : ZMod m) = fold m y - fold m x := by
  unfold Step at *
  by_cases h : 0 ≤ d
  · obtain ⟨r,h₁,h₂,h₃,hr⟩ := fold_walk x d.toNat
    have hx : x+(↑d.toNat : ZMod (m+2)) = y := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg h,he,add_sub_cancel]
    rw [hx] at hr
    exact ⟨r,by omega,hr.symm⟩
  · obtain ⟨r,h₁,h₂,h₃,hr⟩ := fold_walk y (-d).toNat
    have hy : y+(↑(-d).toNat : ZMod (m+2)) = x := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,he,neg_sub,add_sub_cancel]
    rw [hy] at hr
    exact ⟨-r,by omega,by rw [Int.cast_neg,←hr,neg_sub]⟩

theorem fold_hom (h : HomTo src dst (m+2) s) : HomTo src dst m s := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun x => fold m (a x),fun e => ?_⟩
  obtain ⟨d,hd,he⟩ := ha e
  exact fold_step hd he

theorem flagpass_exact (hc : Odd c) (hs : 1 ≤ s) (hb : s ≤ c)
    (hloop : ∀ e, src e ≠ dst e) (hnz : (↑(3*c+2 : ℕ) : k) ≠ 0) :
    FlagPass k src dst c s ↔ HomTo src dst (3*c+2) s := by
  have hm : Odd (3*c+2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hc; omega)
  exact ⟨fun h => tiles_to_hom hloop hm (by omega) hnz (h.tiles hb).2,
      fun h => flagPass_of_tiles hs ⟨hom_to_tiles k hs (fold_hom h),hom_to_tiles k hs h⟩⟩

theorem matrix_exact {a b : E → Fin (n+1)} (hc : Odd c) (hs : 1 ≤ s) (hb : s ≤ c)
    (hloop : ∀ e, a e ≠ b e) (hnz : (↑(3*c+2 : ℕ) : k) ≠ 0) :
    MatrixPass k a b c w s ↔ HomTo a b (3*c+2) s :=
  (matrix_iff (by have := Nat.odd_iff.mp hc; omega)).trans (flagpass_exact hc hs hb hloop hnz)

theorem matrix_one_iff_cycle {a b : E → Fin (n+1)} (hc : Odd c)
    (hloop : ∀ e, a e ≠ b e) (hnz : (↑(3*c+2 : ℕ) : k) ≠ 0) :
    MatrixPass k a b c w 1 ↔ CycleColouring a b (3*c+2) :=
  (matrix_exact hc le_rfl (by have := Nat.odd_iff.mp hc; omega) hloop hnz).trans
    cycle_iff_hom.symm

end Exact


/-! ## A sharp parity test and an actual obstruction just beyond its range -/
namespace Boundary

theorem parity_no_wrap_iff {m s : ℕ} (hm : Odd m) :
    Set.InjOn (reduce m) {d | EvenWindow s d} ↔ 2*s < m := by
  refine ⟨fun h => ?_,parity_no_wrap hm⟩
  by_contra! hle
  have ho := Nat.odd_iff.mp hm
  have h₁ : EvenWindow s (1-(m:ℤ)) := by unfold EvenWindow; omega
  have h₂ : EvenWindow s (1+(m:ℤ)) := by unfold EvenWindow; omega
  have he : (reduce m) (1-(m:ℤ)) = (reduce m) (1+(m:ℤ)) := by
    change (↑(1-(m:ℤ)) : ZMod m) = ↑(1+(m:ℤ))
    simp
  have he' := h h₁ h₂ he
  omega

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev C5 := AddMonoidAlgebra (ZMod 11) (ZMod 5)

/-- The four exponents, in order, are -3,-1,1,3 reduced modulo 5. -/
def packet (a b c d : ZMod 11) : C5 :=
  single 2 a + single 4 b + single 1 c + single 3 d

def f : C5 := packet 1 7 9 6
def g : C5 := packet 8 4 10 1

theorem odd_support (a b c d : ZMod 11) :
    Supported (reduce 5) {v | Step 3 v} (packet a b c d) := by
  intro i hi
  have h : i ≠ 0 := by
    rintro rfl
    rw [Finsupp.mem_support_iff] at hi
    apply hi
    simp only [packet,coeff_add,Finsupp.add_apply,coeff_single,Finsupp.single_apply]
    simp only [if_neg (show (2 : ZMod 5) ≠ 0 by decide),
      if_neg (show (4 : ZMod 5) ≠ 0 by decide),if_neg (show (1 : ZMod 5) ≠ 0 by decide),
      if_neg (show (3 : ZMod 5) ≠ 0 by decide),zero_add]
  have hall : ∀ i : ZMod 5, i ≠ 0 → i = 2 ∨ i = 4 ∨ i = 1 ∨ i = 3 := by decide
  rcases hall i h with rfl|rfl|rfl|rfl
  · exact ⟨-3,by change Step 3 (-3); unfold Step; omega,by decide⟩
  · exact ⟨-1,by change Step 3 (-1); unfold Step; omega,by decide⟩
  · exact ⟨1,by change Step 3 1; unfold Step; omega,by decide⟩
  · exact ⟨3,by change Step 3 3; unfold Step; omega,by decide⟩

theorem inverse : f * g = 1 := by
  apply coeff_injective
  apply Finsupp.ext
  intro i
  simp only [f,g,packet,mul_add,add_mul,single_mul_single,coeff_add,Finsupp.add_apply,
    one_def,coeff_single,Finsupp.single_apply]
  revert i
  decide

/-- The primitive character taking the residue of one to 3 modulo 11. -/
def chi : Multiplicative (ZMod 5) →* ZMod 11 where
  toFun x := 3 ^ x.toAdd.val
  map_one' := by rfl
  map_mul' x y := by
    have hs : ∀ i j : ZMod 5, (3 : ZMod 11) ^ (i+j).val =
        (3 : ZMod 11) ^ i.val * (3 : ZMod 11) ^ j.val := by decide
    exact hs x.toAdd y.toAdd

theorem faithful : Function.Injective chi := by
  have hs : ∀ i j : ZMod 5, (3 : ZMod 11) ^ i.val = (3 : ZMod 11) ^ j.val → i = j := by
    decide
  exact fun x y h => Multiplicative.toAdd.injective (hs x.toAdd y.toAdd h)

theorem bad_ratio :
    atChar (RingHom.id (ZMod 11)) (1 : Multiplicative (ZMod 5) →* ZMod 11) f = 1 ∧
    atChar (RingHom.id (ZMod 11)) chi f = 6 ∧
    (6 : ZMod 11)^5 ≠ 1 ∧ ∀ i : ZMod 5, chi (.ofAdd i) ≠ 6 := by
  simp only [f,packet,map_add,atChar_single,RingHom.id_apply]
  decide

/-- Odd inverse supports at m=5,s=3 do not even imply that the ratio is
in the cyclic orbit. All equalities in this example are checked by the kernel. -/
theorem obstruction :
    Supported (reduce 5) {v | Step 3 v} f ∧
    Supported (reduce 5) {v | Step 3 v} g ∧ f*g = 1 ∧ Function.Injective chi ∧
    ¬ ∃ i : ZMod 5, atChar (RingHom.id (ZMod 11)) chi f =
      atChar (RingHom.id (ZMod 11)) (1 : Multiplicative (ZMod 5) →* ZMod 11) f *
        chi (.ofAdd i) := by
  refine ⟨odd_support _ _ _ _,odd_support _ _ _ _,inverse,faithful,?_⟩
  rintro ⟨i,hi⟩
  rw [bad_ratio.1,bad_ratio.2.1,one_mul] at hi
  exact bad_ratio.2.2.2 i hi.symm

end Boundary


/-! ## A single prime modulus, including its own characteristic

In characteristic m prime there is no primitive m-th root in a field.
The first moment of a cyclic coefficient array nonetheless takes values
in that field.  Its normalization detects an additive step in the prime
subfield. -/

section Moment
variable {k : Type u} [Field k] {m s : ℕ}

def mass (k : Type u) [Field k] (m : ℕ) : RingT k m →+* k :=
  atChar (RingHom.id k) 1

def moment (μ : ZMod m →+* k) : RingT k m →+ k :=
  liftNC (AddMonoidHom.id k) (fun z => μ z.toAdd)

theorem mass_single (i : ZMod m) (a : k) : mass k m (single i a) = a := by
  rw [mass,atChar_single]
  exact mul_one _

theorem moment_single (μ : ZMod m →+* k) (i : ZMod m) (a : k) :
    moment μ (single i a) = a * μ i := by
  rw [moment,liftNC_single]
  rfl

theorem shift_moment (μ : ZMod m →+* k) (i : ZMod m) (a : RingT k m) :
    moment μ (a * single i 1) = moment μ a + mass k m a * μ i := by
  let q : RingT k m →+ k := (moment μ).comp (AddMonoidHom.mulRight (single i 1))
  let r : RingT k m →+ k := moment μ +
    (AddMonoidHom.mulRight (μ i)).comp (mass k m).toAddMonoidHom
  have he : q = r := by
    apply AddMonoidAlgebra.addMonoidHom_ext
    intro j x
    change moment μ (single j x * single i 1) =
      moment μ (single j x) + mass k m (single j x) * μ i
    rw [single_mul_single,mul_one,moment_single,moment_single,mass_single,map_add,mul_add]
  exact DFunLike.congr_fun he a

/-- A linear identity comparing the two port signals, before imposing invertibility. -/
theorem moment_ports (μ : ZMod m →+* k) (f : RingB k m) :
    moment μ (beta f) = moment μ (alpha f) + moment μ (mapRingHom _ (mass k m) f) := by
  let q : RingB k m →+ k := (moment μ).comp beta.toAddMonoidHom
  let r : RingB k m →+ k := (moment μ).comp alpha.toAddMonoidHom +
    (moment μ).comp (mapRingHom _ (mass k m)).toAddMonoidHom
  have he : q = r := by
    apply AddMonoidAlgebra.addMonoidHom_ext
    intro i a
    change moment μ (beta (single i a)) =
        moment μ (alpha (single i a)) + moment μ (mapRingHom _ (mass k m) (single i a))
    rw [beta_single,alpha_single,mapRingHom_single,moment_single,shift_moment]
  exact DFunLike.congr_fun he f

def level (μ : ZMod m →+* k) (x : RingT k m) : k := moment μ x / mass k m x

theorem moment_step (μ : ZMod m →+* k) {f g : RingB k m}
    (hm : Odd m) (hs : 2*s < m) (hf : Short s f) (hg : Short s g) (hi : f*g = 1) :
    ∃ d, Step s d ∧ level μ (beta f) = level μ (alpha f) + μ (d : ZMod m) := by
  obtain ⟨d,hd,a,ha,hmono⟩ := parity_short_inverse hm hs
    (Supported.project hf (mass k m)) (Supported.project hg (mass k m))
    (by rw [←map_mul,hi,map_one])
  have ha₀ : mass k m (alpha f) = a := by
    rw [commute_alpha,hmono]
    exact mass_single _ _
  have hb₀ : mass k m (beta f) = a := by
    change atChar (RingHom.id k) (1 : Multiplicative (ZMod m) →* k) (beta f) = a
    rw [commute_beta]
    change mass k m (mapRingHom _ (mass k m) f) = a
    rw [hmono,mass_single]
  refine ⟨d,hd,?_⟩
  rw [level,level,ha₀,hb₀,moment_ports,hmono,moment_single,add_div,mul_comm a,
      mul_div_cancel_right₀ _ ha]

def additiveOrbit (μ : ZMod m →+* k) : Setoid k where
  r x y := ∃ i : ZMod m, y = x + μ i
  iseqv :=
    { refl := fun x => ⟨0,by rw [map_zero,add_zero]⟩
      symm := by
        rintro x y ⟨i,rfl⟩
        exact ⟨-i,by rw [map_neg,add_neg_cancel_right]⟩
      trans := by
        rintro x y z ⟨i,rfl⟩ ⟨j,rfl⟩
        exact ⟨i+j,by rw [map_add,add_assoc]⟩ }

theorem additive_coordinates (μ : ZMod m →+* k) (hi : Function.Injective μ) :
    ∃ a : k → ZMod m, ∀ x y : k, ∀ d : ZMod m,
      y = x + μ d → d = a y - a x := by
  classical
  let cl := Quotient.mk (additiveOrbit μ)
  have hrep (x : k) : ∃ i : ZMod m, x = (cl x).out + μ i :=
    Quotient.exact (Quotient.out_eq (cl x))
  choose a ha using hrep
  refine ⟨a,?_⟩
  intro x y d h
  have he : cl x = cl y := Quotient.sound (show (additiveOrbit μ).r x y from ⟨d,h⟩)
  have hz : (cl x).out + μ (a x + d) = (cl x).out + μ (a y) := by
    calc
      _ = x + μ d := by rw [map_add,←add_assoc,←ha x]
      _ = y := h.symm
      _ = _ := by rw [he]; exact ha y
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (hi (add_left_cancel hz)))

variable {V : Type v} {E : Type w} {src dst : E → V}

theorem tiles_to_hom_additive (μ : ZMod m →+* k) (hi : Function.Injective μ)
    (hloop : ∀ e, src e ≠ dst e) (hm : Odd m) (hs : 2*s < m)
    (h : Tiles k src dst m s) : HomTo src dst m s := by
  obtain ⟨a,ha⟩ := tiles_iff_grid.mp h
  obtain ⟨b,hb⟩ := additive_coordinates μ hi
  refine ⟨fun x => b (level μ (a x)),?_⟩
  intro e
  obtain ⟨f,g,hfg,hf,hg,hu,hv⟩ := ha (src e) (dst e)
  rw [edge_kind src dst hloop e] at hv
  change alpha f.1 = a (src e) at hu
  change beta f.1 = a (dst e) at hv
  obtain ⟨d,hd,he⟩ := moment_step μ hm hs hf.1 hg.1 (congrArg Prod.fst hfg)
  rw [hu,hv] at he
  exact ⟨d,hd,hb _ _ _ he⟩

/-- In particular an odd prime cycle needs just one modulus for all
characteristics, with no algebraic closure needed in the residual case. -/
theorem prime_tiles_iff (k : Type u) [Field k] (hp : m.Prime) (hm : Odd m)
    (hs : 1 ≤ s) (hb : 2*s < m) (hloop : ∀ e, src e ≠ dst e) :
    Tiles k src dst m s ↔ HomTo src dst m s := by
  refine ⟨fun h => ?_,hom_to_tiles _ hs⟩
  by_cases hk : (m : k) = 0
  · haveI : CharP k m := (CharP.charP_iff_prime_eq_zero hp).mpr hk
    exact tiles_to_hom_additive (ZMod.castHom (dvd_refl m) k)
      (ZMod.castHom_injective k) hloop hm hb h
  · exact tiles_to_hom hloop hm hb hk h

end Moment


section PrimeGap
variable {k : Type u} [Field k] {E : Type v} {n c w s : ℕ}
    {a b : E → Fin (n+1)}

/-- The exceptional characteristic in matrix_exact disappears when
the larger modulus is prime. -/
theorem prime_matrix_exact (hc : Odd c) (hp : (3*c+2).Prime)
    (hs : 1 ≤ s) (hb : s ≤ c) (hloop : ∀ e, a e ≠ b e) :
    MatrixPass k a b c w s ↔ HomTo a b (3*c+2) s := by
  have hodd := Nat.odd_iff.mp hc
  have hm : Odd (3*c+2) := Nat.odd_iff.mpr (by omega)
  rw [matrix_iff (by omega : 0 < c)]
  exact ⟨fun h => (prime_tiles_iff k hp hm hs (by omega) hloop).mp (h.tiles hb).2,
    fun h => flagPass_of_tiles hs ⟨hom_to_tiles k hs (fold_hom h),hom_to_tiles k hs h⟩⟩

end PrimeGap

end TensorTDA.R2.CyclicPorts

#print axioms TensorTDA.R2.CyclicPorts.parity_no_wrap
#print axioms TensorTDA.R2.CyclicPorts.parity_short_inverse
#print axioms TensorTDA.R2.CyclicPorts.primitive_ratio
#print axioms TensorTDA.R2.CyclicPorts.hom_three_colour
#print axioms TensorTDA.R2.CyclicPorts.ratios_to_hom
#print axioms TensorTDA.R2.CyclicPorts.tiles_iff_grid
#print axioms TensorTDA.R2.CyclicPorts.tiles_to_hom
#print axioms TensorTDA.R2.CyclicPorts.two_moduli_force_three
#print axioms TensorTDA.R2.CyclicPorts.cycle_supplies_tiles
#print axioms TensorTDA.R2.CyclicPorts.FullMask.mul
#print axioms TensorTDA.R2.CyclicPorts.Moves.short
#print axioms TensorTDA.R2.CyclicPorts.moves_of_short
#print axioms TensorTDA.R2.CyclicPorts.Consistent.inverse
#print axioms TensorTDA.R2.CyclicPorts.FlagPass.tiles
#print axioms TensorTDA.R2.CyclicPorts.flagPass_of_tiles
#print axioms TensorTDA.R2.CyclicPorts.algebra_gap
#print axioms TensorTDA.R2.CyclicPorts.regular_block
#print axioms TensorTDA.R2.CyclicPorts.regular_core
#print axioms TensorTDA.R2.CyclicPorts.Keeps.common
#print axioms TensorTDA.R2.CyclicPorts.Keeps.regular
#print axioms TensorTDA.R2.CyclicPorts.keeps_iff
#print axioms TensorTDA.R2.CyclicPorts.operator_iff
#print axioms TensorTDA.R2.CyclicPorts.operator_gap
#print axioms TensorTDA.R2.CyclicPorts.two_crossings
#print axioms TensorTDA.R2.CyclicPorts.consistent_of_crosses
#print axioms TensorTDA.R2.CyclicPorts.MatrixPass.flags
#print axioms TensorTDA.R2.CyclicPorts.OperatorPass.matrices
#print axioms TensorTDA.R2.CyclicPorts.matrix_iff
#print axioms TensorTDA.R2.CyclicPorts.matrix_gap
#print axioms TensorTDA.R2.CyclicPorts.invisible_involution
#print axioms TensorTDA.R2.CyclicPorts.Invisible.flags
#print axioms TensorTDA.R2.CyclicPorts.Invisible.links
#print axioms TensorTDA.R2.CyclicPorts.forced_scalar
#print axioms TensorTDA.R2.CyclicPorts.Static.shears
#print axioms TensorTDA.R2.CyclicPorts.Shear.zero_product
#print axioms TensorTDA.R2.CyclicPorts.common_shear
#print axioms TensorTDA.R2.CyclicPorts.idempotent_dichotomy
#print axioms TensorTDA.R2.CyclicPorts.ambient_finite
#print axioms TensorTDA.R2.CyclicPorts.ambient_dim
#print axioms TensorTDA.R2.CyclicPorts.ring_flag_implies_three
#print axioms TensorTDA.R2.CyclicPorts.ring_algebra_gap
#print axioms TensorTDA.R2.CyclicPorts.fold_walk
#print axioms TensorTDA.R2.CyclicPorts.fold_hom
#print axioms TensorTDA.R2.CyclicPorts.flagpass_exact
#print axioms TensorTDA.R2.CyclicPorts.matrix_exact
#print axioms TensorTDA.R2.CyclicPorts.matrix_one_iff_cycle
#print axioms TensorTDA.R2.CyclicPorts.Boundary.parity_no_wrap_iff
#print axioms TensorTDA.R2.CyclicPorts.Boundary.inverse
#print axioms TensorTDA.R2.CyclicPorts.Boundary.faithful
#print axioms TensorTDA.R2.CyclicPorts.Boundary.bad_ratio
#print axioms TensorTDA.R2.CyclicPorts.Boundary.obstruction
#print axioms TensorTDA.R2.CyclicPorts.shift_moment
#print axioms TensorTDA.R2.CyclicPorts.moment_ports
#print axioms TensorTDA.R2.CyclicPorts.moment_step
#print axioms TensorTDA.R2.CyclicPorts.tiles_to_hom_additive
#print axioms TensorTDA.R2.CyclicPorts.prime_tiles_iff
#print axioms TensorTDA.R2.CyclicPorts.prime_matrix_exact

