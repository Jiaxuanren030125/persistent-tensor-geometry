import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Rat.Encodable
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Exact interleaving gaps under scalar extension

This standalone module uses the real plane with the product order and
diagonal translation. The anchor geometry, terminal-pair argument, concrete
limit and colimit, and Koszul formulas adapt parts of the local source
TensorTDA-R1/lean/ShortInverse.lean. No earlier project build is imported.

* 'binary_profile_gap' treats the five-dimensional, seven-arm example.
* 'finite_gap_tensor' works over any finite base field and its proper extensions.
* 'countable_gap_tensor' extends this to countable base fields with pfd fibres.
* 'universal_profile_gap' uses a single list of primitive integer pairs at every
  characteristic. The scalar extensions are certified by tensor-product
  equivalences natural in the real grade.
* 'classification', 'localClassification' and 'count' determine the actual
  short interleavings, with their multiplicities in the finite case.
* 'rational_obstruction' exhibits the failure of recovery from every
  bounded-below upper-set observation.
* 'model_presentation' gives finite generator and relation spaces with the
  exact pointwise kernel and image for the finite list.
* 'binary_separation', 'seven_triangle' and 'equilateral' compare these
  distances with generalized ranks and the homology of every Koszul square.
* The final section proves stability and an optimal profile-based prediction
  error on the two sources.
-/

noncomputable section

namespace TensorTDA.R2.FieldGap
universe u v w
abbrev Point := ℝ × ℝ
def shift (d : ℝ) (p : Point) : Point := (p.1 + d, p.2 + d)

theorem shift_zero (p : Point) : shift 0 p = p := by simp [shift]
theorem shift_le {d : ℝ} (hd : 0 ≤ d) (p : Point) : p ≤ shift d p :=
  ⟨le_add_of_nonneg_right hd,le_add_of_nonneg_right hd⟩

theorem shift_mono (d : ℝ) {p q : Point} (hp : p ≤ q) : shift d p ≤ shift d q :=
  ⟨add_le_add_left hp.1 d,add_le_add_left hp.2 d⟩

abbrev Bifiltration (K : Type u) [Field K] (A : Type v) [AddCommGroup A] [Module K A] :=
  Point → Submodule K A

/-- Distinct arm labels get distinct nonnegative integer indices.
The integer height only specifies a common vertical translation. -/
structure Placement (J : Type w) where
  index : J → ℕ
  inj : Function.Injective index
  height : ℕ

section Geometry
variable {J : Type w} (h : Placement J)

def anchor (a : J) : Point :=
  (4 * (h.index a : ℝ), 4 * ((h.height : ℝ) - (h.index a : ℝ)))

def elapsed (p : Point) (a : J) : ℝ :=
  min (p.1 - (anchor h a).1) (p.2 - (anchor h a).2)

def Full (p : Point) : Prop :=
  (∃ a b, a ≠ b ∧ anchor h a ≤ p ∧ anchor h b ≤ p) ∨
  (∃ a, shift 3 (anchor h a) ≤ p)

variable {h} {p q : Point} {a b : J} {d : ℝ}

theorem Full.mono (hp : Full h p) (hpq : p ≤ q) : Full h q := by
  rcases hp with ⟨a,b,hab,ha,hb⟩|⟨a,ha⟩
  · exact .inl ⟨a,b,hab,ha.trans hpq,hb.trans hpq⟩
  · exact .inr ⟨a,ha.trans hpq⟩

theorem elapsed_nonneg (ha : anchor h a ≤ p) : 0 ≤ elapsed h p a :=
  le_min (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)

theorem elapsed_mono (a : J) (hpq : p ≤ q) : elapsed h p a ≤ elapsed h q a :=
  min_le_min (sub_le_sub_right hpq.1 _) (sub_le_sub_right hpq.2 _)

theorem elapsed_shift (h : Placement J) (p : Point) (a : J) (d : ℝ) :
    elapsed h (shift d p) a = d + elapsed h p a := by
  simp only [elapsed,shift]
  rw [← min_add_add_left]
  congr 1 <;> linarith

theorem elapsed_anchor (h : Placement J) (d : ℝ) (a : J) :
    elapsed h (shift d (anchor h a)) a = d := by
  simp [elapsed_shift,show elapsed h (anchor h a) a = 0 by simp [elapsed]]

theorem anchor_only (hd : d < 3) (ha : anchor h b ≤ shift d (anchor h a)) : b = a := by
  have h1 := ha.1
  have h2 := ha.2
  simp only [anchor,shift] at h1 h2
  apply h.inj
  rcases lt_trichotomy (h.index b) (h.index a) with ht|ht|ht
  · have hn : (h.index b : ℝ) + 1 ≤ h.index a := by exact_mod_cast (Nat.succ_le_of_lt ht)
    linarith
  · exact ht
  · have hn : (h.index a : ℝ) + 1 ≤ h.index b := by exact_mod_cast (Nat.succ_le_of_lt ht)
    linarith

theorem anchor_not_full (hd : d < 3) (a : J) : ¬ Full h (shift d (anchor h a)) := by
  rintro (⟨i,j,hij,hi,hj⟩|⟨i,hi⟩)
  · exact hij ((anchor_only hd hi).trans (anchor_only hd hj).symm)
  · have h0 := shift_le (show (0:ℝ) ≤ 3 by norm_num) (anchor h i)
    have he := anchor_only hd (h0.trans hi)
    subst i
    exact hd.not_ge (le_of_add_le_add_left hi.1)

end Geometry

abbrev Plan (K : Type u) [Field K] (J : Type w)
    (A : Type v) [AddCommGroup A] [Module K A] :=
  J → ℝ → Submodule K A

section Plane
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {J : Type w} {h : Placement J} {p q : Point} {a : J} {d : ℝ}

open scoped Classical in
def plane (h : Placement J) (B : Plan K J A) : Bifiltration K A := fun p =>
  if Full h p then ⊤ else
  if hx : ∃ a, anchor h a ≤ p then B hx.choose (elapsed h p hx.choose) else ⊥

theorem plane_full (B : Plan K J A) (hf : Full h p) : plane h B p = ⊤ := by
  simp [plane,hf]

theorem plane_empty (B : Plan K J A) (hf : ¬ Full h p)
    (ha : ¬ ∃ a, anchor h a ≤ p) : plane h B p = ⊥ := by
  simp [plane,hf,ha]

theorem plane_proper (B : Plan K J A) (hf : ¬ Full h p) (ha : anchor h a ≤ p) :
    plane h B p = B a (elapsed h p a) := by
  have he : ∃ i, anchor h i ≤ p := ⟨a,ha⟩
  have hh : he.choose = a := by
    by_contra hn
    exact hf (.inl ⟨_,_,hn,he.choose_spec,ha⟩)
  rw [plane,if_neg hf,dif_pos he,hh]

theorem plane_anchor (B : Plan K J A) (hd : 0 ≤ d) (hg : d < 3) (a : J) :
    plane h B (shift d (anchor h a)) = B a d := by
  rw [plane_proper B (anchor_not_full hg a) (shift_le hd _),elapsed_anchor]

theorem plane_start (B : Plan K J A) (h : Placement J) (a : J) :
    plane h B (anchor h a) = B a 0 := by
  simpa [shift_zero] using plane_anchor (h := h) B le_rfl (show (0:ℝ) < 3 by norm_num) a

theorem plane_transport {B C : Plan K J A} (f : A →ₗ[K] A)
    (hd : 0 ≤ d) (hpq : shift d p ≤ q)
    (hg : ∀ a i j x, 0 ≤ i → d + i ≤ j → j < 3 → x ∈ B a i → f x ∈ C a j) :
    ∀ x, x ∈ plane h B p → f x ∈ plane h C q := by
  intro x hx
  by_cases hf : Full h q
  · rw [plane_full C hf]
    exact Submodule.mem_top
  have hle := (shift_le hd p).trans hpq
  have hp : ¬ Full h p := fun h' => hf (h'.mono hle)
  by_cases ha : ∃ a, anchor h a ≤ p
  · obtain ⟨a,ha⟩ := ha
    rw [plane_proper B hp ha] at hx
    rw [plane_proper C hf (ha.trans hle)]
    have eh : elapsed h q a < 3 := by
      by_contra! he
      obtain ⟨h1,h2⟩ := le_min_iff.mp he
      exact hf (.inr ⟨a,⟨(le_sub_iff_add_le'.mp h1),(le_sub_iff_add_le'.mp h2)⟩⟩)
    apply hg _ _ _ _ (elapsed_nonneg ha) _ eh hx
    have hm := elapsed_mono (h := h) a hpq
    rwa [elapsed_shift] at hm
  · rw [plane_empty B hp ha,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

theorem plane_mono {B : Plan K J A} (hg : ∀ a, Monotone (B a)) :
    Monotone (plane h B) := by
  intro p q hpq x hx
  apply plane_transport (B := B) (C := B) (LinearMap.id : A →ₗ[K] A)
    (d := 0) le_rfl (by simpa [shift_zero] using hpq) _ x hx
  intro a i j y _ hij _ hy
  exact hg a (by simpa using hij) hy

theorem plane_late (B C : Plan K J A) (hd : 3 ≤ d) (p : Point) :
    plane h B p ≤ plane h C (shift d p) := by
  by_cases ha : ∃ a, anchor h a ≤ p
  · obtain ⟨a,ha⟩ := ha
    have hf : Full h (shift d p) := .inr ⟨a,⟨add_le_add ha.1 hd,add_le_add ha.2 hd⟩⟩
    rw [plane_full C hf]
    exact le_top
  · have hf : ¬ Full h p := by
      rintro (⟨i,_,_,hi,_⟩|⟨i,hi⟩)
      · exact ha ⟨i,hi⟩
      · exact ha ⟨i,(shift_le (show (0:ℝ) ≤ 3 by norm_num) _).trans hi⟩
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

def planeEquiv {J : Type w} {h : Placement J} (a : J) {B C : Plan K J A}
    (hb : ∀ i, Monotone (B i)) (hc : ∀ i, Monotone (C i)) :
    Interleaving (plane h B) (plane h C) d ≃ AmbientPair (plane h B) (plane h C) d :=
  terminalEquiv (plane_mono hb) (plane_mono hc)
    (plane_full B (.inr ⟨a,le_rfl⟩)) (plane_full C (.inr ⟨a,le_rfl⟩))

def lateInterleaving {J : Type w} (h : Placement J) (hd : 3 ≤ d) (B C : Plan K J A) :
    Interleaving (plane h B) (plane h C) d :=
  fromAmbient ⟨LinearMap.id,LinearMap.id,
    fun p _ hx => plane_late B C hd p hx,
    fun p _ hx => plane_late C B hd p hx,
    fun _ => rfl,fun _ => rfl⟩

end Inter

/-! ## A central plane, private lines and incidence tests -/

abbrev Space (K : Type u) (I : Type v) := (K × K) × (I → K)

inductive Arm (I : Type v)
  | core
  | axis (i : I)
  | gate (i : I)

section Layout
variable {I : Type v}

def number (n : ℕ) (f : I → ℕ) : Arm I → ℕ
  | .core => 0
  | .axis i => 1 + f i
  | .gate i => 1 + n + f i

theorem number_injective {n : ℕ} {f : I → ℕ} (hi : Function.Injective f)
    (hlt : ∀ i, f i < n) : Function.Injective (number n f) := by
  rintro (_|i|i) (_|j|j) he
  all_goals simp only [number] at he
  · rfl
  · omega
  · omega
  · omega
  · exact congrArg Arm.axis (hi (by omega))
  · have := hlt i; omega
  · omega
  · have := hlt j; omega
  · exact congrArg Arm.gate (hi (by omega))

def layout (n : ℕ) (f : I → ℕ) (hi : Function.Injective f) (hlt : ∀ i, f i < n) :
    Placement (Arm I) :=
  ⟨number n f, number_injective hi hlt, 2 * n⟩

def finLayout (n : ℕ) : Placement (Arm (Fin n)) :=
  layout n Fin.val Fin.val_injective Fin.isLt

def finiteLayout (I : Type v) [Fintype I] : Placement (Arm I) :=
  layout (Fintype.card I) (fun i => (Fintype.equivFin I i).val)
    (Fin.val_injective.comp (Fintype.equivFin I).injective) (fun i => (Fintype.equivFin I i).isLt)

end Layout

section Flags

variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]

def front (x : K × K) : Space K I := (x,0)

def probe (K : Type u) [Field K] (i : I) : Space K I := (0, Pi.single i 1)

def middle (K : Type u) [Field K] (I : Type v) : Submodule K (Space K I) :=
  LinearMap.ker (LinearMap.snd K (K × K) (I → K))

def axis (K : Type u) [Field K] (i : I) : Submodule K (Space K I) :=
  Submodule.span K {probe K i}

def testLine (u : I → K × K) (i : I) : Submodule K (Space K I) :=
  Submodule.span K {front (u i) + probe K i}

def wall (K : Type u) [Field K] (i : I) : Submodule K (Space K I) where
  carrier := {z | z.1.1 = z.2 i}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    exact congrArg₂ (·+·) hx hy
  smul_mem' := by
    intro k x hx
    exact congrArg (k • ·) hx

omit [DecidableEq I] in
theorem mem_middle {z : Space K I} : z ∈ middle K I ↔ z.2 = 0 := Iff.rfl
omit [DecidableEq I] in
theorem mem_wall {i : I} {z : Space K I} : z ∈ wall K i ↔ z.1.1 = z.2 i := Iff.rfl

def flags (u : I → K × K) (b : Bool) : Plan K (Arm I) (Space K I)
  | .core, _ => middle K I
  | .axis i, _ => axis K i
  | .gate i, t => if b then (if t < 1 then ⊥ else wall K i)
                               else (if t < 2 then testLine u i else ⊤)

theorem flags_mono (u : I → K × K) (b : Bool) (a : Arm I) : Monotone (flags u b a) := by
  intro x y h
  cases a with
  | core => exact le_rfl
  | axis i => exact le_rfl
  | gate i =>
    cases b
    · change (if x < 2 then testLine u i else ⊤) ≤ (if y < 2 then testLine u i else ⊤)
      by_cases hy : y < 2
      · rw [if_pos hy,if_pos (h.trans_lt hy)]
      · rw [if_neg hy]; exact le_top
    · change (if x < 1 then ⊥ else wall K i) ≤ (if y < 1 then ⊥ else wall K i)
      by_cases hx : x < 1
      · rw [if_pos hx]; exact bot_le
      · rw [if_neg hx,if_neg (not_lt_of_ge ((le_of_not_gt hx).trans h))]

def model (h : Placement (Arm I)) (u : I → K × K) (b : Bool) :
    Bifiltration K (Space K I) :=
  plane h (flags u b)

theorem model_mono (h : Placement (Arm I)) (u : I → K × K) (b : Bool) :
    Monotone (model h u b) :=
  plane_mono (flags_mono u b)

end Flags

/-! ## Reading and constructing the terminal pair -/

section Blocks
variable {K : Type u} [Field K] {I : Type v}

abbrev Lin (K : Type u) [Field K] (I : Type v) := Space K I →ₗ[K] Space K I

def topBlock (F : Lin K I) : (K × K) →ₗ[K] (K × K) :=
  (LinearMap.fst K (K × K) (I → K)).comp
    (F.comp (LinearMap.inl K (K × K) (I → K)))

def block (B : (K × K) →ₗ[K] (K × K)) (c : I → K) : Lin K I where
  toFun z := (B z.1, fun i => c i * z.2 i)
  map_add' x y := by
    refine Prod.ext (map_add B x.1 y.1) ?_
    exact funext (fun i => mul_add (c i) (x.2 i) (y.2 i))
  map_smul' k x := by
    refine Prod.ext (map_smul B k x.1) ?_
    exact funext (fun i => mul_left_comm (c i) k (x.2 i))

theorem topBlock_block (B : (K × K) →ₗ[K] (K × K)) (c : I → K) :
    topBlock (block B c) = B := LinearMap.ext fun _ => rfl

theorem front_block (B : (K × K) →ₗ[K] (K × K)) (c : I → K) (x : K × K) :
    block B c (front x) = front (B x) := by
  refine Prod.ext rfl (funext (fun i => ?_))
  exact mul_zero (c i)

theorem block_inverse {B D : (K × K) →ₗ[K] (K × K)} {c d : I → K}
    (hp : ∀ x, B (D x) = x) (hi : ∀ i, c i * d i = 1) (x : Space K I) :
    block B c (block D d x) = x := by
  refine Prod.ext (hp x.1) (funext fun i => ?_)
  change c i * (d i * x.2 i) = x.2 i
  rw [←mul_assoc,hi,one_mul]

variable [DecidableEq I]

theorem probe_nonzero (K : Type u) [Field K] (i : I) : probe K i ≠ 0 := by
  intro he
  have h := congrArg (fun z : Space K I => z.2 i) he
  simp [probe] at h

theorem probe_block (B : (K × K) →ₗ[K] (K × K)) (c : I → K) (i : I) :
    block B c (probe K i) = c i • probe K i := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · change B 0 = c i • (0 : K × K)
    rw [map_zero,smul_zero]
  · change c j * (Pi.single i (1:K) : I → K) j = c i * (Pi.single i (1:K) : I → K) j
    by_cases hij : j = i
    · rw [hij]
    · rw [Pi.single_eq_of_ne hij,mul_zero,mul_zero]

def diagValue (F : Lin K I) (i : I) : K := (F (probe K i)).2 i

structure Marked (F : Lin K I) : Prop where
  core : ∀ x, F (front x) = front (topBlock F x)
  axis : ∀ i, F (probe K i) = diagValue F i • probe K i

theorem marked_block (B : (K × K) →ₗ[K] (K × K)) (c : I → K) :
    Marked (block B c) := by
  constructor
  · intro x; rw [topBlock_block,front_block]
  · intro i
    have he : diagValue (block B c) i = c i := by
      change c i * (Pi.single i (1:K) : I → K) i = c i
      simp
    rw [he,probe_block]

theorem Marked.axis_mem {F : Lin K I} (hf : Marked F) (i : I) (z : Space K I)
    (hz : z ∈ FieldGap.axis K i) : F z ∈ FieldGap.axis K i := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_smul,hf.axis,smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem Marked.core_mem {F : Lin K I} (hf : Marked F) (z : Space K I)
    (hz : z ∈ middle K I) : F z ∈ middle K I := by
  have he : z = front (I := I) z.1 := Prod.ext rfl ((mem_middle).mp hz)
  rw [he,hf.core]
  exact rfl

theorem block_decomposition [Fintype I] (z : Space K I) :
    z = front z.1 + ∑ i, z.2 i • probe K i := by
  have h : ∀ i, z.2 i • probe K i = (0,Pi.single i (z.2 i)) := by
    intro i
    refine Prod.ext (smul_zero (z.2 i)) (funext fun j => ?_)
    change z.2 i * (Pi.single i (1:K) : I → K) j = (Pi.single i (z.2 i) : I → K) j
    by_cases hij : j = i
    · simp [hij]
    · simp [Pi.single_eq_of_ne hij]
  simp_rw [h]
  apply Prod.ext
  · simp [front,Prod.fst_sum]
  · simp [front,Prod.snd_sum,Finset.univ_sum_single]

theorem Marked.recover [Fintype I] {F : Lin K I} (hf : Marked F) :
    F = block (topBlock F) (diagValue F) := by
  apply LinearMap.ext
  intro z
  rw [block_decomposition z,map_add,map_add,hf.core,front_block,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,hf.axis,probe_block]

variable {h : Placement (Arm I)} {u : I → K × K} {b b' : Bool} {d : ℝ}

theorem moves_start {v : I → K × K} {F : Lin K I} (hd : 0 ≤ d) (hg : d < 3)
    (hf : Moves (model h u b) (model h v b') d F)
    (a : Arm I) (z : Space K I) (hz : z ∈ flags u b a 0) : F z ∈ flags v b' a d := by
  have hp := hf (anchor h a) z
  unfold model at hp
  rw [plane_start,plane_anchor _ hd hg] at hp
  exact hp hz

theorem moves_marked {v : I → K × K} {F : Lin K I} (hd : 0 ≤ d) (hg : d < 3)
    (hf : Moves (model h u b) (model h v b') d F) : Marked F := by
  constructor
  · intro x
    have hp : F (front x) ∈ middle K I := moves_start hd hg hf .core _ (show
      front x ∈ middle K I from rfl)
    exact Prod.ext rfl ((mem_middle).mp hp)
  · intro i
    have hp : F (probe K i) ∈ axis K i := moves_start hd hg hf (.axis i) _ (show
      probe K i ∈ axis K i from Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hp
    have he : diagValue F i = a := by
      unfold diagValue
      rw [←ha]
      change a * (Pi.single i (1:K) : I → K) i = a
      simp
    rw [he,ha]

abbrev Match (h : Placement (Arm I)) (u : I → K × K) (d : ℝ) :=
  AmbientPair (model h u false) (model h u true) d

abbrev Actual (h : Placement (Arm I)) (u : I → K × K) (d : ℝ) :=
  Interleaving (model h u false) (model h u true) d

theorem shift_lower [Nonempty I] (hd : 0 ≤ d) (w : Match h u d) : 1 ≤ d := by
  by_contra! hsm
  obtain ⟨i⟩ := ‹Nonempty I›
  let x : Space K I := front (u i) + probe K i
  have hx : x ∈ flags u false (.gate i) 0 := by
    change x ∈ if (0:ℝ) < 2 then testLine u i else ⊤
    rw [if_pos (by norm_num : (0:ℝ) < 2)]
    exact Submodule.subset_span (Set.mem_singleton _)
  have ha := moves_start hd (by linarith) w.hF (.gate i) x hx
  change w.F x ∈ if d < 1 then ⊥ else wall K i at ha
  rw [if_pos hsm,Submodule.mem_bot] at ha
  have he := w.GF x
  rw [ha,map_zero] at he
  have he' := congrArg (fun z : Space K I => z.2 i) he
  change (0:K) = 0 + (Pi.single i (1:K) : I → K) i at he'
  simp at he'

theorem diag_unit (hd : 0 ≤ d) (hg : d < 3) (w : Match h u d) (i : I) :
    diagValue w.F i ≠ 0 := by
  intro he
  have ha := w.GF (probe K i)
  rw [(moves_marked hd hg w.hF).axis,he,zero_smul,map_zero] at ha
  exact probe_nonzero K i ha.symm

theorem read_value [Nonempty I] (hd : 0 ≤ d) (hg : d < 3)
    (w : Match h u d) (i : I) :
    diagValue w.F i = (topBlock w.F (u i)).1 := by
  let x : Space K I := front (u i) + probe K i
  have hx : x ∈ flags u false (.gate i) 0 := by
    change x ∈ if (0:ℝ) < 2 then testLine u i else ⊤
    rw [if_pos (by norm_num : (0:ℝ) < 2)]
    exact Submodule.subset_span (Set.mem_singleton _)
  have ha := moves_start hd hg w.hF (.gate i) x hx
  change w.F x ∈ if d < 1 then ⊥ else wall K i at ha
  rw [if_neg (not_lt_of_ge (shift_lower hd w)),mem_wall] at ha
  unfold x at ha
  rw [map_add,(moves_marked hd hg w.hF).core,(moves_marked hd hg w.hF).axis] at ha
  change (topBlock w.F (u i)).1 + diagValue w.F i * 0 =
    0 + diagValue w.F i * (Pi.single i (1:K) : I → K) i at ha
  simpa using ha.symm

theorem core_inv {F G : Lin K I} (hf : Marked F) (hgf : ∀ x, G (F x) = x) :
    (topBlock G).comp (topBlock F) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  have h0 := hgf (front x)
  rw [hf.core] at h0
  exact congrArg Prod.fst h0

def extractA (hd : 0 ≤ d) (hg : d < 3) (w : Match h u d) :
    (K × K) ≃ₗ[K] (K × K) :=
  LinearEquiv.ofLinear (topBlock w.F) (topBlock w.G)
    (core_inv (moves_marked hd hg w.hG) w.FG) (core_inv (moves_marked hd hg w.hF) w.GF)

end Blocks

section Equivalence
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {h : Placement (Arm I)} {u : I → K × K} {d : ℝ}

/-- This is the only surviving choice in a short interleaving. -/
abbrev Witness (u : I → K × K) :=
  { A : (K × K) ≃ₗ[K] (K × K) // ∀ i, (A (u i)).1 ≠ 0 }

def c (A : Witness u) (i : I) : K := (A.val (u i)).1

def forward (A : Witness u) : Lin K I := block A.val.toLinearMap (c A)
def backward (A : Witness u) : Lin K I := block A.val.symm.toLinearMap (fun i => (c A i)⁻¹)

omit [DecidableEq I] in
theorem forward_backward (A : Witness u) (z : Space K I) :
    forward A (backward A z) = z :=
  block_inverse (fun x => A.val.apply_symm_apply x) (fun i => mul_inv_cancel₀ (A.property i)) z

omit [DecidableEq I] in
theorem backward_forward (A : Witness u) (z : Space K I) :
    backward A (forward A z) = z :=
  block_inverse (fun x => A.val.symm_apply_apply x) (fun i => inv_mul_cancel₀ (A.property i)) z

theorem forward_gate (A : Witness u) (i : I) (z : Space K I) (hz : z ∈ testLine u i) :
    forward A z ∈ wall K i := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_smul]
  apply Submodule.smul_mem
  unfold forward
  rw [map_add,front_block,probe_block,mem_wall]
  change c A i + c A i * 0 = 0 + c A i * (Pi.single i (1:K) : I → K) i
  simp

theorem forward_moves (h : Placement (Arm I)) (hd : 1 ≤ d) (A : Witness u) :
    Moves (model h u false) (model h u true) d (forward A) := by
  intro p
  apply plane_transport _ (by linarith : (0:ℝ) ≤ d) le_rfl
  intro a i j z hi hij hj hz
  cases a with
  | core => exact (marked_block _ _).core_mem _ hz
  | axis k => exact (marked_block _ _).axis_mem k _ hz
  | gate k =>
    change z ∈ if i < 2 then testLine u k else ⊤ at hz
    change forward A z ∈ if j < 1 then ⊥ else wall K k
    rw [if_neg (by linarith : ¬ j < 1)]
    by_cases ht : i < 2
    · rw [if_pos ht] at hz
      exact forward_gate A k z hz
    · linarith

theorem backward_moves (h : Placement (Arm I)) (hd : 1 ≤ d) (A : Witness u) :
    Moves (model h u true) (model h u false) d (backward A) := by
  intro p
  apply plane_transport _ (by linarith : (0:ℝ) ≤ d) le_rfl
  intro a i j z _ hij _ hz
  cases a with
  | core => exact (marked_block _ _).core_mem _ hz
  | axis k => exact (marked_block _ _).axis_mem k _ hz
  | gate k =>
    change z ∈ if i < 1 then ⊥ else wall K k at hz
    change backward A z ∈ if j < 2 then testLine u k else ⊤
    by_cases ht : i < 1
    · rw [if_pos ht,Submodule.mem_bot] at hz
      rw [hz,map_zero]
      exact Submodule.zero_mem _
    · rw [if_neg (by linarith : ¬ j < 2)]
      exact Submodule.mem_top

def pair (h : Placement (Arm I)) (hd : 1 ≤ d) (A : Witness u) : Match h u d where
  F := forward A
  G := backward A
  hF := forward_moves h hd A
  hG := backward_moves h hd A
  GF := backward_forward A
  FG := forward_backward A

def terminalPair (h : Placement (Arm I)) (u : I → K × K) (d : ℝ) :
    Actual h u d ≃ Match h u d :=
  planeEquiv .core (flags_mono u false) (flags_mono u true)

end Equivalence

section Classification
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I] [Nonempty I]
    {h : Placement (Arm I)} {u : I → K × K} {d : ℝ}

def decode (hd : 0 ≤ d) (hg : d < 3) (w : Match h u d) : Witness u :=
  ⟨extractA hd hg w,fun i => (read_value hd hg w i) ▸ diag_unit hd hg w i⟩

theorem decode_pair (h : Placement (Arm I)) (hd : 1 ≤ d) (hg : d < 3) (A : Witness u) :
    decode (by linarith) hg (pair h hd A) = A := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rfl

theorem pair_decode [Fintype I] (hd : 1 ≤ d) (hg : d < 3) (w : Match h u d) :
    pair h hd (decode (by linarith) hg w) = w := by
  have h0 : 0 ≤ d := by linarith
  have hF : (pair h hd (decode h0 hg w)).F = w.F := by
    change block (topBlock w.F) (fun i => (topBlock w.F (u i)).1) = w.F
    have hc : (fun i => (topBlock w.F (u i)).1) = diagValue w.F :=
      funext fun i => (read_value h0 hg w i).symm
    rw [hc]
    exact (moves_marked h0 hg w.hF).recover.symm
  apply ambient_ext hF
  apply LinearMap.ext
  intro x
  let v := pair h hd (decode h0 hg w)
  change v.G x = w.G x
  have h1 : v.F = w.F := hF
  calc
    v.G x = v.G (w.F (w.G x)) := congrArg v.G (w.FG x).symm
    _ = w.G x := by rw [←h1,v.GF]

def classEquiv [Fintype I] (h : Placement (Arm I)) (u : I → K × K)
    (hd : 1 ≤ d) (hg : d < 3) : Match h u d ≃ Witness u where
  toFun := decode (by linarith) hg
  invFun := pair h hd
  left_inv := pair_decode hd hg
  right_inv := decode_pair h hd hg

/-- A type equivalence, including the maps at every real grade and their returns. -/
def classification [Fintype I] (h : Placement (Arm I)) (u : I → K × K)
    (hd : 1 ≤ d) (hg : d < 3) : Actual h u d ≃ Witness u :=
  (terminalPair h u d).trans (classEquiv h u hd hg)

def feasible (h : Placement (Arm I)) (u : I → K × K) : Set ℝ :=
  {d | 0 ≤ d ∧ Nonempty (Actual h u d)}

def distance (h : Placement (Arm I)) (u : I → K × K) : ℝ :=
  sInf (feasible h u)

theorem feasible_iff :
    d ∈ feasible h u ↔ 3 ≤ d ∨ (1 ≤ d ∧ Nonempty (Witness u)) := by
  constructor
  · rintro ⟨hd,⟨p⟩⟩
    by_cases hg : 3 ≤ d
    · exact Or.inl hg
    · let w := terminalPair h u d p
      exact Or.inr ⟨shift_lower hd w,⟨decode hd (lt_of_not_ge hg) w⟩⟩
  · rintro (hd|⟨hd,⟨A⟩⟩)
    · exact ⟨by linarith,⟨lateInterleaving h hd _ _⟩⟩
    · exact ⟨by linarith,⟨fromAmbient (pair h hd A)⟩⟩

theorem least_shift [Decidable (Nonempty (Witness u))] :
    IsLeast (feasible h u) (if Nonempty (Witness u) then 1 else 3) := by
  split
  next h1 =>
    refine ⟨feasible_iff.mpr (Or.inr ⟨le_rfl,h1⟩),?_⟩
    intro t ht
    rcases feasible_iff.mp ht with h3|⟨hh,_⟩
    · linarith
    · exact hh
  next h1 =>
    exact ⟨feasible_iff.mpr (Or.inl le_rfl),fun _ ht =>
      (feasible_iff.mp ht).resolve_right (fun hc => h1 hc.2)⟩

theorem distance_small (h : Placement (Arm I)) (hs : Nonempty (Witness u)) :
    distance h u = 1 := by
  classical
  simpa [distance,hs] using (least_shift (h := h) (u := u)).csInf_eq

theorem distance_large (h : Placement (Arm I)) (hs : ¬ Nonempty (Witness u)) :
    distance h u = 3 := by
  classical
  simpa [distance,hs] using (least_shift (h := h) (u := u)).csInf_eq

end Classification

/-! ## Which projective directions are missing? -/

section Lines

variable {K : Type u} [Field K] {I : Type v}

/-- An automorphism with first row (-t,1). -/
def shearSwap (t : K) : (K × K) ≃ₗ[K] (K × K) where
  toFun z := (z.2 - t * z.1,z.1)
  invFun z := (z.2,z.1 + t * z.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · change x.2+y.2-t*(x.1+y.1) = (x.2-t*x.1)+(y.2-t*y.1)
      ring
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · change a*x.2-t*(a*x.1)=a*(x.2-t*x.1)
      ring
    · rfl

theorem first_row (A : (K × K) ≃ₗ[K] (K × K)) (x : K) :
    (A (1,x)).1 = (A (1,0)).1 + x * (A (0,1)).1 := by
  have hx : ((1,x) : K × K) = (1,0) + x • ((0,1) : K × K) := by simp
  rw [hx,map_add,map_smul]
  rfl

def slope (A : (K × K) ≃ₗ[K] (K × K)) : K := -(A (1,0)).1 / (A (0,1)).1

theorem slope_zero (A : (K × K) ≃ₗ[K] (K × K)) (hb : (A (0,1)).1 ≠ 0) :
    (A (1,slope A)).1 = 0 := by
  rw [first_row,slope,div_mul_cancel₀ _ hb,add_neg_cancel]

/-- Include the direction at infinity and the given affine slopes. -/
def lines (f : I → K) : Option I → K × K
  | none => (0,1)
  | some i => (1,f i)

theorem avoid_iff (f : I → K) :
    Nonempty (Witness (lines f)) ↔ ¬Function.Surjective f := by
  constructor
  · rintro ⟨A,hA⟩ hf
    obtain ⟨i,hi⟩ := hf (slope A)
    have hn : (A (1,f i)).1 ≠ 0 := hA (some i)
    exact hn (hi.symm ▸ slope_zero A (hA none))
  · intro hn
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨t,ht⟩ := hn
    refine ⟨shearSwap t,?_⟩
    rintro (_|i)
    · change (1:K) - t*0 ≠ 0
      simp
    · change f i - t*1 ≠ 0
      rw [mul_one]
      exact sub_ne_zero.mpr (ht i)

variable [DecidableEq I]

theorem line_feasible (h : Placement (Arm (Option I))) (f : I → K) (d : ℝ) :
    d ∈ feasible h (lines f) ↔ 3 ≤ d ∨ (1 ≤ d ∧ ¬Function.Surjective f) := by
  rw [feasible_iff,avoid_iff]

open scoped Classical in
theorem line_distance (h : Placement (Arm (Option I))) (f : I → K) :
    distance h (lines f) = if Function.Surjective f then 3 else 1 := by
  split
  next he => exact distance_large h (fun hc => (avoid_iff f).mp hc he)
  next he => exact distance_small h ((avoid_iff f).mpr he)

omit [DecidableEq I] in
theorem prime_template {k : Type v} [Field k] [Fintype k] [DecidableEq k]
    (f : k →+* K) (hn : ¬Function.Surjective f) :
    distance (finiteLayout (Option k)) (lines (fun a : k => a)) = 3 ∧
    distance (finiteLayout (Option k)) (lines (fun a : k => f a)) = 1 := by
  constructor
  · exact distance_large _ (fun hc => (avoid_iff _).mp hc (fun x => ⟨x,rfl⟩))
  · exact distance_small _ ((avoid_iff _).mpr hn)

omit [DecidableEq I] in
theorem charP_gap (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    (hn : ¬Function.Surjective (ZMod.castHom (dvd_refl p) K)) :
    distance (finiteLayout (Option (ZMod p))) (lines (fun a : ZMod p => a)) = 3 ∧
    distance (finiteLayout (Option (ZMod p)))
      (lines (fun a : ZMod p => ZMod.castHom (dvd_refl p) K a)) = 1 :=
  prime_template (ZMod.castHom (dvd_refl p) K) hn

end Lines

/-! ## The explicit seven arms -/

section Seven
variable (K : Type u) [Field K]

def three : Fin 3 → K × K := fun i =>
  if i = 0 then (1,0) else if i = 1 then (0,1) else (1,1)

def Wide (K : Type u) [Field K] : Prop := ∃ t : K, t ≠ 0 ∧ t ≠ 1

theorem three_iff : Nonempty (Witness (three K)) ↔ Wide K := by
  constructor
  · rintro ⟨A,hA⟩
    have h0 : (A (1,0)).1 ≠ 0 := by simpa [three] using hA 0
    have h1 : (A (0,1)).1 ≠ 0 := by simpa [three] using hA 1
    have h2 : (A (1,1)).1 ≠ 0 := by simpa [three] using hA 2
    have he := slope_zero A h1
    refine ⟨slope A,?_,?_⟩
    · intro ht; rw [ht] at he; exact h0 he
    · intro ht; rw [ht] at he; exact h2 he
  · rintro ⟨t,ht,ht'⟩
    refine ⟨shearSwap t,?_⟩
    intro i
    by_cases hi : i=0
    · rw [three,if_pos hi]
      change (0:K)-t*1 ≠ 0
      simp [ht]
    · rw [three,if_neg hi]
      by_cases hj : i=1
      · rw [if_pos hj]
        change (1:K)-t*0 ≠ 0
        simp
      · rw [if_neg hj]
        change (1:K)-t*1 ≠ 0
        rw [mul_one]
        exact sub_ne_zero.mpr (Ne.symm ht')

theorem seven_feasible (d : ℝ) :
    d ∈ feasible (finLayout 3) (three K) ↔ 3 ≤ d ∨ (1 ≤ d ∧ Wide K) := by
  rw [feasible_iff,three_iff]

open scoped Classical in
theorem seven_distance :
    distance (finLayout 3) (three K) = if Wide K then 1 else 3 := by
  split
  next he => exact distance_small _ ((three_iff K).mpr he)
  next he => exact distance_large _ (fun hc => he ((three_iff K).mp hc))

theorem seven_small (hk : Wide K) : distance (finLayout 3) (three K) = 1 :=
  distance_small _ ((three_iff K).mpr hk)

theorem seven_binary : distance (finLayout 3) (three (ZMod 2)) = 3 := by
  apply distance_large
  intro ex
  obtain ⟨t,h0,h1⟩ := (three_iff _).mp ex
  have h : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  exact (h t).elim h0 h1

theorem seven_extension (hk : Wide K) :
    distance (finLayout 3) (three (ZMod 2)) = 3 ∧ distance (finLayout 3) (three K) = 1 :=
  ⟨seven_binary,seven_small K hk⟩

end Seven

theorem wide_iff (K : Type u) [Field K] [Fintype K] :
    Wide K ↔ 2 < Fintype.card K := by
  rw [Fintype.two_lt_card_iff]
  constructor
  · rintro ⟨t,h0,h1⟩
    exact ⟨t,0,1,h0,h1,zero_ne_one⟩
  · rintro ⟨a,b,c,hab,hac,hbc⟩
    by_contra h
    have hh : ∀ t : K, t = 0 ∨ t = 1 := by
      intro t
      by_cases h0 : t=0
      · exact Or.inl h0
      · exact Or.inr (Classical.byContradiction (fun h1 => h ⟨t,h0,h1⟩))
    rcases hh a with ha|ha <;> rcases hh b with hb|hb <;>
      rcases hh c with hc|hc <;> subst a <;> subst b <;> subst c <;> contradiction

theorem seven_finite (K : Type u) [Field K] [Fintype K] :
    distance (finLayout 3) (three K) = if 2 < Fintype.card K then 1 else 3 := by
  rw [seven_distance]
  split
  next h => rw [if_pos ((wide_iff K).mp h)]
  next h => rw [if_neg (fun he => h ((wide_iff K).mpr he))]

theorem seven_dim (K : Type u) [Field K] :
    Module.finrank K (Space K (Fin 3)) = 5 := by
  simp [Space,Module.finrank_prod]

theorem seven_directions (k : Type u) [Field k] (K : Type v) [Field K] (f : k →+* K)
    (i : Fin 3) : (f (three k i).1, f (three k i).2) = three K i := by
  unfold three
  split
  · simp
  · split <;> simp
/-! ## Parametrization and a finite counting formula -/

section Count

variable {K : Type u} [Field K] {I : Type v}

abbrev Missing (f : I → K) := {t : K // t ∉ Set.range f}
abbrev Data (f : I → K) := Missing f × Kˣ × Kˣ × K

/-- Unique normal form with first row b(-t,1) and second row (v-td,d). -/
def rowMap (t : K) (b v : Kˣ) (d : K) : (K × K) →ₗ[K] (K × K) where
  toFun z := ((z.2-t*z.1) * (b:K),z.1 * (v:K) + (z.2-t*z.1)*d)
  map_add' x y := by
    apply Prod.ext
    · change ((x.2+y.2)-t*(x.1+y.1))*(b:K) =
          (x.2-t*x.1)*(b:K)+(y.2-t*y.1)*(b:K)
      ring
    · change (x.1+y.1)*(v:K)+((x.2+y.2)-t*(x.1+y.1))*d =
          x.1*(v:K)+(x.2-t*x.1)*d+(y.1*(v:K)+(y.2-t*y.1)*d)
      ring
  map_smul' k x := by
    apply Prod.ext
    · change (k*x.2-t*(k*x.1))*(b:K) = k*((x.2-t*x.1)*(b:K))
      ring
    · change k*x.1*(v:K)+(k*x.2-t*(k*x.1))*d = k*(x.1*(v:K)+(x.2-t*x.1)*d)
      ring

theorem rowMap_inj (t : K) (b v : Kˣ) (d : K) : Function.Injective (rowMap t b v d) := by
  intro x y h
  have h1 : (x.2-t*x.1)*(b:K) = (y.2-t*y.1)*(b:K) := congrArg Prod.fst h
  have h2 : x.1*(v:K)+(x.2-t*x.1)*d = y.1*(v:K)+(y.2-t*y.1)*d := congrArg Prod.snd h
  have h3 := mul_right_cancel₀ b.ne_zero h1
  rw [h3] at h2
  have h4 := mul_right_cancel₀ v.ne_zero (add_right_cancel h2)
  rw [h4] at h3
  exact Prod.ext h4 (sub_left_inj.mp h3)

def coordinates (f : I → K) (p : Data f) : Witness (lines f) := by
  obtain ⟨⟨t,ht⟩,b,v,d⟩ := p
  refine ⟨LinearEquiv.ofBijective (rowMap t b v d)
    ⟨rowMap_inj t b v d, LinearMap.injective_iff_surjective.mp (rowMap_inj t b v d)⟩,?_⟩
  rintro (_|i)
  · change ((1:K)-t*0)*(b:K) ≠ 0
    simp
  · change (f i-t*1)*(b:K) ≠ 0
    rw [mul_one]
    exact mul_ne_zero (sub_ne_zero.mpr (fun hh => ht ⟨i,hh⟩)) b.ne_zero

variable {f : I → K}

theorem missing_slope (A : Witness (lines f)) :
    slope A.val ∉ Set.range f := by
  rintro ⟨i,hi⟩
  have hn : (A.val (1,f i)).1 ≠ 0 := A.property (some i)
  rw [hi] at hn
  exact hn (slope_zero _ (A.property none))

theorem nonzero_second (A : Witness (lines f)) :
    (A.val (1,slope A.val)).2 ≠ 0 := by
  intro hl
  have h1 := slope_zero A.val (A.property none)
  have he : A.val (1,slope A.val) = 0 := Prod.ext h1 hl
  have he' := A.val.injective (he.trans (map_zero A.val).symm)
  exact one_ne_zero (congrArg Prod.fst he')

def parameters (A : Witness (lines f)) : Data f :=
  (⟨slope A.val,missing_slope A⟩,Units.mk0 (A.val (0,1)).1 (A.property none),
   Units.mk0 (A.val (1,slope A.val)).2 (nonzero_second A),(A.val (0,1)).2)

theorem coordinates_parameters (A : Witness (lines f)) :
    coordinates f (parameters A) = A := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  let t := slope A.val
  have ht : (A.val (1,t)).1 = 0 := slope_zero _ (A.property none)
  have hz : z = z.1 • ((1,t):K×K) + (z.2-t*z.1) • ((0,1):K×K) := by
    apply Prod.ext
    · change z.1=z.1*1+(z.2-t*z.1)*0
      ring
    · change z.2=z.1*t+(z.2-t*z.1)*1
      ring
  change ((z.2-t*z.1)*(A.val (0,1)).1,
      z.1*(A.val (1,t)).2+(z.2-t*z.1)*(A.val (0,1)).2) = A.val z
  calc
    _ = A.val (z.1 • ((1,t):K×K) + (z.2-t*z.1) • ((0,1):K×K)) := by
      rw [map_add,map_smul,map_smul]
      apply Prod.ext
      · change (z.2-t*z.1)*(A.val (0,1)).1 =
            z.1*(A.val (1,t)).1 + (z.2-t*z.1)*(A.val (0,1)).1
        rw [ht,mul_zero,zero_add]
      · rfl
    _ = _ := congrArg A.val hz.symm

theorem parameters_coordinates (p : Data f) :
    parameters (coordinates f p) = p := by
  obtain ⟨⟨t,ht⟩,b,v,d⟩ := p
  let A := coordinates f (⟨t,ht⟩,b,v,d)
  have he : slope A.val = t := by
    change -(((0:K)-t*1)*(b:K))/((1-t*0)*(b:K)) = t
    simp [mul_div_cancel_right₀ _ b.ne_zero]
  change parameters A = _
  refine Prod.ext (Subtype.ext he) (Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) ?_))
  · change (1-t*0)*(b:K)=(b:K)
    simp
  · change (A.val (1,slope A.val)).2 = (v:K)
    rw [he]
    change (1:K)*(v:K)+(t-t*1)*d=(v:K)
    simp
  · change (0:K)*(v:K)+(1-t*0)*d=d
    simp

def coordinatesEquiv (f : I → K) : Witness (lines f) ≃ Data f where
  toFun := parameters
  invFun := coordinates f
  left_inv := coordinates_parameters
  right_inv := parameters_coordinates

variable [Fintype I] [DecidableEq I] {d : ℝ}

def lineClassification (h : Placement (Arm (Option I))) (f : I → K)
    (hd : 1 ≤ d) (hg : d < 3) :
    Actual h (lines f) d ≃ Data f :=
  (classification h _ hd hg).trans (coordinatesEquiv f)

theorem count [Fintype K] (h : Placement (Arm (Option I))) (f : I → K)
    (hf : Function.Injective f) (hd : 1 ≤ d) (hg : d < 3) :
    Nat.card (Actual h (lines f) d) =
      (Fintype.card K - Fintype.card I) * ((Fintype.card K - 1)^2 * Fintype.card K) := by
  classical
  rw [Nat.card_congr (lineClassification h f hd hg)]
  have hm : Fintype.card (Missing f) = Fintype.card K - Fintype.card I := by
    unfold Missing
    rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range f)]
    exact congrArg (fun n => Fintype.card K - n)
      (Fintype.card_congr (Equiv.ofInjective f hf).symm)
  rw [Nat.card_eq_fintype_card]
  unfold Data
  simp only [Fintype.card_prod,Fintype.card_units,hm]
  ring

end Count

/-! ## A locally finite version for countably many forbidden slopes

Take a new private line and a new test farther along the southeast antichain
for each direction. Cut the ambient space at the last potentially active axis
so that each fibre is finite-dimensional. No upper bound on these dimensions
is assumed, nor is there a grade with the entire space as a fibre.
-/

structure Listing (I : Type v) where
  code : I → ℕ
  inj : Function.Injective code

namespace Listing
variable {I : Type v}

def countable (I : Type v) [Countable I] : Listing I :=
  ⟨_,(Countable.exists_injective_nat I).choose_spec⟩

def position (l : Listing I) : Arm I → ℕ
  | .core => 0
  | .axis i => 1 + 2 * l.code i
  | .gate i => 2 + 2 * l.code i

theorem inj_position (l : Listing I) : Function.Injective l.position := by
  rintro (_|i|i) (_|j|j) he
  all_goals simp only [position] at he
  · rfl
  · omega
  · omega
  · omega
  · exact congrArg Arm.axis (l.inj (by omega))
  · omega
  · omega
  · omega
  · exact congrArg Arm.gate (l.inj (by omega))

def loc (l : Listing I) : Placement (Arm I) := ⟨l.position,l.inj_position,0⟩

def edge (l : Listing I) (i : I) : ℝ := (anchor l.loc (.axis i)).1

theorem lower_index (l : Listing I) (i : I) :
    (l.code i : ℝ) ≤ l.edge i := by
  change (l.code i : ℝ) ≤ 4 * (((1:ℕ)+2*l.code i:ℕ):ℝ)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (l.code i)]

theorem axis_before_gate (l : Listing I) (i : I) :
    l.edge i ≤ (anchor l.loc (.gate i)).1 := by
  change 4 * ((1+2*l.code i:ℕ):ℝ) ≤ 4 * ((2+2*l.code i:ℕ):ℝ)
  push_cast
  linarith

theorem finite_prefix (l : Listing I) (p : Point) : Finite {i : I // l.edge i ≤ p.1} := by
  let f : {i : I // l.edge i ≤ p.1} → Fin (⌊p.1⌋₊+1) := fun i =>
    ⟨l.code i, Nat.lt_succ_of_le (Nat.le_floor ((l.lower_index i).trans i.property))⟩
  exact Finite.of_injective f (fun i j he => Subtype.ext (l.inj (congrArg Fin.val he)))

end Listing

section Local
variable {K : Type u} [Field K] {I : Type v}
   {l : Listing I} {p q : Point} {i : I} {d : ℝ}

def prefixSpace (K : Type u) [Field K] (l : Listing I) (p : Point) :
    Submodule K (Space K I) where
  carrier := {v | ∀ i, p.1 < l.edge i → v.2 i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro v w hv hw i hi
    change v.2 i + w.2 i = 0
    rw [hv i hi,hw i hi,add_zero]
  smul_mem' := by
    intro a v hv i hi
    change a • v.2 i = 0
    rw [hv i hi,smul_zero]

theorem prefix_mono (l : Listing I) (K : Type u) [Field K] :
    Monotone (prefixSpace K l) := by
  intro p q hpq z hz i hi
  exact hz i (lt_of_le_of_lt hpq.1 hi)

theorem prefix_finite (K : Type u) [Field K] (l : Listing I) (p : Point) :
    FiniteDimensional K (prefixSpace K l p) := by
  haveI := l.finite_prefix p
  let R := {i : I // l.edge i ≤ p.1}
  let f : prefixSpace K l p →ₗ[K] Space K R :=
    { toFun := fun x => (x.val.1,fun i => x.val.2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro x y he
  refine Subtype.ext (Prod.ext (congrArg (fun z : Space K R => z.1) he) ?_)
  apply funext
  intro j
  by_cases hj : l.edge j ≤ p.1
  · exact congrArg (fun v : Space K R => v.2 ⟨j,hj⟩) he
  · have hh := lt_of_not_ge hj
    exact (x.property j hh).trans (y.property j hh).symm

theorem block_prefix {B : (K × K) →ₗ[K] (K × K)} {c : I → K}
    (hpq : p ≤ q) {x : Space K I} (hx : x ∈ prefixSpace K l p) :
    block B c x ∈ prefixSpace K l q := by
  intro j hj
  change c j * x.2 j = 0
  rw [hx j (lt_of_le_of_lt hpq.1 hj),mul_zero]

variable [DecidableEq I] {u : I → K × K} {b : Bool}

def localModel (l : Listing I) (u : I → K × K) (b : Bool) :
    Bifiltration K (Space K I) :=
  fun p => model l.loc u b p ⊓ prefixSpace K l p

theorem local_mono (l : Listing I) (u : I → K × K) (b : Bool) :
    Monotone (localModel l u b) := by
  intro p q hpq
  exact inf_le_inf (model_mono _ _ _ hpq) (prefix_mono _ _ hpq)

theorem local_pfd (l : Listing I) (u : I → K × K) (b : Bool) (p : Point) :
    FiniteDimensional K (localModel l u b p) := by
  haveI := prefix_finite K l p
  let f := Submodule.inclusion (show localModel l u b p ≤ prefixSpace K l p from inf_le_right)
  exact FiniteDimensional.of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : prefixSpace K l p => z.val) he))

theorem local_start {a : Arm I} {x : Space K I} :
    x ∈ localModel l u b (anchor l.loc a) ↔
        x ∈ flags u b a 0 ∧ x ∈ prefixSpace K l (anchor l.loc a) := by
  simp only [localModel,model,Submodule.mem_inf,plane_start]

theorem local_core (l : Listing I) (u : I → K × K) (b : Bool) (x : K×K) :
    front x ∈ localModel l u b (anchor l.loc .core) :=
  local_start.mpr ⟨show front x ∈ middle K I from rfl,fun _ _ => rfl⟩

theorem local_axis (l : Listing I) (u : I → K × K) (b : Bool) (i : I) :
    probe K i ∈ localModel l u b (anchor l.loc (.axis i)) := by
  apply local_start.mpr
  refine ⟨show probe K i ∈ axis K i from Submodule.subset_span (Set.mem_singleton _),?_⟩
  intro j hj
  have hji : j ≠ i := fun he => by subst j; exact lt_irrefl _ hj
  exact Pi.single_eq_of_ne hji _

theorem local_gate (l : Listing I) (u : I → K × K) (i : I) :
    front (u i) + probe K i ∈ localModel l u false (anchor l.loc (.gate i)) := by
  apply local_start.mpr
  constructor
  · change _ ∈ if (0:ℝ) < 2 then testLine u i else ⊤
    rw [if_pos (by norm_num : (0:ℝ) < 2)]
    exact Submodule.subset_span (Set.mem_singleton _)
  · intro j hj
    have hji : j ≠ i := fun he => by
      subst j
      exact (not_lt_of_ge (l.axis_before_gate i)) hj
    change 0 + (Pi.single i (1:K) : I → K) j = 0
    rw [Pi.single_eq_of_ne hji,zero_add]

theorem at_shifted_start {a : Arm I} {x : Space K I} (hd : 0 ≤ d) (hg : d < 3)
    (hx : x ∈ localModel l u b (shift d (anchor l.loc a))) : x ∈ flags u b a d := by
  have hy := hx.1
  unfold model at hy
  rwa [plane_anchor _ hd hg] at hy

end Local

section LocalPair
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {M N : Bifiltration K A} {d : ℝ} {p q r : Point}

/-- Naturality identifies the two occurrences of a common source vector. -/
theorem coincide (hm : Monotone M) (f : Comparison M N d)
    (x : M p) (y : M q) (he : x.val = y.val) :
    (f.app p x).val = (f.app q y).val := by
  let z : M (p ⊔ q) := ⟨x.val,hm le_sup_left x.property⟩
  exact (f.natural le_sup_left x z rfl).trans (f.natural le_sup_right y z he.symm).symm

theorem coincide_add (hm : Monotone M) (f : Comparison M N d)
    (x : M p) (y : M q) (z : M r) (he : x.val+y.val = z.val) :
    (f.app r z).val = (f.app p x).val + (f.app q y).val := by
  let xx : M (p ⊔ q) := ⟨x.val,hm le_sup_left x.property⟩
  let yy : M (p ⊔ q) := ⟨y.val,hm le_sup_right y.property⟩
  rw [←coincide hm f (xx+yy) z he,map_add]
  exact congrArg₂ (·+·) (coincide hm f xx x rfl) (coincide hm f yy y rfl)

theorem inter_ext_left (w w' : Interleaving M N d) (he : w.f = w'.f) : w = w' := by
  apply interleaving_ext he
  apply comparison_ext
  intro p x
  have hv : w.f.app (shift d p) (w.g.app p x) = w.f.app (shift d p) (w'.g.app p x) := by
    apply Subtype.ext
    rw [w.fg,he,w'.fg]
  have h1 := w.gf (shift d p) (w.g.app p x)
  rw [hv,w.gf] at h1
  exact h1.symm

def graphOfAgreement (hm : Monotone M) (f : Comparison M N d) (F : A →ₗ[K] A) :
    Submodule K A where
  carrier := {x | ∃ p, ∃ z : M p, z.val = x ∧ (f.app p z).val = F x}
  zero_mem' := by
    refine ⟨(0,0),0,rfl,?_⟩
    simp
  add_mem' := by
    rintro x y ⟨p,z,rfl,hp⟩ ⟨q,t,rfl,hq⟩
    let v : M (p ⊔ q) :=
      ⟨z.val+t.val,Submodule.add_mem _ (hm le_sup_left z.property) (hm le_sup_right t.property)⟩
    refine ⟨p ⊔ q,v,rfl,?_⟩
    rw [coincide_add hm f z t v rfl,map_add,hp,hq]
  smul_mem' := by
    rintro k x ⟨p,z,rfl,hp⟩
    refine ⟨p,k • z,rfl,?_⟩
    rw [map_smul,map_smul]
    exact congrArg (k • ·) hp

theorem agreement_apply {hm : Monotone M} {f : Comparison M N d} {F : A →ₗ[K] A}
    (x : M p) (hx : x.val ∈ graphOfAgreement hm f F) : (f.app p x).val = F x.val := by
  obtain ⟨q,y,he,hy⟩ := hx
  exact (coincide hm f x y he.symm).trans hy

end LocalPair

section LocalMaps
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {u : I → K × K} {l : Listing I} {d : ℝ} {b b' : Bool}

abbrev Here (l : Listing I) (u : I → K × K) (d : ℝ) :=
  Interleaving (localModel l u false) (localModel l u true) d

def incCore (l : Listing I) (u : I → K × K) (b : Bool) :
    (K × K) →ₗ[K] localModel l u b (anchor l.loc .core) where
  toFun x := ⟨front x,local_core l u b x⟩
  map_add' _ _ := by
    apply Subtype.ext
    exact Prod.ext rfl (zero_add (0 : I → K)).symm
  map_smul' a x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (smul_zero a : a • (0 : I → K) = 0).symm

def incProbe (l : Listing I) (u : I → K × K) (b : Bool) (i : I) :
    localModel l u b (anchor l.loc (.axis i)) :=
  ⟨probe K i,local_axis l u b i⟩

def incGate (l : Listing I) (u : I → K × K) (i : I) :
    localModel l u false (anchor l.loc (.gate i)) :=
  ⟨front (u i) + probe K i, local_gate l u i⟩

def corner (f : Comparison (localModel l u b) (localModel l u b') d) :
    (K × K) →ₗ[K] (K × K) :=
  (LinearMap.fst K (K × K) (I → K)).comp
    ((localModel l u b' _).subtype.comp ((f.app (anchor l.loc .core)).comp (incCore l u b)))

theorem read_corner (hd : 0 ≤ d) (hg : d < 3)
    (f : Comparison (localModel l u b) (localModel l u b') d) (x : K × K) :
    (f.app _ (incCore l u b x)).val = front (corner f x) := by
  have hz : (f.app _ (incCore l u b x)).val ∈ middle K I :=
    at_shifted_start hd hg (f.app _ (incCore l u b x)).property
  exact Prod.ext rfl (mem_middle.mp hz)

theorem corner_inverse (hd : 0 ≤ d) (hg : d < 3)
    (f : Comparison (localModel l u b) (localModel l u b') d)
    (g : Comparison (localModel l u b') (localModel l u b) d)
    (hgf : ∀ p x, (g.app (shift d p) (f.app p x)).val = x.val) :
    (corner g).comp (corner f) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  have hz := (coincide (local_mono _ _ _) g (f.app _ (incCore l u b x))
      (incCore l u b' (corner f x)) (read_corner hd hg f x)).symm.trans (hgf _ _)
  exact congrArg (fun z : Space K I => z.1) hz

def localA (hd : 0 ≤ d) (hg : d < 3) (w : Here l u d) :
    (K × K) ≃ₗ[K] (K × K) :=
  LinearEquiv.ofLinear (corner w.f) (corner w.g)
    (corner_inverse hd hg w.g w.f w.fg) (corner_inverse hd hg w.f w.g w.gf)

theorem nonzero_at (w : Here l u d) {p : Point} (x : localModel l u false p)
    (hx : x.val ≠ 0) : (w.f.app _ x).val ≠ 0 := by
  intro he
  have h0 : w.f.app _ x = 0 := Subtype.ext he
  have h1 := w.gf _ x
  rw [h0,map_zero] at h1
  exact hx h1.symm

theorem read_probe (hd : 0 ≤ d) (hg : d < 3) (w : Here l u d) (i : I) :
    ∃ a : K, a ≠ 0 ∧ (w.f.app _ (incProbe l u false i)).val = a • probe K i := by
  have hp : (w.f.app _ (incProbe l u false i)).val ∈ axis K i :=
    at_shifted_start hd hg (w.f.app _ (incProbe l u false i)).property
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hp
  refine ⟨a,?_,ha.symm⟩
  intro he
  rw [he,zero_smul] at ha
  exact nonzero_at w _ (probe_nonzero K i) ha.symm

theorem local_lower [Nonempty I] (hd : 0 ≤ d) (w : Here l u d) : 1 ≤ d := by
  by_contra! h1
  obtain ⟨i⟩ := ‹Nonempty I›
  have hz := at_shifted_start hd (show d < 3 by linarith) (w.f.app _ (incGate l u i)).property
  change (w.f.app _ (incGate l u i)).val ∈ if d < 1 then ⊥ else wall K i at hz
  rw [if_pos h1,Submodule.mem_bot] at hz
  apply nonzero_at w (incGate l u i) _ hz
  intro hx
  have he := congrArg (fun z : Space K I => z.2 i) hx
  change 0 + (Pi.single i (1:K) : I → K) i = 0 at he
  simp at he

theorem read_test [Nonempty I] (hd : 0 ≤ d) (hg : d < 3) (w : Here l u d) (i : I) :
    (corner w.f (u i)).1 ≠ 0 ∧
      (w.f.app _ (incProbe l u false i)).val = (corner w.f (u i)).1 • probe K i := by
  obtain ⟨a,ha,hp⟩ := read_probe hd hg w i
  have hc := read_corner hd hg w.f (u i)
  have hv := coincide_add (local_mono _ _ _) w.f (incCore l u false (u i))
    (incProbe l u false i) (incGate l u i) rfl
  have hz := at_shifted_start hd hg (w.f.app _ (incGate l u i)).property
  change (w.f.app _ (incGate l u i)).val ∈ if d < 1 then ⊥ else wall K i at hz
  rw [if_neg (not_lt_of_ge (local_lower hd w)),mem_wall,hv,hc,hp] at hz
  change (corner w.f (u i)).1 + a * 0 = 0 + a * (Pi.single i (1:K) : I → K) i at hz
  have he : (corner w.f (u i)).1 = a := by simpa using hz
  rw [he]
  exact ⟨ha,hp⟩

def localDecode [Nonempty I] (hd : 0 ≤ d) (hg : d < 3) (w : Here l u d) : Witness u :=
  ⟨localA hd hg w,fun i => (read_test hd hg w i).1⟩

def localBuild (l : Listing I) (hd : 1 ≤ d) (A : Witness u) : Here l u d :=
  fromAmbient ⟨forward A,backward A,
    fun p x hx => ⟨forward_moves l.loc hd A p x hx.1,
      block_prefix (shift_le (by linarith) p) hx.2⟩,
    fun p x hx => ⟨backward_moves l.loc hd A p x hx.1,
      block_prefix (shift_le (by linarith) p) hx.2⟩,backward_forward A,forward_backward A⟩

def localLate (l : Listing I) (u : I → K × K) (hd : 3 ≤ d) : Here l u d :=
  fromAmbient ⟨LinearMap.id,LinearMap.id,
    fun p _ hx => ⟨plane_late (flags u false) (flags u true) hd p hx.1,
      prefix_mono l K (shift_le (by linarith) p) hx.2⟩,
    fun p _ hx => ⟨plane_late (flags u true) (flags u false) hd p hx.1,
      prefix_mono l K (shift_le (by linarith) p) hx.2⟩,fun _ => rfl,fun _ => rfl⟩

end LocalMaps

section LocalClassification
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
   {l : Listing I} {u : I → K × K} {d : ℝ} {b : Bool}

/-- Only finitely many axes can occur in a given fibre. -/
theorem local_support {p : Point} (x : localModel l u b p) :
    ∃ s : Finset I, x.val = front x.val.1 + ∑ i ∈ s, x.val.2 i • probe K i := by
  haveI := l.finite_prefix p
  letI := Fintype.ofFinite {i : I // l.edge i ≤ p.1}
  let s := Finset.univ.image (fun j : {i : I // l.edge i ≤ p.1} => j.val)
  have hh : ∀ j, j ∉ s → x.val.2 j = 0 := by
    intro j hj
    apply x.property.2 j
    by_contra! he
    exact hj (Finset.mem_image.mpr ⟨⟨j,he⟩,Finset.mem_univ _,rfl⟩)
  refine ⟨s,Prod.ext ?_ ?_⟩
  · simp [Prod.fst_sum,front,probe]
  · apply funext
    intro j
    simp only [Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply,
      front,probe,Pi.zero_apply,zero_add]
    change x.val.2 j = ∑ i ∈ s, x.val.2 i * (Pi.single i (1:K) : I → K) j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      rw [Pi.single_eq_of_ne (Ne.symm hne),mul_zero]
    · intro hne
      rw [hh j hne,zero_mul]

theorem identify_forward [Nonempty I] (hd : 0 ≤ d) (hg : d < 3) (w : Here l u d)
    (p : Point) (z : localModel l u false p) :
    (w.f.app _ z).val = forward (localDecode hd hg w) z.val := by
  apply agreement_apply (hm := local_mono l u false)
  obtain ⟨s,he⟩ := local_support z
  rw [he]
  apply Submodule.add_mem
  · refine ⟨anchor l.loc .core,incCore l u false z.val.1,rfl,?_⟩
    rw [read_corner hd hg,forward,front_block]
    rfl
  · apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    refine ⟨anchor l.loc (.axis i),incProbe l u false i,rfl,?_⟩
    rw [(read_test hd hg w i).2,forward,probe_block]
    rfl

/-- Complete classification for the locally finite real plane, without a terminal fibre. -/
def localClassification [Nonempty I] (l : Listing I) (u : I → K × K)
    (hd : 1 ≤ d) (hg : d < 3) : Here l u d ≃ Witness u where
  toFun := localDecode (by linarith) hg
  invFun := localBuild l hd
  right_inv := by
    intro a
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl
  left_inv := by
    intro w
    apply inter_ext_left
    apply comparison_ext
    intro p z
    exact (identify_forward (by linarith) hg w p z).symm

def localFeasible (l : Listing I) (u : I → K × K) : Set ℝ :=
  {d | 0 ≤ d ∧ Nonempty (Here l u d)}

def localDistance (l : Listing I) (u : I → K × K) := sInf (localFeasible l u)

theorem local_feasible [Nonempty I] :
    d ∈ localFeasible l u ↔ 3 ≤ d ∨ (1 ≤ d ∧ Nonempty (Witness u)) := by
  constructor
  · rintro ⟨hd,⟨w⟩⟩
    by_cases hg : 3 ≤ d
    · exact Or.inl hg
    · exact Or.inr ⟨local_lower hd w,⟨localDecode hd (lt_of_not_ge hg) w⟩⟩
  · rintro (hd|⟨hd,⟨A⟩⟩)
    · exact ⟨by linarith,⟨localLate l u hd⟩⟩
    · exact ⟨by linarith,⟨localBuild l hd A⟩⟩

theorem local_feasible_line (l : Listing (Option I)) (f : I → K) (d : ℝ) :
    d ∈ localFeasible l (lines f) ↔ 3 ≤ d ∨ (1 ≤ d ∧ ¬Function.Surjective f) := by
  rw [local_feasible,avoid_iff]

open scoped Classical in
theorem local_least (l : Listing (Option I)) (f : I → K) :
    IsLeast (localFeasible l (lines f)) (if Function.Surjective f then 3 else 1) := by
  split
  next he =>
    refine ⟨(local_feasible_line _ _ _).mpr (Or.inl le_rfl),?_⟩
    intro a ha
    exact ((local_feasible_line _ _ _).mp ha).resolve_right (fun h1 => h1.2 he)
  next he =>
    refine ⟨(local_feasible_line _ _ _).mpr (Or.inr ⟨le_rfl,he⟩),?_⟩
    intro a ha
    rcases (local_feasible_line _ _ _).mp ha with h3|h1
    · linarith
    · exact h1.1

open scoped Classical in
theorem local_distance (l : Listing (Option I)) (f : I → K) :
    localDistance l (lines f) = if Function.Surjective f then 3 else 1 :=
  (local_least l f).csInf_eq

end LocalClassification

theorem countable_field_gap {k : Type v} [Field k] [Countable k] [DecidableEq k]
    {K : Type u} [Field K] (f : k →+* K) (hf : ¬ Function.Surjective f) :
    localDistance (Listing.countable (Option k)) (lines (fun a : k => a)) = 3 ∧
    localDistance (Listing.countable (Option k)) (lines (fun a : k => f a)) = 1 := by
  constructor
  · rw [local_distance,if_pos (show Function.Surjective (fun a : k => a) from fun a => ⟨a,rfl⟩)]
  · rw [local_distance,if_neg hf]

theorem charZero_gap (K : Type u) [Field K] [CharZero K]
    (hf : ¬ Function.Surjective (Rat.castHom K)) :
    localDistance (Listing.countable (Option ℚ)) (lines (fun a : ℚ => a)) = 3 ∧
    localDistance (Listing.countable (Option ℚ)) (lines (fun a : ℚ => (a : K))) = 1 :=
  countable_field_gap (Rat.castHom K) hf

/-! ## Naturality of scalar extension, including the locally finite model

Every standard coordinate is extended along k → K. Conversely, every k-linear
coefficient functional K → k, applied in each coordinate, carries a target fibre
back into the source fibre. Finite support at a grade then proves generation over K.
This avoids assuming scalar extension commutes with arbitrary infinite products.
-/

section Transport
variable {k : Type w} [Field k] {K : Type u} [Field K] {I : Type v}

def entrywise (g : k → K) (x : Space k I) : Space K I :=
  ((g x.1.1,g x.1.2),fun i => g (x.2 i))

theorem entrywise_zero {g : k → K} (hg : g 0 = 0) :
    entrywise g (0 : Space k I) = 0 :=
  Prod.ext (Prod.ext hg hg) (funext fun _ => hg)

def respects (g : k → K) (x : k × k) (y : K × K) : Prop :=
  ∀ r, g (r * x.1) = g r * y.1 ∧ g (r * x.2) = g r * y.2

variable [DecidableEq I] {g : k → K} {x : k × k} {y : K × K} {z : Space k I}

theorem entrywise_dir (hg : g 0 = 0) (h : respects g x y) (i : I) (r : k) :
    entrywise g (r • (front x + probe k i)) = g r • (front y + probe K i) := by
  apply Prod.ext
  · change (g (r * (x.1 + 0)),g (r * (x.2 + 0))) =
       (g r * (y.1 + 0),g r * (y.2 + 0))
    simp only [add_zero]
    exact Prod.ext (h r).1 (h r).2
  · apply funext
    intro j
    change g (r * (0 + (Pi.single i (1:k) : I → k) j)) =
        g r * (0 + (Pi.single i (1:K) : I → K) j)
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj,hg]

theorem entrywise_axis (hg : g 0 = 0) (i : I) (hz : z ∈ axis k i) :
    entrywise g z ∈ axis K i := by
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
  apply Submodule.mem_span_singleton.mpr
  have he : respects g (0,0) (0,0) := by intro a; simp [hg]
  have hh := entrywise_dir hg he i r
  rw [show (front (0,0) : Space k I) = 0 from rfl,
      show (front (0,0) : Space K I) = 0 from rfl,zero_add,zero_add] at hh
  exact ⟨_,hh.symm⟩

variable {u : I → k × k} {v : I → K × K}

theorem entrywise_flags (hg : g 0 = 0) (h : ∀ i, respects g (u i) (v i))
    (a : Arm I) (b : Bool) (t : ℝ) (hz : z ∈ flags u b a t) :
    entrywise g z ∈ flags v b a t := by
  cases a with
  | core =>
    obtain he := mem_middle.mp hz
    apply mem_middle.mpr
    exact funext fun i => (congrArg g (congrFun he i)).trans hg
  | axis i => exact entrywise_axis hg i hz
  | gate i =>
    cases b
    · change z ∈ if t < 2 then testLine u i else ⊤ at hz
      change entrywise g z ∈ if t < 2 then testLine v i else ⊤
      by_cases h2 : t < 2
      · rw [if_pos h2] at hz ⊢
        obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
        exact Submodule.mem_span_singleton.mpr ⟨_,(entrywise_dir hg (h i) i r).symm⟩
      · rw [if_neg h2]; exact Submodule.mem_top
    · change z ∈ if t < 1 then ⊥ else wall k i at hz
      change entrywise g z ∈ if t < 1 then ⊥ else wall K i
      by_cases h1 : t < 1
      · rw [if_pos h1,Submodule.mem_bot] at hz ⊢
        rw [hz,entrywise_zero hg]
      · rw [if_neg h1,mem_wall] at hz ⊢
        exact congrArg g hz

theorem entrywise_model (hg : g 0 = 0) (h : ∀ i, respects g (u i) (v i))
    (a : Placement (Arm I)) (b : Bool) (p : Point) (hz : z ∈ model a u b p) :
    entrywise g z ∈ model a v b p := by
  unfold model at hz ⊢
  by_cases hf : Full a p
  · rw [plane_full _ hf]; exact Submodule.mem_top
  by_cases he : ∃ i, anchor a i ≤ p
  · obtain ⟨i,hi⟩ := he
    rw [plane_proper _ hf hi] at hz ⊢
    exact entrywise_flags hg h _ _ _ hz
  · rw [plane_empty _ hf he,Submodule.mem_bot] at hz ⊢
    rw [hz,entrywise_zero hg]

theorem entrywise_local (hg : g 0 = 0) (h : ∀ i, respects g (u i) (v i))
    (l : Listing I) (b : Bool) (p : Point) (hz : z ∈ localModel l u b p) :
    entrywise g z ∈ localModel l v b p :=
  ⟨entrywise_model hg h _ _ _ hz.1,fun i hi => (congrArg g (hz.2 i hi)).trans hg⟩

end Transport

section Base
variable {k : Type w} [Field k] {K : Type u} [Field K] [Algebra k K] {I : Type v}

def castSpace (k K I : Type*) [Field k] [Field K] [Algebra k K] :
    Space k I →ₗ[k] Space K I :=
  ((Algebra.linearMap k K).prodMap (Algebra.linearMap k K)).prodMap
    ((Algebra.linearMap k K).compLeft I)

theorem castSpace_base [Finite I] : IsBaseChange K (castSpace k K I) :=
  IsBaseChange.prodMap _ _
    (IsBaseChange.prodMap _ _ (IsBaseChange.linearMap k K) (IsBaseChange.linearMap k K))
    (IsBaseChange.finitePow I (IsBaseChange.linearMap k K))

def Casts (X : Submodule k (Space k I)) (Y : Submodule K (Space K I)) : Prop :=
  ∀ x ∈ X, castSpace k K I x ∈ Y

def Returns (X : Submodule k (Space k I)) (Y : Submodule K (Space K I)) : Prop :=
  ∀ L : K →ₗ[k] k, ∀ y ∈ Y, entrywise L y ∈ X

def Supported {R : Type*} [Field R] (X : Submodule R (Space R I)) (P : I → Prop) : Prop :=
  ∀ x ∈ X, ∀ i, ¬P i → x.2 i = 0

variable {X : Submodule k (Space k I)} {Y : Submodule K (Space K I)} {P : I → Prop}

def castFibre (h : Casts X Y) : X →ₗ[k] Y :=
  ((castSpace k K I).comp X.subtype).codRestrict (Y.restrictScalars k) (fun x => h _ x.property)

def readCoords {R : Type*} [Field R] (X : Submodule R (Space R I)) (P : I → Prop) :
    X →ₗ[R] Space R {i : I // P i} where
  toFun x := (x.val.1,fun i => x.val.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readCoords_injective (hx : Supported X P) : Function.Injective (readCoords X P) := by
  intro x y e
  refine Subtype.ext (Prod.ext (congrArg (fun v : Space k {i : I // P i} => v.1) e) ?_)
  apply funext
  intro j
  by_cases hj : P j
  · exact congrArg (fun v : Space k {i : I // P i} => v.2 ⟨j,hj⟩) e
  · exact (hx x x.property j hj).trans (hx y y.property j hj).symm

theorem coeff_reconstruct {J : Type*} (b : Module.Basis J k K) (r : K) (s : Finset J)
    (hs : (b.repr r).support ⊆ s) :
    r = ∑ i ∈ s, b i * algebraMap k K (b.coord i r) := by
  have h := b.linearCombination_repr r
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hs _ (fun i _ => zero_smul k (b i))] at h
  refine h.symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.coord_apply,Algebra.smul_def,mul_comm]

/-- One finite set of coefficient indices suffices for all active coordinates. -/
theorem reconstruct (h : Casts X Y) (hr : Returns X Y) [Finite {i : I // P i}]
    (hy : Supported Y P) {J : Type*} (b : Module.Basis J k K) (y : Y) :
    ∃ s : Finset J, y = ∑ j ∈ s, b j • castFibre h
        ⟨entrywise (b.coord j) y.val,hr _ y.val y.property⟩ := by
  classical
  letI := Fintype.ofFinite {i : I // P i}
  let C (i : {i : I // P i}) := (b.repr (y.val.2 i)).support
  let s := (b.repr y.val.1.1).support ∪ (b.repr y.val.1.2).support ∪ Finset.univ.biUnion C
  have h1 : (b.repr y.val.1.1).support ⊆ s :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have h2 : (b.repr y.val.1.2).support ⊆ s :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have h3 : ∀ i, (b.repr (y.val.2 i)).support ⊆ s := by
    intro i
    by_cases hi : P i
    · exact Finset.Subset.trans (Finset.subset_biUnion_of_mem C
        (Finset.mem_univ ⟨i,hi⟩)) Finset.subset_union_right
    · rw [hy y.val y.property i hi]
      simp
  refine ⟨s,Subtype.ext ?_⟩
  rw [Submodule.coe_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact coeff_reconstruct b _ _ h1
    · rw [Prod.snd_sum]
      exact coeff_reconstruct b _ _ h2
  · rw [Prod.snd_sum]
    apply funext
    intro i
    rw [Finset.sum_apply]
    exact coeff_reconstruct b _ _ (h3 i)
/-- A finite-coordinate descent test for computing a scalar extension inside a product. -/
theorem base_of_returns (h : Casts X Y) (hr : Returns X Y) [Finite {i : I // P i}]
    (hx : Supported X P) (hy : Supported Y P) :
    IsBaseChange K (castFibre h) := by
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  obtain ⟨r,he⟩ := LinearMap.exists_leftInverse_of_injective (readCoords X P)
    (LinearMap.ker_eq_bot.mpr (readCoords_injective hx))
  have hb : IsBaseChange K (castSpace k K {i : I // P i}) := castSpace_base
  let G := (hb.lift (g.comp r)).comp (readCoords Y P)
  have he' : ∀ x : X, G (castFibre h x) = g x := by
    intro x
    change hb.lift (g.comp r) (castSpace k K _ (readCoords X P x)) = g x
    rw [hb.lift_eq]
    exact congrArg g (LinearMap.congr_fun he x)
  refine ⟨G,LinearMap.ext he',?_⟩
  intro H hH
  apply LinearMap.ext
  intro y
  obtain ⟨s,hs⟩ := reconstruct h hr hy (Module.Free.chooseBasis k K) y
  rw [hs,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,he']
  exact congrArg (_ • ·) (LinearMap.congr_fun hH _)

variable [DecidableEq I] {u : I → k × k} {v : I → K × K}

def Extended (u : I → k × k) (v : I → K × K) : Prop :=
  ∀ i, (algebraMap k K (u i).1,algebraMap k K (u i).2) = v i

omit [DecidableEq I] in
theorem Extended.cast (e : Extended u v) (i : I) :
    respects (algebraMap k K) (u i) (v i) := by
  intro r
  rw [← e i]
  exact ⟨map_mul _ _ _,map_mul _ _ _⟩

omit [DecidableEq I] in
theorem Extended.coeff (e : Extended u v) (L : K →ₗ[k] k) (i : I) :
    respects L (v i) (u i) := by
  intro r
  rw [← e i]
  have hm : ∀ a : k, L (r * algebraMap k K a) = L r * a := by
    intro a
    rw [mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  exact ⟨hm _,hm _⟩

theorem Extended.model_cast (e : Extended u v) (a : Placement (Arm I)) (b : Bool)
    (p : Point) : Casts (model a u b p) (model a v b p) :=
  fun _ hz => entrywise_model (map_zero (algebraMap k K)) e.cast _ _ _ hz

theorem Extended.local_cast (e : Extended u v) (l : Listing I) (b : Bool)
    (p : Point) : Casts (localModel l u b p) (localModel l v b p) :=
  fun _ hz => entrywise_local (map_zero (algebraMap k K)) e.cast _ _ _ hz

theorem Extended.model_base [Finite I] (e : Extended u v) (a : Placement (Arm I))
    (b : Bool) (p : Point) : IsBaseChange K (castFibre (e.model_cast a b p)) := by
  apply base_of_returns (P := fun _ => True)
  · exact fun L _ hz => entrywise_model (map_zero L) (e.coeff L) _ _ _ hz
  all_goals exact fun _ _ _ hn => (hn trivial).elim

theorem Extended.local_base (e : Extended u v) (l : Listing I) (b : Bool) (p : Point) :
    IsBaseChange K (castFibre (e.local_cast l b p)) := by
  haveI := l.finite_prefix p
  apply base_of_returns (P := fun i => l.edge i ≤ p.1)
  · exact fun L _ hz => entrywise_local (map_zero L) (e.coeff L) _ _ _ hz
  all_goals exact fun _ h _ hn => h.2 _ (lt_of_not_ge hn)

end Base

section NaturalBase

open TensorProduct
variable {k : Type w} [Field k] {K : Type u} [Field K] [Algebra k K]
  {I : Type v} {M : Bifiltration k (Space k I)} {N : Bifiltration K (Space K I)}

/-- Include monotonicity so that the structure maps below are defined. -/
structure ScalarExtension (M : Bifiltration k (Space k I)) (N : Bifiltration K (Space K I)) : Prop where
  source : Monotone M
  target : Monotone N
  send : ∀ p, Casts (M p) (N p)
  base : ∀ p, IsBaseChange K (castFibre (send p))

def ScalarExtension.tensorIso (e : ScalarExtension M N) (p : Point) :
    K ⊗[k] ↥(M p) ≃ₗ[K] ↥(N p) :=
  (e.base p).equiv

theorem ScalarExtension.tensorIso_natural (e : ScalarExtension M N) {p q : Point}
    (hpq : p ≤ q) (z : K ⊗[k] ↥(M p)) :
    e.tensorIso q (AlgebraTensorModule.lTensor K K (Submodule.inclusion (e.source hpq)) z) =
    Submodule.inclusion (e.target hpq) (e.tensorIso p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [AlgebraTensorModule.lTensor_tmul, tensorIso, tensorIso, IsBaseChange.equiv_tmul,
        IsBaseChange.equiv_tmul, map_smul]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

variable [DecidableEq I] {u : I → k × k} {v : I → K × K}

theorem Extended.model_extension [Finite I] (e : Extended u v) (a : Placement (Arm I))
    (b : Bool) : ScalarExtension (model a u b) (model a v b) :=
  ⟨model_mono _ _ _,model_mono _ _ _,e.model_cast a b,e.model_base a b⟩

theorem Extended.local_extension (e : Extended u v) (l : Listing I) (b : Bool) :
    ScalarExtension (localModel l u b) (localModel l v b) :=
  ⟨local_mono _ _ _,local_mono _ _ _,e.local_cast l b,e.local_base l b⟩

omit [DecidableEq I] in
theorem lines_extended (f : I → k) :
    Extended (lines f) (lines (fun i => algebraMap k K (f i))) := by
  rintro (_|i) <;> simp [lines]

theorem seven_extension_tensor (k : Type w) [Field k] (K : Type u) [Field K] [Algebra k K]
    (b : Bool) :
    ScalarExtension (model (finLayout 3) (three k) b) (model (finLayout 3) (three K) b) :=
  Extended.model_extension (u := three k) (v := three K)
    (seven_directions k K (algebraMap k K)) _ _

theorem binary_gap_tensor (K : Type u) [Field K] [Algebra (ZMod 2) K] (hk : Wide K) :
    (∀ b, ScalarExtension (model (finLayout 3) (three (ZMod 2)) b)
        (model (finLayout 3) (three K) b)) ∧
    distance (finLayout 3) (three (ZMod 2)) = 3 ∧
    distance (finLayout 3) (three K) = 1 :=
  ⟨seven_extension_tensor _ _,seven_extension K hk⟩

theorem finite_gap_tensor (k : Type w) [Field k] [Fintype k] [DecidableEq k]
    (K : Type u) [Field K] [Algebra k K] (hn : ¬Function.Surjective (algebraMap k K)) :
    (∀ b, ScalarExtension
      (model (finiteLayout (Option k)) (lines (fun a : k => a)) b)
      (model (finiteLayout (Option k)) (lines (fun a : k => algebraMap k K a)) b)) ∧
    distance (finiteLayout (Option k)) (lines (fun a : k => a)) = 3 ∧
    distance (finiteLayout (Option k)) (lines (fun a : k => algebraMap k K a)) = 1 :=
  ⟨(lines_extended (K := K) (fun a : k => a)).model_extension _,prime_template _ hn⟩

/-- A pointwise finite-dimensional example for every countable base field,
using a single pair over the base field simultaneously for all proper extensions. -/
theorem countable_gap_tensor (k : Type w) [Field k] [Countable k] [DecidableEq k]
    (K : Type u) [Field K] [Algebra k K] (hn : ¬Function.Surjective (algebraMap k K)) :
    (∀ b, ScalarExtension
      (localModel (Listing.countable (Option k)) (lines (fun a : k => a)) b)
      (localModel (Listing.countable (Option k)) (lines (fun a : k => algebraMap k K a)) b)) ∧
    localDistance (Listing.countable (Option k)) (lines (fun a : k => a)) = 3 ∧
    localDistance (Listing.countable (Option k)) (lines (fun a : k => algebraMap k K a)) = 1 :=
  ⟨(lines_extended (K := K) (fun a : k => a)).local_extension _,countable_field_gap _ hn⟩

end NaturalBase

/-! ## A single countable integral list for every characteristic

A primitive integer pair never reduces to the zero vector over a field.
The same placement and the same integer directions work in all characteristics.
-/

abbrev Primitive := {z : ℤ × ℤ // IsCoprime z.1 z.2}

def vertical : Primitive := ⟨(0,1),isCoprime_zero_left.mpr isUnit_one⟩

instance : Nonempty Primitive := ⟨vertical⟩

def array := Listing.countable Primitive

def directions (K : Type u) [Field K] (i : Primitive) : K × K :=
  ((i.val.1 : K),(i.val.2 : K))

def HasIntegerSlopes (K : Type u) [Field K] : Prop :=
  ∀ t : K, ∃ i : Primitive, (directions K i).2 = t * (directions K i).1

theorem rational_slopes : HasIntegerSlopes ℚ := by
  intro t
  refine ⟨⟨(t.den,t.num),t.isCoprime_num_den.symm⟩,?_⟩
  change (t.num : ℚ) = t * ((t.den : ℤ) : ℚ)
  rw [Int.cast_natCast]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr t.den_ne_zero)).mp t.num_div_den

theorem residue_slopes (p : ℕ) [Fact p.Prime] : HasIntegerSlopes (ZMod p) := by
  intro t
  refine ⟨⟨(1,t.val),isCoprime_one_left⟩,?_⟩
  change ((t.val : ℤ) : ZMod p) = t * ((1:ℤ) : ZMod p)
  simp

section Primitive
variable {K : Type u} [Field K] {k : Type w} [Field k]

theorem direction_nonzero (K : Type u) [Field K] (i : Primitive) :
    (directions K i).1 ≠ 0 ∨ (directions K i).2 ≠ 0 :=
  (i.property.map (Int.castRingHom K)).ne_zero_or_ne_zero

theorem directions_cast (f : k →+* K) (i : Primitive) :
    (f (directions k i).1,f (directions k i).2) = directions K i :=
  Prod.ext (map_intCast _ _) (map_intCast _ _)

theorem primitive_avoid (K : Type u) [Field K] :
    Nonempty (Witness (directions K)) ↔ ¬HasIntegerSlopes K := by
  constructor
  · rintro ⟨A,hA⟩ he
    have hv : (A (0,1)).1 ≠ 0 := by simpa [directions,vertical] using hA vertical
    obtain ⟨i,hi⟩ := he (slope A)
    have hz : directions K i = (directions K i).1 • ((1,slope A) : K×K) := by
      apply Prod.ext
      · exact (mul_one _).symm
      · exact hi.trans (mul_comm _ _)
    apply hA i
    rw [hz,map_smul]
    change (directions K i).1 * (A (1,slope A)).1 = 0
    rw [slope_zero A hv,mul_zero]
  · intro hn
    unfold HasIntegerSlopes at hn
    push Not at hn
    obtain ⟨t,ht⟩ := hn
    exact ⟨shearSwap t,fun i => sub_ne_zero.mpr (ht i)⟩

theorem HasIntegerSlopes.extension (hk : HasIntegerSlopes k) (f : k →+* K) :
    HasIntegerSlopes K ↔ Function.Surjective f := by
  constructor
  · intro h t
    obtain ⟨i,hi⟩ := h t
    have hn : (directions K i).1 ≠ 0 := by
      intro hx
      rw [hx,mul_zero] at hi
      exact ((direction_nonzero K i).resolve_left (not_not.mpr hx)) hi
    refine ⟨(i.val.2 : k)/(i.val.1 : k),?_⟩
    rw [map_div₀,map_intCast,map_intCast]
    exact (div_eq_iff hn).mpr hi
  · intro hs t
    obtain ⟨t,rfl⟩ := hs t
    obtain ⟨i,hi⟩ := hk t
    refine ⟨i,?_⟩
    rw [← directions_cast f i]
    exact (congrArg f hi).trans (map_mul f _ _)

theorem primitive_feasible (hk : HasIntegerSlopes k) (f : k →+* K) (d : ℝ) :
    d ∈ localFeasible array (directions K) ↔
      3 ≤ d ∨ (1 ≤ d ∧ ¬Function.Surjective f) := by
  rw [local_feasible,primitive_avoid,hk.extension f]

open scoped Classical in
theorem primitive_least (hk : HasIntegerSlopes k) (f : k →+* K) :
    IsLeast (localFeasible array (directions K))
      (if Function.Surjective f then 3 else 1) := by
  split
  next he =>
    refine ⟨(primitive_feasible hk f _).mpr (Or.inl le_rfl),?_⟩
    intro a ha
    exact ((primitive_feasible hk f _).mp ha).resolve_right (fun h1 => h1.2 he)
  next he =>
    refine ⟨(primitive_feasible hk f _).mpr (Or.inr ⟨le_rfl,he⟩),?_⟩
    intro a ha
    rcases (primitive_feasible hk f _).mp ha with h3|h1
    · linarith
    · exact h1.1

open scoped Classical in
theorem primitive_distance (hk : HasIntegerSlopes k) (f : k →+* K) :
    localDistance array (directions K) = if Function.Surjective f then 3 else 1 :=
  (primitive_least hk f).csInf_eq

theorem primitive_base (hk : HasIntegerSlopes k) : localDistance array (directions k) = 3 := by
  rw [primitive_distance hk (RingHom.id k),if_pos (show Function.Surjective (RingHom.id k)
    from fun x => ⟨x,rfl⟩)]

open scoped Classical in
theorem primitive_charZero (K : Type u) [Field K] [CharZero K] :
    localDistance array (directions K) = if Function.Surjective (Rat.castHom K) then 3 else 1 :=
  primitive_distance rational_slopes (Rat.castHom K)

open scoped Classical in
theorem primitive_charP (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] :
    localDistance array (directions K) =
      if Function.Surjective (ZMod.castHom (dvd_refl p) K) then 3 else 1 :=
  primitive_distance (residue_slopes p) (ZMod.castHom (dvd_refl p) K)

theorem universal_tensor_gap [Algebra k K] (hk : HasIntegerSlopes k)
    (hn : ¬Function.Surjective (algebraMap k K)) :
    (∀ b, ScalarExtension (localModel array (directions k) b)
      (localModel array (directions K) b)) ∧
    localDistance array (directions k) = 3 ∧ localDistance array (directions K) = 1 := by
  have e : Extended (directions k) (directions K) := directions_cast (algebraMap k K)
  exact ⟨e.local_extension array,primitive_base hk,
    by rw [primitive_distance hk (algebraMap k K),if_neg hn]⟩

end Primitive

/-! ## Failure of recovery from bounded-below observations

Keep any upper set of grades with a common lower bound on the second coordinate.
Set every fibre outside the upper set to zero. Over an infinite field only finitely
many gates can constrain a short interleaving of the resulting pair.
-/

section Cut
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
  {S : Set Point} {M N : Bifiltration K A} {F : A →ₗ[K] A} {d : ℝ}

open scoped Classical in
def cut (S : Set Point) (M : Bifiltration K A) : Bifiltration K A :=
  fun p => if p ∈ S then M p else ⊥

theorem cut_le (S : Set Point) (M : Bifiltration K A) (p : Point) : cut S M p ≤ M p := by
  by_cases h : p ∈ S <;> simp [cut,h]

theorem cut_mono (hs : IsUpperSet S) (hm : Monotone M) : Monotone (cut S M) := by
  intro p q hpq
  by_cases hp : p ∈ S
  · simpa [cut,hp,hs hpq hp] using hm hpq
  · simp [cut,hp]

theorem cut_moves (hs : IsUpperSet S) (hd : 0 ≤ d) (h : Moves M N d F) :
    Moves (cut S M) (cut S N) d F := by
  intro p x hx
  by_cases hp : p ∈ S
  · rw [cut,if_pos hp] at hx
    rw [cut,if_pos (hs (shift_le hd p) hp)]
    exact h _ _ hx
  · rw [cut,if_neg hp,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

def AmbientPair.cut (hs : IsUpperSet S) (hd : 0 ≤ d) (w : AmbientPair M N d) :
    AmbientPair (cut S M) (cut S N) d :=
  ⟨w.F,w.G,cut_moves hs hd w.hF,cut_moves hs hd w.hG,w.GF,w.FG⟩

end Cut

section Visible
variable {K : Type u} [Field K] {I : Type v} {l : Listing I} {r : ℝ}
  {u : I → K × K} {S : Set Point} {d : ℝ}

def visible (l : Listing I) (r : ℝ) (i : I) : Prop := l.edge i ≤ -r

theorem visible_finite (l : Listing I) (r : ℝ) : Finite {i : I // visible l r i} :=
  l.finite_prefix (-r,0)

theorem visible_gate {p : Point} (hr : r ≤ p.2) (hf : ¬Full l.loc p) {i : I}
    (hi : anchor l.loc (.gate i) ≤ p) : visible l r i := by
  have hn : ¬ anchor l.loc (.axis i) ≤ p :=
    fun ha => hf (.inl ⟨.axis i,.gate i,by simp,ha,hi⟩)
  have h2 : (anchor l.loc (.axis i)).2 = - l.edge i := by
    simp [anchor,Listing.edge,Listing.loc]
  by_contra he
  exact hn ⟨(l.axis_before_gate i).trans hi.1,
    h2.le.trans (by unfold visible at he; linarith)⟩

open scoped Classical in
def limited (l : Listing I) (r : ℝ) (u : I → K × K) (i : I) : K × K :=
  if visible l r i then u i else (0,1)

theorem limited_witness [Infinite K] (l : Listing I) (r : ℝ)
    (hu : ∀ i, (u i).1 ≠ 0 ∨ (u i).2 ≠ 0) :
    Nonempty (Witness (limited l r u)) := by
  haveI := visible_finite l r
  obtain ⟨t,ht⟩ := (Set.finite_range (fun i : {i : I // visible l r i} =>
    (u i.val).2 / (u i.val).1)).exists_notMem
  refine ⟨shearSwap t,?_⟩
  intro i
  by_cases hi : visible l r i
  · rw [limited,if_pos hi]
    change (u i).2 - t * (u i).1 ≠ 0
    intro he
    by_cases h0 : (u i).1 = 0
    · rw [h0,mul_zero,sub_zero] at he
      exact ((hu i).resolve_left (not_not.mpr h0)) he
    · exact ht ⟨⟨i,hi⟩,(div_eq_iff h0).mpr (sub_eq_zero.mp he)⟩
  · rw [limited,if_neg hi]
    change (1:K) - t*0 ≠ 0
    simp

variable [DecidableEq I]

theorem cut_limited (hs : ∀ p ∈ S, r ≤ p.2) (l : Listing I) (u : I → K × K) (b : Bool) :
    cut S (localModel l u b) = cut S (localModel l (limited l r u) b) := by
  funext p
  by_cases hp : p ∈ S
  · simp only [cut,hp,if_true,localModel,model]
    by_cases hf : Full l.loc p
    · rw [plane_full _ hf,plane_full _ hf]
    by_cases he : ∃ i, anchor l.loc i ≤ p
    · obtain ⟨i,hi⟩ := he
      rw [plane_proper _ hf hi,plane_proper _ hf hi]
      cases i with
      | core => rfl
      | axis i => rfl
      | gate i =>
        have hv := visible_gate (hs p hp) hf hi
        simp [flags,testLine,limited,hv]
    · rw [plane_empty _ hf he,plane_empty _ hf he]
  · simp [cut,hp]

def cutFeasible (S : Set Point) (l : Listing I) (u : I → K × K) : Set ℝ :=
  {d | 0 ≤ d ∧ Nonempty (Interleaving (cut S (localModel l u false))
    (cut S (localModel l u true)) d)}

theorem cut_upper [Infinite K] (hs : IsUpperSet S) (hr : ∀ p ∈ S, r ≤ p.2)
    (l : Listing I) (hu : ∀ i, (u i).1 ≠ 0 ∨ (u i).2 ≠ 0) (hd : 1 ≤ d) :
    d ∈ cutFeasible S l u := by
  refine ⟨by linarith,?_⟩
  rw [cut_limited hr _ _ false,cut_limited hr _ _ true]
  obtain ⟨A⟩ := limited_witness l r hu
  let w : AmbientPair (localModel l (limited l r u) false)
      (localModel l (limited l r u) true) d :=
    ⟨forward A,backward A,
      fun p x hx => ⟨forward_moves l.loc hd A p x hx.1,
        block_prefix (shift_le (by linarith) p) hx.2⟩,
      fun p x hx => ⟨backward_moves l.loc hd A p x hx.1,
        block_prefix (shift_le (by linarith) p) hx.2⟩,backward_forward A,forward_backward A⟩
  exact ⟨fromAmbient (w.cut hs (by linarith))⟩
theorem cut_lower {i : I} (hi : anchor l.loc (.gate i) ∈ S)
    (hd : d ∈ cutFeasible S l u) : 1 ≤ d := by
  obtain ⟨hd,⟨w⟩⟩ := hd
  by_contra! h1
  let p := anchor l.loc (.gate i)
  let z : cut S (localModel l u false) p :=
    ⟨front (u i) + probe K i,by rw [cut,if_pos hi]; exact local_gate l u i⟩
  have hz : (w.f.app _ z).val = 0 := by
    have h := cut_le S (localModel l u true) (shift d p) (w.f.app _ z).property
    have ha := at_shifted_start hd (show d < 3 by linarith) h
    change (w.f.app _ z).val ∈ if d < 1 then ⊥ else wall K i at ha
    rw [if_pos h1,Submodule.mem_bot] at ha
    exact ha
  have he := w.gf p z
  rw [show w.f.app _ z = 0 from Subtype.ext hz,map_zero] at he
  have he' := congrArg (fun x : Space K I => x.2 i) he
  change (0:K) = 0 + (Pi.single i (1:K) : I → K) i at he'
  simp at he'

theorem cut_exact [Infinite K] (hs : IsUpperSet S) (hr : ∀ p ∈ S, r ≤ p.2)
    {i : I} (hi : anchor l.loc (.gate i) ∈ S)
    (hu : ∀ i, (u i).1 ≠ 0 ∨ (u i).2 ≠ 0) : IsLeast (cutFeasible S l u) 1 :=
  ⟨cut_upper hs hr l hu le_rfl,fun _ hd => cut_lower hi hd⟩

end Visible

/-- All bounded-below upper-set observations admit shift one, while the whole pair
over the rational field requires shift three. The distance on each observation
containing the vertical test is attained at one. -/
theorem rational_obstruction :
    localDistance array (directions ℚ) = 3 ∧
    ∀ S : Set Point, IsUpperSet S → (∃ r, ∀ p ∈ S, r ≤ p.2) →
      1 ∈ cutFeasible S array (directions ℚ) ∧
      (anchor array.loc (.gate vertical) ∈ S →
        IsLeast (cutFeasible S array (directions ℚ)) 1) := by
  refine ⟨primitive_base rational_slopes,?_⟩
  rintro S hs ⟨r,hr⟩
  exact ⟨cut_upper hs hr array (direction_nonzero ℚ) le_rfl,
    fun hi => cut_exact hs hr hi (direction_nonzero ℚ)⟩

/-- The same compactness obstruction holds over every countably infinite field. -/
theorem countable_obstruction (k : Type w) [Field k] [Countable k] [Infinite k]
    [DecidableEq k] :
    localDistance (Listing.countable (Option k)) (lines (fun a : k => a)) = 3 ∧
    ∀ S : Set Point, IsUpperSet S → (∃ r, ∀ p ∈ S, r ≤ p.2) →
      1 ∈ cutFeasible S (Listing.countable (Option k)) (lines (fun a : k => a)) := by
  constructor
  · rw [local_distance,if_pos (show Function.Surjective (fun a : k => a) from fun a => ⟨a,rfl⟩)]
  · rintro S hs ⟨r,hr⟩
    apply cut_upper hs hr _ _ le_rfl
    rintro (_|x)
    · exact .inr one_ne_zero
    · exact .inl one_ne_zero

/-! ## Finite presentations using pairwise overlaps

A family of grades covers M if every nonzero fibre is attained at an earlier
grade in the family. Give the full fibre there as a generator space, and impose
the relation x_i = x_j on each common subspace at the join of the two grades.
The evaluation map, the relation spaces and the generator spaces all live
in fixed ambient modules. This proves pointwise exactness and compatibility
of the presentation with every inclusion.
-/

section Presentation
open scoped Classical
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
  {J : Type w} (M : Bifiltration K A) (a : J → Point)

def Covers : Prop :=
  ∀ p, M p = ⊥ ∨ ∃ i, a i ≤ p ∧ M (a i) = M p

abbrev Free := DirectSum J (fun i => ↥(M (a i)))

def put (i : J) : M (a i) →ₗ[K] Free M a :=
  DirectSum.lof K J (fun j => ↥(M (a j))) i

def eval : Free M a →ₗ[K] A :=
  DirectSum.toModule K J A (fun i => (M (a i)).subtype)

theorem eval_put (i : J) (x : M (a i)) : eval M a (put M a i x) = x.val := by
  unfold eval put
  rw [DirectSum.toModule_lof]
  rfl

def generated (p : Point) : Submodule K (Free M a) :=
  Submodule.span K {z | ∃ i, a i ≤ p ∧ ∃ x, z = put M a i x}

abbrev overlap (i j : J) := M (a i) ⊓ M (a j)

def difference (i j : J) : overlap M a i j →ₗ[K] Free M a :=
  (put M a i).comp (Submodule.inclusion inf_le_left) -
    (put M a j).comp (Submodule.inclusion inf_le_right)

def imposed (p : Point) : Submodule K (Free M a) :=
  Submodule.span K {z | ∃ i j, a i ⊔ a j ≤ p ∧ ∃ x, z = difference M a i j x}

theorem generated_mono : Monotone (generated M a) := by
  intro p q hpq
  apply Submodule.span_mono
  rintro z ⟨i,hi,x,rfl⟩
  exact ⟨i,hi.trans hpq,x,rfl⟩

theorem imposed_mono : Monotone (imposed M a) := by
  intro p q hpq
  apply Submodule.span_mono
  rintro z ⟨i,j,hij,x,rfl⟩
  exact ⟨i,j,hij.trans hpq,x,rfl⟩

variable {M a} {p : Point}

theorem put_generated {i : J} (hi : a i ≤ p) (x : M (a i)) :
    put M a i x ∈ generated M a p :=
  Submodule.subset_span ⟨i,hi,x,rfl⟩

theorem imposed_le (M : Bifiltration K A) (a : J → Point) (p : Point) :
    imposed M a p ≤ generated M a p ⊓ LinearMap.ker (eval M a) := by
  apply Submodule.span_le.mpr
  rintro z ⟨i,j,hij,x,rfl⟩
  constructor
  · exact Submodule.sub_mem _ (put_generated (le_sup_left.trans hij) _)
      (put_generated (le_sup_right.trans hij) _)
  · change eval M a (difference M a i j x) = 0
    rw [difference,LinearMap.sub_apply,map_sub,
        LinearMap.comp_apply,LinearMap.comp_apply,eval_put,eval_put]
    exact sub_self x.val

theorem generated_image (hm : Monotone M) (hc : Covers M a) (p : Point) :
    Submodule.map (eval M a) (generated M a p) = M p := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro z ⟨i,hi,x,rfl⟩
    change eval M a (put M a i x) ∈ M p
    rw [eval_put]
    exact hm hi x.property
  · rcases hc p with h|⟨i,hi,he⟩
    · rw [h]; exact bot_le
    · intro x hx
      let y : M (a i) := ⟨x,he.symm ▸ hx⟩
      exact ⟨put M a i y,put_generated hi y,eval_put _ _ _ _⟩

theorem generated_zero (hm : Monotone M) (hz : M p = ⊥) :
    generated M a p = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro z ⟨i,hi,x,rfl⟩
  have h := hm hi x.property
  rw [hz,Submodule.mem_bot] at h
  rw [show x = 0 from Subtype.ext h,map_zero]
  exact Submodule.zero_mem _

theorem generated_kernel (hm : Monotone M) (hc : Covers M a) (p : Point) :
    generated M a p ⊓ LinearMap.ker (eval M a) = imposed M a p := by
  refine le_antisymm ?_ (imposed_le _ _ _)
  rcases hc p with hz|⟨j,hj,he⟩
  · rw [generated_zero hm hz,bot_inf_eq]
    exact bot_le
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (M (a j)).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let T := (put M a j).comp (L.comp (eval M a))
  have hall : generated M a p ≤ (imposed M a p).comap (LinearMap.id - T) := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,hi,x,rfl⟩
    have hx : x.val ∈ M (a j) := he.symm ▸ hm hi x.property
    let y : M (a j) := ⟨x.val,hx⟩
    have hr : L x.val = y := LinearMap.congr_fun hL y
    change put M a i x - put M a j (L (eval M a (put M a i x))) ∈ imposed M a p
    rw [eval_put,hr]
    exact Submodule.subset_span ⟨i,j,sup_le hi hj,⟨x.val,x.property,hx⟩,rfl⟩
  intro z hz
  have hh := hall hz.1
  change z - put M a j (L (eval M a z)) ∈ imposed M a p at hh
  rwa [LinearMap.mem_ker.mp hz.2,map_zero,map_zero,sub_zero] at hh

structure ExactPresentation (M : Bifiltration K A) (a : J → Point) : Prop where
  mono : Monotone M
  finiteGrades : Finite J
  finiteGens : ∀ i, FiniteDimensional K (M (a i))
  finiteRels : ∀ i j, FiniteDimensional K (overlap M a i j)
  onto : ∀ p, Submodule.map (eval M a) (generated M a p) = M p
  exactAt : ∀ p, generated M a p ⊓ LinearMap.ker (eval M a) = imposed M a p

theorem Covers.presentation [Finite J] [FiniteDimensional K A] (hc : Covers M a)
    (hm : Monotone M) : ExactPresentation M a :=
  ⟨hm,inferInstance,fun _ => inferInstance,fun _ _ => inferInstance,
    generated_image hm hc,generated_kernel hm hc⟩

end Presentation

section ModelPresentation
variable {K : Type u} [Field K] {I : Type v}

instance [Finite I] : Finite (Arm I) := by
  let f : Arm I → Option (Bool × I)
    | .core => none
    | .axis i => some (false,i)
    | .gate i => some (true,i)
  apply Finite.of_injective f
  rintro (_|i|i) (_|j|j) he <;> simp [f] at he ⊢ <;> assumption

abbrev Stages (I : Type v) := (Arm I × Arm I) ⊕ (Arm I × Fin 4)

def stage (h : Placement (Arm I)) : Stages I → Point
  | .inl (a,b) => anchor h a ⊔ anchor h b
  | .inr (a,i) => shift i.val (anchor h a)

theorem shift_elapsed {J : Type*} (h : Placement J) (a : J) (t : ℝ) (p : Point) :
    shift t (anchor h a) ≤ p ↔ t ≤ elapsed h p a := by
  rw [elapsed,le_min_iff]
  change ((anchor h a).1 + t ≤ p.1 ∧ (anchor h a).2 + t ≤ p.2) ↔ _
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

variable [DecidableEq I]

theorem flag_step (u : I → K × K) (b : Bool) (a : Arm I) {t : ℝ} (ht : 0 ≤ t) :
    ∃ i : Fin 4, (i.val:ℝ) ≤ t ∧ (i.val:ℝ) < 3 ∧ flags u b a i.val = flags u b a t := by
  cases a with
  | core => exact ⟨0,by simpa using ht,by norm_num,rfl⟩
  | axis i => exact ⟨0,by simpa using ht,by norm_num,rfl⟩
  | gate i =>
    cases b
    · by_cases h : t < 2
      · exact ⟨0,by simpa using ht,by norm_num,by norm_num [flags,h]⟩
      · exact ⟨2,by norm_num; exact le_of_not_gt h,by norm_num,by norm_num [flags,h]⟩
    · by_cases h : t < 1
      · exact ⟨0,by simpa using ht,by norm_num,by norm_num [flags,h]⟩
      · exact ⟨1,by norm_num; exact le_of_not_gt h,by norm_num,by norm_num [flags,h]⟩

theorem model_cover (h : Placement (Arm I)) (u : I → K × K) (b : Bool) :
    Covers (model h u b) (stage h) := by
  intro p
  unfold model
  by_cases hf : Full h p
  · right
    rw [plane_full _ hf]
    rcases hf with ⟨a,c,hac,ha,hc⟩|⟨a,ha⟩
    · refine ⟨.inl (a,c),sup_le ha hc,plane_full _ (.inl ⟨a,c,hac,le_sup_left,le_sup_right⟩)⟩
    · have he : stage h (.inr (a,3)) = shift 3 (anchor h a) := by norm_num [stage]
      exact ⟨.inr (a,3),he.le.trans ha,plane_full _ (.inr ⟨a,he.ge⟩)⟩
  by_cases he : ∃ a, anchor h a ≤ p
  · obtain ⟨a,ha⟩ := he
    obtain ⟨i,hi,hi',eq⟩ := flag_step u b a (elapsed_nonneg ha)
    right
    refine ⟨.inr (a,i),(shift_elapsed h a _ p).mpr hi,?_⟩
    rw [stage,plane_anchor _ (Nat.cast_nonneg _) hi',plane_proper _ hf ha]
    exact eq
  · exact .inl (plane_empty _ hf he)

theorem model_pfd [Finite I] (h : Placement (Arm I)) (u : I → K × K) (b : Bool) (p : Point) :
    FiniteDimensional K (model h u b p) := by infer_instance

theorem model_presentation [Finite I] (h : Placement (Arm I)) (u : I → K × K) (b : Bool) :
    ExactPresentation (model h u b) (stage h) :=
  (model_cover h u b).presentation (model_mono _ _ _)

theorem seven_presentation (K : Type u) [Field K] (b : Bool) :
    ExactPresentation (model (finLayout 3) (three K) b) (stage (finLayout 3)) :=
  model_presentation _ _ _

end ModelPresentation

/-! ## Rank and Koszul comparisons

The concrete limit, colimit and Koszul definitions and their elementary
lemmas are adapted from R1/lean/ShortInverse.lean. We use finiteness of
the four fibres instead of finiteness of the ambient module.
-/

section Common
variable {K : Type u} [Field K]

def common {A : Type*} [AddCommGroup A] [Module K A] (M : Bifiltration K A) (S : Set Point) :
    Submodule K A := ⨅ p ∈ S, M p

theorem mem_common {A : Type*} [AddCommGroup A] [Module K A] {M : Bifiltration K A}
    {S : Set Point} {x : A} : x ∈ common M S ↔ ∀ p ∈ S, x ∈ M p := by
  simp only [common,Submodule.mem_iInf]

end Common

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

theorem koszul_formula [FiniteDimensional K X] [FiniteDimensional K Y]
    [FiniteDimensional K Z] [FiniteDimensional K T]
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

section Blind
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]

open scoped Classical in
theorem dim_inside_line {x : A} (hx : x ≠ 0) (H : Submodule K A)
    (hh : H ≤ Submodule.span K {x}) :
    Module.finrank K H = if x ∈ H then 1 else 0 := by
  split
  next h =>
    have he := le_antisymm hh ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
    rw [he,finrank_span_singleton hx]
  next h =>
    have he : H = ⊥ := by
      apply le_bot_iff.mp
      intro y hy
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp (hh hy)
      by_cases hr : r = 0
      · rw [hr,zero_smul]
        exact Submodule.zero_mem _
      · exact (h ((H.smul_mem_iff hr).mp hy)).elim
    rw [he,finrank_bot]

variable {I : Type w} [DecidableEq I] {u v : I → K × K} {h : Placement (Arm I)}
  {p : Point} {i : I}

def spike (u : I → K × K) (i : I) : Space K I := front (u i) + probe K i

theorem spike_coord (u : I → K × K) (i : I) : (spike u i).2 i = 1 := by
  simp [spike,front,probe]

theorem spike_ne (u : I → K × K) (i : I) : spike u i ≠ 0 := by
  intro h
  have he := spike_coord u i
  rw [h] at he
  exact zero_ne_one he

theorem spike_middle (u : I → K × K) (i : I) : spike u i ∉ middle K I := by
  intro h
  have he := congrFun (mem_middle.mp h) i
  rw [spike_coord] at he
  exact one_ne_zero he

theorem spike_axis (hu : u i ≠ 0) (j : I) : spike u i ∉ axis K j := by
  intro h
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  have he := congrArg Prod.fst hr
  simp [spike,front,probe] at he
  exact hu he.symm

theorem spike_test (u : I → K × K) (i j : I) : spike u i ∈ testLine u j ↔ i = j := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    by_contra hn
    have he := congrArg (fun z : Space K I => z.2 i) hr
    simp [spike,front,probe,Pi.single_eq_of_ne hn] at he
  · rintro rfl
    exact Submodule.subset_span (Set.mem_singleton _)

theorem spike_fibre (hu : u i ≠ 0) (hv : v i ≠ 0) (h : Placement (Arm I)) (p : Point) :
    spike u i ∈ model h u false p ↔ spike v i ∈ model h v false p := by
  unfold model
  by_cases hf : Full h p
  · simp [plane_full _ hf]
  by_cases he : ∃ a, anchor h a ≤ p
  · obtain ⟨a,ha⟩ := he
    rw [plane_proper _ hf ha,plane_proper _ hf ha]
    cases a with
    | core => exact iff_of_false (spike_middle _ _) (spike_middle _ _)
    | axis j => exact iff_of_false (spike_axis hu _) (spike_axis hv _)
    | gate j =>
      simp only [flags,Bool.false_eq_true,if_false]
      split
      · rw [spike_test,spike_test]
      · simp
  · simp [plane_empty _ hf he,spike_ne]

def Exposed (h : Placement (Arm I)) (p : Point) (i : I) : Prop :=
  ¬ Full h p ∧ anchor h (.gate i) ≤ p ∧ elapsed h p (.gate i) < 2

theorem exposed_line (he : Exposed h p i) (u : I → K × K) :
    model h u false p = Submodule.span K {spike u i} := by
  rw [model,plane_proper _ he.1 he.2.1]
  exact if_pos he.2.2

theorem unexposed (he : ¬ ∃ i, Exposed h p i) (u v : I → K × K) :
    model h u false p = model h v false p := by
  unfold model
  by_cases hf : Full h p
  · rw [plane_full _ hf,plane_full _ hf]
  by_cases ha : ∃ a, anchor h a ≤ p
  · obtain ⟨a,ha⟩ := ha
    rw [plane_proper _ hf ha,plane_proper _ hf ha]
    cases a with
    | core => rfl
    | axis i => rfl
    | gate i =>
      have ht : ¬ elapsed h p (.gate i) < 2 := fun h' => he ⟨i,hf,ha,h'⟩
      simp [flags,ht]
  · rw [plane_empty _ hf ha,plane_empty _ hf ha]

theorem intersection_mask (h : Placement (Arm I)) (C : Bifiltration K (Space K I))
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hc : ∀ i p, spike u i ∈ C p ↔ spike v i ∈ C p) (S : Set Point) :
    Module.finrank K (common (fun p => model h u false p ⊓ C p) S) =
      Module.finrank K (common (fun p => model h v false p ⊓ C p) S) := by
  classical
  by_cases he : ∃ p ∈ S, ∃ i, Exposed h p i
  · obtain ⟨p,hp,i,hi⟩ := he
    have hl (w : I → K × K) : common (fun p => model h w false p ⊓ C p) S ≤
        Submodule.span K {spike w i} := by
      intro x hx
      rw [←exposed_line hi w]
      exact (mem_common.mp hx p hp).1
    rw [dim_inside_line (spike_ne u i) _ (hl u),dim_inside_line (spike_ne v i) _ (hl v)]
    have hm : spike u i ∈ common (fun p => model h u false p ⊓ C p) S ↔
        spike v i ∈ common (fun p => model h v false p ⊓ C p) S := by
      simp only [mem_common,Submodule.mem_inf,spike_fibre (hu i) (hv i),hc]
    simp only [hm]
  · have hh : common (fun p => model h u false p ⊓ C p) S =
        common (fun p => model h v false p ⊓ C p) S := by
      ext z
      simp only [mem_common]
      exact forall_congr' fun p => forall_congr' fun hp => by
        rw [unexposed (fun hh => he ⟨p,hp,hh⟩) u v]
    rw [hh]

theorem equal_intersections (h : Placement (Arm I)) (hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (S : Set Point) :
    Module.finrank K (common (model h u false) S) =
      Module.finrank K (common (model h v false) S) := by
  have hh := intersection_mask h (fun _ => ⊤) hu hv (fun _ _ => by simp) S
  have he (w : I → K × K) :
      (fun p => model h w false p ⊓ ⊤) = model h w false := funext fun _ => inf_top_eq _
  rw [he u,he v] at hh
  exact hh

theorem local_intersections (l : Listing I) (hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (S : Set Point) :
    Module.finrank K (common (localModel l u false) S) =
      Module.finrank K (common (localModel l v false) S) :=
  intersection_mask l.loc (prefixSpace K l) hu hv (fun _ _ => Iff.rfl) S

end Blind

section Profiles
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
  {M N : Bifiltration K A}

structure SameProfile (M N : Bifiltration K A) : Prop where
  m : Monotone M
  n : Monotone N
  ranks : ∀ (S : Set Point) (_ : Linked S) (p : S),
    generalizedRank M S p = generalizedRank N S p
  squares : ∀ {x y z t : Point} (hy : y ≤ x) (hz : z ≤ x) (hty : t ≤ y) (htz : t ≤ z),
    koszul (m hy) (m hz) (m hty) (m htz) = koszul (n hy) (n hz) (n hty) (n htz)

theorem profile_of_intersections (hm : Monotone M) (hn : Monotone N)
    (hfm : ∀ p, FiniteDimensional K (M p)) (hfn : ∀ p, FiniteDimensional K (N p))
    (he : ∀ S, Module.finrank K (common M S) = Module.finrank K (common N S)) :
    SameProfile M N := by
  refine ⟨hm,hn,?_,?_⟩
  · intro S hs p
    rw [generalizedRank_eq _ hs,generalizedRank_eq _ hs,he S]
  · intro x y z t hy hz hty htz
    have h₁ (p : Point) : Module.finrank K (M p) = Module.finrank K (N p) := by
      have e := he {p}
      rwa [common_one,common_one] at e
    have h₂ := he {y,z}
    rw [common_two,common_two] at h₂
    letI := hfm
    letI := hfn
    rw [koszul_formula,koszul_formula,h₁ x,h₁ y,h₁ z,h₁ t,h₂]

variable {I : Type w} [DecidableEq I] {u v : I → K × K}

theorem equal_profile [Finite I] (h : Placement (Arm I)) (hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, v i ≠ 0) :
    SameProfile (model h u false) (model h v false) :=
  profile_of_intersections (model_mono _ _ _) (model_mono _ _ _)
    (model_pfd _ _ _) (model_pfd _ _ _) (equal_intersections h hu hv)

theorem local_profile (l : Listing I) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    SameProfile (localModel l u false) (localModel l v false) :=
  profile_of_intersections (local_mono _ _ _) (local_mono _ _ _)
    (local_pfd _ _ _) (local_pfd _ _ _) (local_intersections l hu hv)

theorem target_independent (h : Placement (Arm I)) (u v : I → K × K) :
    model h u true = model h v true := by
  have he : flags u true = flags v true := by
    funext i t
    cases i <;> rfl
  rw [model,model,he]

theorem local_target_independent (l : Listing I) (u v : I → K × K) :
    localModel l u true = localModel l v true := by
  funext p
  unfold localModel
  rw [target_independent _ u v]

end Profiles

section Triangle
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
  {M N U : Bifiltration K A} {d e : ℝ}

theorem shift_add (d e : ℝ) (p : Point) : shift e (shift d p) = shift (d+e) p := by
  simp [shift,add_assoc]

def Comparison.after (g : Comparison N U e) (f : Comparison M N d) {r : ℝ} (he : d+e = r) :
    Comparison M U r where
  app p := ((U (shift e (shift d p))).subtype.comp
    ((g.app (shift d p)).comp (f.app p))).codRestrict (U (shift r p))
    (fun x => by rw [←he,←shift_add]; exact (g.app _ (f.app p x)).property)
  natural h _ _ hv := g.natural (shift_mono d h) _ _ (f.natural h _ _ hv)

theorem after_eq (g : Comparison N U e) (f : Comparison M N d) {r : ℝ} (he : d+e = r)
    (p : Point) (x : M p) :
    ((g.after f he).app p x).val = (g.app (shift d p) (f.app p x)).val := rfl

/-- Composition, with no local finiteness or terminal-fibre hypothesis. -/
def glue (hm : Monotone M) (hn : Monotone N) (hu : Monotone U)
    (w : Interleaving M N d) (v : Interleaving N U e) :
    Interleaving M U (d+e) where
  f := v.f.after w.f rfl
  g := w.g.after v.g (add_comm e d)
  gf := by
    intro p x
    rw [after_eq]
    apply Eq.trans _ (w.gf p x)
    apply coincide hn w.g
    apply Eq.trans _ (v.gf _ _)
    exact coincide hu v.g _ _ (after_eq _ _ _ _ _)
  fg := by
    intro p x
    rw [after_eq]
    apply Eq.trans _ (v.fg p x)
    apply coincide hn v.f
    apply Eq.trans _ (w.fg _ _)
    exact coincide hm w.f _ _ (after_eq _ _ _ _ _)

def shifts (M N : Bifiltration K A) : Set ℝ := {d | 0 ≤ d ∧ Nonempty (Interleaving M N d)}

theorem two_of_gap (hm : Monotone M) (hn : Monotone N) (hu : Monotone U)
    (h : IsLeast (shifts M U) 3) (hv : 1 ∈ shifts N U) (hw : 2 ∈ shifts M N) :
    IsLeast (shifts M N) 2 := by
  refine ⟨hw,?_⟩
  rintro t ⟨ht,⟨w⟩⟩
  obtain ⟨_,⟨v⟩⟩ := hv
  have h3 := h.2 (show t+1 ∈ shifts M U from ⟨by linarith,⟨glue hm hn hu w v⟩⟩)
  linarith

end Triangle

/-! ## A sharp triangle invisible to ranks and square homology -/

section Separation

variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]

/-- The ranks compare the first and second sources. The third diagram is a common reference. -/
structure Separation (M W N : Bifiltration K A) : Prop where
  profile : SameProfile M W
  mono : Monotone N
  three : IsLeast (shifts M N) 3
  one : IsLeast (shifts W N) 1
  two : IsLeast (shifts M W) 2

theorem Separation.distances {M W N : Bifiltration K A} (h : Separation M W N) :
    sInf (shifts M N) = 3 ∧ sInf (shifts W N) = 1 ∧ sInf (shifts M W) = 2 :=
  ⟨h.three.csInf_eq,h.one.csInf_eq,h.two.csInf_eq⟩

variable {I : Type w} [DecidableEq I] {u v : I → K × K}

theorem sources_include (h : Placement (Arm I)) (u v : I → K × K) (p : Point) :
    model h u false p ≤ model h v false (shift 2 p) := by
  intro x hx
  apply plane_transport (B := flags u false) (C := flags v false)
      (LinearMap.id : Lin K I) (show (0:ℝ) ≤ 2 by norm_num) le_rfl _ x hx
  intro a t s y h0 hs _ hy
  cases a with
  | core => exact hy
  | axis i => exact hy
  | gate i =>
    change y ∈ if s < 2 then testLine v i else ⊤
    rw [if_neg (by linarith : ¬s < 2)]
    exact Submodule.mem_top

theorem sources_two (h : Placement (Arm I)) (u v : I → K × K) :
    2 ∈ shifts (model h u false) (model h v false) :=
  ⟨by norm_num,⟨fromAmbient ⟨LinearMap.id,LinearMap.id,
    fun p _ hx => sources_include h u v p hx,
    fun p _ hx => sources_include h v u p hx,fun _ => rfl,fun _ => rfl⟩⟩⟩

theorem local_sources_two (l : Listing I) (u v : I → K × K) :
    2 ∈ shifts (localModel l u false) (localModel l v false) :=
  ⟨by norm_num,⟨fromAmbient ⟨LinearMap.id,LinearMap.id,
    fun p _ hx => ⟨sources_include l.loc u v p hx.1,
      prefix_mono l K (shift_le (by norm_num : (0:ℝ) ≤ 2) p) hx.2⟩,
    fun p _ hx => ⟨sources_include l.loc v u p hx.1,
      prefix_mono l K (shift_le (by norm_num : (0:ℝ) ≤ 2) p) hx.2⟩,
    fun _ => rfl,fun _ => rfl⟩⟩⟩

def constantDir (K : Type u) [Field K] (I : Type w) : I → K × K := fun _ => (0,1)

omit [DecidableEq I] in
theorem constant_ne (K : Type u) [Field K] (i : I) : constantDir K I i ≠ 0 :=
  fun he => one_ne_zero (congrArg Prod.snd he)

theorem constant_witness (K : Type u) [Field K] (I : Type w) :
    Nonempty (Witness (constantDir K I)) := by
  refine ⟨shearSwap 0,?_⟩
  intro i
  change (1:K) - 0*0 ≠ 0
  simp

theorem source_separation [Finite I] [Nonempty I] (h : Placement (Arm I))
    (hu : ∀ i, u i ≠ 0) (hn : ¬ Nonempty (Witness u)) :
    Separation (model h u false) (model h (constantDir K I) false) (model h u true) := by
  classical
  have h3 : IsLeast (shifts (model h u false) (model h u true)) 3 := by
    change IsLeast (feasible h u) 3
    simpa only [if_neg hn] using (least_shift (h := h) (u := u))
  have h1 : IsLeast (shifts (model h (constantDir K I) false) (model h u true)) 1 := by
    rw [target_independent h u (constantDir K I)]
    change IsLeast (feasible h (constantDir K I)) 1
    simpa only [if_pos (constant_witness K I)] using
      (least_shift (h := h) (u := constantDir K I))
  exact ⟨equal_profile h hu (constant_ne K),model_mono _ _ _,h3,h1,
    two_of_gap (model_mono _ _ _) (model_mono _ _ _) (model_mono _ _ _)
      h3 h1.1 (sources_two _ _ _)⟩

theorem local_separation [Nonempty I] (l : Listing I)
    (hu : ∀ i, u i ≠ 0) (hn : ¬ Nonempty (Witness u)) :
    Separation (localModel l u false) (localModel l (constantDir K I) false)
      (localModel l u true) := by
  have h3 : IsLeast (shifts (localModel l u false) (localModel l u true)) 3 := by
    change IsLeast (localFeasible l u) 3
    exact ⟨local_feasible.mpr (.inl le_rfl),fun _ hx =>
      (local_feasible.mp hx).resolve_right (fun h => hn h.2)⟩
  have h1 : IsLeast (shifts (localModel l (constantDir K I) false)
      (localModel l u true)) 1 := by
    rw [local_target_independent l u (constantDir K I)]
    change IsLeast (localFeasible l (constantDir K I)) 1
    refine ⟨local_feasible.mpr (.inr ⟨le_rfl,constant_witness _ _⟩),?_⟩
    intro a ha
    rcases local_feasible.mp ha with h|h
    · linarith
    · exact h.1
  exact ⟨local_profile l hu (constant_ne K),local_mono _ _ _,h3,h1,
    two_of_gap (local_mono _ _ _) (local_mono _ _ _) (local_mono _ _ _)
      h3 h1.1 (local_sources_two _ _ _)⟩

omit [DecidableEq I] in
theorem lines_ne (f : I → K) (i : Option I) : lines f i ≠ 0 := by
  cases i <;> simp [lines]

theorem finite_separation (K : Type u) [Field K] [Fintype K] [DecidableEq K] :
    Separation (model (finiteLayout (Option K)) (lines (fun a : K => a)) false)
      (model (finiteLayout (Option K)) (constantDir K (Option K)) false)
      (model (finiteLayout (Option K)) (lines (fun a : K => a)) true) :=
  source_separation _ (lines_ne _) (fun ex => (avoid_iff _).mp ex (fun t => ⟨t,rfl⟩))

theorem binary_separation :
    Separation (model (finLayout 3) (three (ZMod 2)) false)
      (model (finLayout 3) (constantDir (ZMod 2) (Fin 3)) false)
      (model (finLayout 3) (three (ZMod 2)) true) := by
  apply source_separation
  · intro i
    unfold three
    split
    · simp
    · split <;> simp
  · intro h
    have he := distance_small (finLayout 3) h
    rw [seven_binary] at he
    norm_num at he

theorem countable_separation (K : Type u) [Field K] [Countable K] [DecidableEq K] :
    Separation (localModel (Listing.countable (Option K)) (lines (fun a : K => a)) false)
      (localModel (Listing.countable (Option K)) (constantDir K (Option K)) false)
      (localModel (Listing.countable (Option K)) (lines (fun a : K => a)) true) :=
  local_separation _ (lines_ne _) (fun ex => (avoid_iff _).mp ex (fun t => ⟨t,rfl⟩))

theorem primitive_separation (hk : HasIntegerSlopes K) :
    Separation (localModel array (directions K) false)
      (localModel array (constantDir K Primitive) false)
      (localModel array (directions K) true) := by
  apply local_separation
  · intro i he
    rcases direction_nonzero K i with h|h
    · exact h (congrArg Prod.fst he)
    · exact h (congrArg Prod.snd he)
  · exact fun ex => (primitive_avoid K).mp ex hk

end Separation

/-! ## The metric on the sources

A shift strictly below two can only identify two sources if their marked
directions are projectively equivalent, with the original labels fixed.
If this condition holds then shift zero is possible.
-/

section Cross
variable {K : Type u} [Field K] {I : Type v} {u v : I → K × K} {d : ℝ}
  {h : Placement (Arm I)}

def Projective (u v : I → K × K) : Prop :=
  ∃ (A : (K × K) ≃ₗ[K] (K × K)) (c : I → K), (∀ i, c i ≠ 0) ∧ ∀ i, A (u i) = c i • v i

variable [DecidableEq I]

theorem cross_read (hd : 0 ≤ d) (h2 : d < 2)
    (w : Interleaving (model h u false) (model h v false) d) : Projective u v := by
  have hg : d < 3 := by linarith
  let z : AmbientPair (model h u false) (model h v false) d :=
    planeEquiv .core (flags_mono u false) (flags_mono v false) w
  have hf := moves_marked hd hg z.hF
  have hr := moves_marked hd hg z.hG
  let A : (K × K) ≃ₗ[K] (K × K) := LinearEquiv.ofLinear (topBlock z.F) (topBlock z.G)
    (core_inv hr z.FG) (core_inv hf z.GF)
  refine ⟨A,diagValue z.F,?_,?_⟩
  · intro i hi
    have he := z.GF (probe K i)
    rw [hf.axis,hi,zero_smul,map_zero] at he
    exact probe_nonzero K i he.symm
  · intro i
    have hx : spike u i ∈ flags u false (.gate i) 0 := by
      change spike u i ∈ if (0:ℝ) < 2 then testLine u i else ⊤
      rw [if_pos (by norm_num : (0:ℝ) < 2)]
      exact (spike_test u i i).mpr rfl
    have he := moves_start hd hg z.hF (.gate i) _ hx
    change z.F (spike u i) ∈ if d < 2 then testLine v i else ⊤ at he
    rw [if_pos h2] at he
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
    change r • (front (v i) + probe K i) = z.F (front (u i) + probe K i) at hr
    rw [map_add,hf.core,hf.axis] at hr
    have hv := congrArg (fun x : Space K I => x.2 i) hr
    have hr' : r = diagValue z.F i := by simpa [front,probe] using hv
    subst r
    have ht := congrArg Prod.fst hr
    change topBlock z.F (u i) = _
    simpa [front,probe] using ht.symm

theorem cross_moves (h : Placement (Arm I)) (hd : 0 ≤ d)
    (B : (K × K) →ₗ[K] (K × K)) (c : I → K)
    (he : ∀ i, B (u i) = c i • v i) :
    Moves (model h u false) (model h v false) d (block B c) := by
  intro p
  apply plane_transport _ hd le_rfl
  intro a t s x _ hs _ hx
  cases a with
  | core => exact (marked_block _ _).core_mem _ hx
  | axis i => exact (marked_block _ _).axis_mem i _ hx
  | gate i =>
    change x ∈ if t < 2 then testLine u i else ⊤ at hx
    change block B c x ∈ if s < 2 then testLine v i else ⊤
    by_cases hs' : s < 2
    · rw [if_pos hs']
      rw [if_pos (by linarith : t < 2)] at hx
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul,map_add,front_block,probe_block,he]
      apply Submodule.smul_mem
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c i,?_⟩
      rw [smul_add]
      exact congrArg (· + c i • probe K i) (Prod.ext rfl (smul_zero _))
    · rw [if_neg hs']; exact Submodule.mem_top

theorem Projective.build (hu : Projective u v) (h : Placement (Arm I)) (hd : 0 ≤ d) :
    d ∈ shifts (model h u false) (model h v false) := by
  obtain ⟨A,c,hc,he⟩ := hu
  have hi (i : I) : A.symm (v i) = (c i)⁻¹ • u i := by
    apply A.injective
    rw [A.apply_symm_apply,map_smul,he,smul_smul,inv_mul_cancel₀ (hc i),one_smul]
  exact ⟨hd,⟨fromAmbient
    ⟨block A.toLinearMap c,block A.symm.toLinearMap (fun i => (c i)⁻¹),
      cross_moves h hd _ _ he,cross_moves h hd _ _ hi,
      block_inverse (fun x => A.symm_apply_apply x) (fun i => inv_mul_cancel₀ (hc i)),
      block_inverse (fun x => A.apply_symm_apply x) (fun i => mul_inv_cancel₀ (hc i))⟩⟩⟩

theorem cross_least (h : Placement (Arm I)) (hn : ¬Projective u v) :
    IsLeast (shifts (model h u false) (model h v false)) 2 := by
  refine ⟨sources_two h _ _,?_⟩
  rintro d ⟨hd,⟨w⟩⟩
  exact le_of_not_gt (fun h2 => hn (cross_read hd h2 w))

open scoped Classical in
theorem cross_distance (h : Placement (Arm I)) (u v : I → K × K) :
    sInf (shifts (model h u false) (model h v false)) = if Projective u v then 0 else 2 := by
  split
  next hp =>
    have h0 : IsLeast (shifts (model h u false) (model h v false)) 0 :=
      ⟨hp.build h le_rfl,fun _ h => h.1⟩
    exact h0.csInf_eq
  next hp => exact (cross_least h hp).csInf_eq

end Cross

section Family
variable {K : Type u} [Field K] {I : Type v}

def calibrated (f : I → K) : Fin 3 ⊕ I → K × K
  | .inl i => three K i
  | .inr j => (1,f j)

theorem calibrated_ne (f : I → K) (i : Fin 3 ⊕ I) : calibrated f i ≠ 0 := by
  cases i with
  | inl j => fin_cases j <;> simp [calibrated,three]
  | inr j => simp [calibrated]

theorem calibrated_equivalence (f g : I → K) :
    Projective (calibrated f) (calibrated g) ↔ f = g := by
  constructor
  · rintro ⟨A,c,hc,he⟩
    have h0 : A (1,0) = (c (.inl 0),0) := by
      simpa [calibrated,three] using he (.inl 0)
    have h1 : A (0,1) = (0,c (.inl 1)) := by
      simpa [calibrated,three] using he (.inl 1)
    have h2 : A (1,1) = (c (.inl 2),c (.inl 2)) := by
      simpa [calibrated,three] using he (.inl 2)
    have ha (t : K) : A (1,t) = (c (.inl 0),t*c (.inl 1)) := by
      rw [show ((1,t):K×K) = (1,0) + t • ((0,1):K×K) by simp,map_add,map_smul,h0,h1]
      simp
    rw [ha,one_mul,Prod.mk.injEq] at h2
    funext i
    have hi : A (1,f i) = (c (.inr i),c (.inr i) * g i) := by
      simpa [calibrated] using he (.inr i)
    rw [ha,Prod.mk.injEq] at hi
    have e := hi.2
    rw [← hi.1,h2.1,h2.2,mul_comm (f i)] at e
    exact mul_left_cancel₀ (hc _) e
  · rintro rfl
    exact ⟨LinearEquiv.refl K _,fun _ => 1,fun _ => one_ne_zero,fun _ => (one_smul _ _).symm⟩

theorem equilateral [Finite I] [DecidableEq I] (h : Placement (Arm (Fin 3 ⊕ I)))
    (f g : I → K) (hne : f ≠ g) :
    SameProfile (model h (calibrated f) false) (model h (calibrated g) false) ∧
    IsLeast (shifts (model h (calibrated f) false) (model h (calibrated g) false)) 2 :=
  ⟨equal_profile h (calibrated_ne f) (calibrated_ne g),
    cross_least h (fun hp => hne ((calibrated_equivalence f g).mp hp))⟩

theorem three_to_constant (K : Type u) [Field K] :
    ¬ Projective (three K) (constantDir K (Fin 3)) := by
  rintro ⟨A,c,_,he⟩
  have h0 : (A (1,0)).1 = 0 := by
    simpa [three,constantDir] using congrArg Prod.fst (he 0)
  have h1 : (A (0,1)).1 = 0 := by
    simpa [three,constantDir] using congrArg Prod.fst (he 1)
  obtain ⟨z,hz⟩ := A.surjective (1,0)
  have hd : z = z.1 • ((1,0):K×K) + z.2 • ((0,1):K×K) := by simp
  have hv := congrArg Prod.fst hz
  rw [hd,map_add,map_smul,map_smul] at hv
  change z.1 * (A (1,0)).1 + z.2 * (A (0,1)).1 = 1 at hv
  simp [h0,h1] at hv

/-- The binary triangle changes from (3,1,2) to (1,1,2) over every proper extension.
The distance between the two sources is two over every coefficient field. -/
theorem seven_triangle (K : Type u) [Field K] :
    SameProfile (model (finLayout 3) (three K) false)
      (model (finLayout 3) (constantDir K (Fin 3)) false) ∧
    distance (finLayout 3) (constantDir K (Fin 3)) = 1 ∧
    IsLeast (shifts (model (finLayout 3) (three K) false)
      (model (finLayout 3) (constantDir K (Fin 3)) false)) 2 := by
  refine ⟨equal_profile _ ?_ (constant_ne K),distance_small _ (constant_witness K _),
    cross_least _ (three_to_constant K)⟩
  intro i
  fin_cases i <;> simp [three]

end Family

/-! ## Coefficient extension preserves the measured ranks of each endpoint

At a nonempty set of grades a single member bounds the coordinate support of
the whole intersection. Thus the same finite-coordinate descent argument
applies even to intersections over uncountable sets of real grades.
-/

section BaseRanks
variable {k : Type w} [Field k] {K : Type u} [Field K] [Algebra k K] {I : Type v}
  {M : Bifiltration k (Space k I)} {N : Bifiltration K (Space K I)}

structure BaseProfile (M : Bifiltration k (Space k I)) (N : Bifiltration K (Space K I))
    : Prop extends ScalarExtension M N where
  ranks : ∀ (S : Set Point) (_ : Linked S) (p : S),
    generalizedRank M S p = generalizedRank N S p
  squares : ∀ {x y z t : Point} (hy : y ≤ x) (hz : z ≤ x) (hty : t ≤ y) (htz : t ≤ z),
    koszul (source hy) (source hz) (source hty) (source htz) =
    koszul (target hy) (target hz) (target hty) (target htz)

theorem common_base_dim (e : ScalarExtension M N)
    (hr : ∀ p, Returns (M p) (N p)) (S : Set Point) {p : Point} (hp : p ∈ S)
    {P : I → Prop} [Finite {i : I // P i}] (hx : Supported (M p) P) (hy : Supported (N p) P) :
    Module.finrank k (common M S) = Module.finrank K (common N S) := by
  have h : Casts (common M S) (common N S) :=
    fun x h => mem_common.mpr (fun q hq => e.send q x (mem_common.mp h q hq))
  have hs : Returns (common M S) (common N S) :=
    fun L y h => mem_common.mpr (fun q hq => hr q L y (mem_common.mp h q hq))
  have bx : Supported (common M S) P := fun x h => hx x (mem_common.mp h p hp)
  have by' : Supported (common N S) P := fun y h => hy y (mem_common.mp h p hp)
  have he := (base_of_returns h hs bx by').equiv.finrank_eq
  rwa [Module.finrank_baseChange] at he

theorem ScalarExtension.profile (e : ScalarExtension M N)
    (hfm : ∀ p, FiniteDimensional k (M p)) (hfn : ∀ p, FiniteDimensional K (N p))
    (he : ∀ S, S.Nonempty → Module.finrank k (common M S) = Module.finrank K (common N S)) :
    BaseProfile M N := by
  refine ⟨e,?_,?_⟩
  · intro S hs p
    rw [generalizedRank_eq _ hs,generalizedRank_eq _ hs,he S ⟨_,p.property⟩]
  · intro x y z t hy hz hty htz
    have h₁ (p : Point) : Module.finrank k (M p) = Module.finrank K (N p) := by
      have h := he {p} ⟨p,by simp⟩
      rwa [common_one,common_one] at h
    have h₂ := he {y,z} ⟨y,by simp⟩
    rw [common_two,common_two] at h₂
    letI := hfm
    letI := hfn
    rw [koszul_formula,koszul_formula,h₁ x,h₁ y,h₁ z,h₁ t,h₂]

variable [DecidableEq I] {u : I → k × k} {v : I → K × K}

theorem Extended.model_profile [Finite I] (e : Extended u v) (a : Placement (Arm I))
    (b : Bool) : BaseProfile (model a u b) (model a v b) := by
  apply (e.model_extension a b).profile (model_pfd _ _ _) (model_pfd _ _ _)
  rintro S ⟨p,hp⟩
  refine common_base_dim (e.model_extension a b) ?_ S hp (P := fun _ => True) ?_ ?_
  · exact fun _ L _ hz => entrywise_model (map_zero L) (e.coeff L) _ _ _ hz
  all_goals exact fun _ _ _ hn => (hn trivial).elim

theorem Extended.local_profile (e : Extended u v) (l : Listing I) (b : Bool) :
    BaseProfile (localModel l u b) (localModel l v b) := by
  apply (e.local_extension l b).profile (local_pfd _ _ _) (local_pfd _ _ _)
  rintro S ⟨p,hp⟩
  haveI := l.finite_prefix p
  refine common_base_dim (e.local_extension l b) ?_ S hp (P := fun i => l.edge i ≤ p.1) ?_ ?_
  · exact fun _ L _ hz => entrywise_local (map_zero L) (e.coeff L) _ _ _ hz
  all_goals exact fun _ hy _ hn => hy.2 _ (lt_of_not_ge hn)

theorem binary_profile_gap (K : Type u) [Field K] [Algebra (ZMod 2) K] (hk : Wide K) :
    (∀ b, BaseProfile (model (finLayout 3) (three (ZMod 2)) b)
        (model (finLayout 3) (three K) b)) ∧
    distance (finLayout 3) (three (ZMod 2)) = 3 ∧
    distance (finLayout 3) (three K) = 1 := by
  have e : Extended (three (ZMod 2)) (three K) := seven_directions _ _ (algebraMap _ _)
  exact ⟨e.model_profile _,seven_extension K hk⟩

theorem universal_profile_gap (hk : HasIntegerSlopes k)
    (hn : ¬Function.Surjective (algebraMap k K)) :
    (∀ b, BaseProfile (localModel array (directions k) b)
      (localModel array (directions K) b)) ∧
    localDistance array (directions k) = 3 ∧ localDistance array (directions K) = 1 := by
  have e : Extended (directions k) (directions K) := directions_cast (algebraMap k K)
  exact ⟨e.local_profile array,(universal_tensor_gap hk hn).2⟩

end BaseRanks

/-! ## Stability and the error of any predictor determined by the profile

For fixed reference N, a shift-s comparison between two inputs changes their
finite distances to N by at most s. The proof works with infima that need not
be attained. The examples attain the bound, and any real prediction using
only the profile has worst absolute error at least one on the two sources.
-/

section Stability
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
  {M W N X Y : Bifiltration K A} {s t : ℝ}

theorem shifts_symm (h : s ∈ shifts M W) : s ∈ shifts W M := by
  obtain ⟨h,⟨w⟩⟩ := h
  exact ⟨h,⟨⟨w.g,w.f,w.fg,w.gf⟩⟩⟩

theorem shifts_add (hm : Monotone M) (hw : Monotone W) (hn : Monotone N)
    (hs : s ∈ shifts M W) (ht : t ∈ shifts W N) : s+t ∈ shifts M N := by
  obtain ⟨hs,⟨w⟩⟩ := hs
  obtain ⟨ht,⟨v⟩⟩ := ht
  exact ⟨add_nonneg hs ht,⟨glue hm hw hn w v⟩⟩

theorem shifts_bdd (M N : Bifiltration K A) : BddBelow (shifts M N) :=
  ⟨0,fun _ h => h.1⟩

theorem radius_upper (hm : Monotone M) (hw : Monotone W) (hn : Monotone N)
    (hs : s ∈ shifts M W) (hne : (shifts W N).Nonempty) :
    sInf (shifts M N) ≤ s + sInf (shifts W N) := by
  have hh : sInf (shifts M N) - s ≤ sInf (shifts W N) := by
    apply le_csInf hne
    intro t ht
    have he := csInf_le (shifts_bdd M N) (shifts_add hm hw hn hs ht)
    linarith
  linarith

theorem radius_stability (hm : Monotone M) (hw : Monotone W) (hn : Monotone N)
    (hs : s ∈ shifts M W) (hne : (shifts W N).Nonempty) :
    |sInf (shifts M N) - sInf (shifts W N)| ≤ s := by
  have he : (shifts M N).Nonempty := by
    obtain ⟨t,ht⟩ := hne
    exact ⟨s+t,shifts_add hm hw hn hs ht⟩
  have h1 := radius_upper hm hw hn hs hne
  have h2 := radius_upper hw hm hn (shifts_symm hs) he
  rw [abs_le]
  constructor <;> linarith

theorem radius_iso (hm : Monotone M) (hw : Monotone W) (hn : Monotone N)
    (hs : 0 ∈ shifts M W) (hne : (shifts W N).Nonempty) :
    sInf (shifts M N) = sInf (shifts W N) :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (radius_stability hm hw hn hs hne))

theorem Separation.sharp (h : Separation M W N) :
    |sInf (shifts M N) - sInf (shifts W N)| = sInf (shifts M W) := by
  rw [h.three.csInf_eq,h.one.csInf_eq,h.two.csInf_eq]
  norm_num

theorem Separation.robust (h : Separation M W N) (hx : Monotone X) (hy : Monotone Y)
    (hs : s ∈ shifts M X) (ht : t ∈ shifts W Y) :
    2 - s - t ≤ sInf (shifts X N) - sInf (shifts Y N) := by
  have h1 := radius_stability hx h.profile.m h.mono (shifts_symm hs) ⟨3,h.three.1⟩
  have h2 := radius_stability hy h.profile.n h.mono (shifts_symm ht) ⟨1,h.one.1⟩
  rw [h.three.csInf_eq,abs_le] at h1
  rw [h.one.csInf_eq,abs_le] at h2
  linarith

theorem Separation.profile_error (h : Separation M W N) (predict : Bifiltration K A → ℝ)
    (fixed : ∀ U V, SameProfile U V → predict U = predict V) :
    1 ≤ max |predict M - sInf (shifts M N)| |predict W - sInf (shifts W N)| := by
  rw [h.three.csInf_eq,h.one.csInf_eq,fixed M W h.profile]
  rcases le_total (predict W) 2 with hw|hw
  · apply le_max_of_le_left
    exact le_trans (by linarith : 1 ≤ -(predict W - 3)) (neg_le_abs _)
  · apply le_max_of_le_right
    exact le_trans (by linarith : 1 ≤ predict W - 1) (le_abs_self _)

theorem Separation.error_attained (h : Separation M W N) :
    max |2 - sInf (shifts M N)| |2 - sInf (shifts W N)| = 1 := by
  rw [h.three.csInf_eq,h.one.csInf_eq]
  norm_num

end Stability

end TensorTDA.R2.FieldGap
end

#print axioms TensorTDA.R2.FieldGap.model_mono
#print axioms TensorTDA.R2.FieldGap.terminalEquiv
#print axioms TensorTDA.R2.FieldGap.classification
#print axioms TensorTDA.R2.FieldGap.feasible_iff
#print axioms TensorTDA.R2.FieldGap.least_shift
#print axioms TensorTDA.R2.FieldGap.line_distance
#print axioms TensorTDA.R2.FieldGap.avoid_iff
#print axioms TensorTDA.R2.FieldGap.prime_template
#print axioms TensorTDA.R2.FieldGap.charP_gap
#print axioms TensorTDA.R2.FieldGap.seven_distance
#print axioms TensorTDA.R2.FieldGap.seven_binary
#print axioms TensorTDA.R2.FieldGap.seven_extension
#print axioms TensorTDA.R2.FieldGap.seven_finite
#print axioms TensorTDA.R2.FieldGap.seven_dim
#print axioms TensorTDA.R2.FieldGap.lineClassification
#print axioms TensorTDA.R2.FieldGap.count
#print axioms TensorTDA.R2.FieldGap.local_mono
#print axioms TensorTDA.R2.FieldGap.local_pfd
#print axioms TensorTDA.R2.FieldGap.localClassification
#print axioms TensorTDA.R2.FieldGap.local_feasible
#print axioms TensorTDA.R2.FieldGap.local_distance
#print axioms TensorTDA.R2.FieldGap.countable_field_gap
#print axioms TensorTDA.R2.FieldGap.charZero_gap
#print axioms TensorTDA.R2.FieldGap.base_of_returns
#print axioms TensorTDA.R2.FieldGap.ScalarExtension.tensorIso_natural
#print axioms TensorTDA.R2.FieldGap.binary_gap_tensor
#print axioms TensorTDA.R2.FieldGap.finite_gap_tensor
#print axioms TensorTDA.R2.FieldGap.countable_gap_tensor
#print axioms TensorTDA.R2.FieldGap.primitive_avoid
#print axioms TensorTDA.R2.FieldGap.primitive_feasible
#print axioms TensorTDA.R2.FieldGap.primitive_charP
#print axioms TensorTDA.R2.FieldGap.primitive_charZero
#print axioms TensorTDA.R2.FieldGap.universal_tensor_gap
#print axioms TensorTDA.R2.FieldGap.cut_exact
#print axioms TensorTDA.R2.FieldGap.rational_obstruction
#print axioms TensorTDA.R2.FieldGap.countable_obstruction
#print axioms TensorTDA.R2.FieldGap.generated_kernel
#print axioms TensorTDA.R2.FieldGap.generated_image
#print axioms TensorTDA.R2.FieldGap.model_presentation
#print axioms TensorTDA.R2.FieldGap.seven_presentation
#print axioms TensorTDA.R2.FieldGap.generalizedRank_eq
#print axioms TensorTDA.R2.FieldGap.koszul_formula
#print axioms TensorTDA.R2.FieldGap.equal_profile
#print axioms TensorTDA.R2.FieldGap.local_profile
#print axioms TensorTDA.R2.FieldGap.binary_separation
#print axioms TensorTDA.R2.FieldGap.finite_separation
#print axioms TensorTDA.R2.FieldGap.countable_separation
#print axioms TensorTDA.R2.FieldGap.primitive_separation
#print axioms TensorTDA.R2.FieldGap.Separation.distances
#print axioms TensorTDA.R2.FieldGap.cross_distance
#print axioms TensorTDA.R2.FieldGap.calibrated_equivalence
#print axioms TensorTDA.R2.FieldGap.equilateral
#print axioms TensorTDA.R2.FieldGap.seven_triangle
#print axioms TensorTDA.R2.FieldGap.common_base_dim
#print axioms TensorTDA.R2.FieldGap.binary_profile_gap
#print axioms TensorTDA.R2.FieldGap.universal_profile_gap
#print axioms TensorTDA.R2.FieldGap.radius_stability
#print axioms TensorTDA.R2.FieldGap.radius_iso
#print axioms TensorTDA.R2.FieldGap.Separation.sharp
#print axioms TensorTDA.R2.FieldGap.Separation.robust
#print axioms TensorTDA.R2.FieldGap.Separation.profile_error
#print axioms TensorTDA.R2.FieldGap.Separation.error_attained
