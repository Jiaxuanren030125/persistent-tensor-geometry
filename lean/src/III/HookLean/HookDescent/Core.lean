import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ENNReal.Real

/-!
# Indicator sums on real product orders

A slot is the subspace of the field which is the whole field when its
predicate holds and zero otherwise. Fibers are algebraic direct sums of
slots. Transition maps copy each surviving coordinate. All families may
have repeated labels and need not be finite.
-/

noncomputable section
open scoped DirectSum
namespace HookDescent

universe u
variable {D X Y Z : Type}

abbrev Grade (D : Type) := D → ℝ

/-- Only order convexity of an indicator is needed for its transition laws. -/
structure Support (D : Type) where
  live : Grade D → Prop
  between : ∀ {p q r}, p ≤ q → q ≤ r → live p → live r → live q

/-- A finite diagonal with strictly positive side lengths in every coordinate. -/
structure Bar (D : Type) where
  birth : Grade D
  death : Grade D
  strict : ∀ k, birth k < death k

namespace Bar

def hook (b : Bar D) : Support D where
  live p := b.birth ≤ p ∧ ¬ b.death ≤ p
  between h l hp hr := ⟨hp.1.trans h, fun e => hr.2 (e.trans l)⟩

def rect (b : Bar D) : Support D where
  live p := b.birth ≤ p ∧ ∀ k, p k < b.death k
  between h l hp hr := ⟨hp.1.trans h, fun k => (l k).trans_lt (hr.2 k)⟩

theorem birth_le_death (b : Bar D) : b.birth ≤ b.death :=
  fun k => (b.strict k).le

theorem rect_birth (b : Bar D) : b.rect.live b.birth := ⟨le_rfl, b.strict⟩

theorem hook_death (b : Bar D) : ¬ b.hook.live b.death := fun h => h.2 le_rfl

theorem rect_hook [Nonempty D] {b : Bar D} {p : Grade D} (h : b.rect.live p) :
    b.hook.live p := by
  obtain ⟨k⟩ := ‹Nonempty D›
  exact ⟨h.1, fun e => (h.2 k).not_ge (e k)⟩

theorem hook_birth [Nonempty D] (b : Bar D) : b.hook.live b.birth :=
  rect_hook b.rect_birth

theorem mixed {b : Bar D} {p q : Grade D} (h : p ≤ q)
    (hp : b.hook.live p) (hq : b.rect.live q) : b.rect.live p :=
  ⟨hp.1, fun k => (h k).trans_lt (hq.2 k)⟩

end Bar

def hooks (A : X → Bar D) (i : X) := (A i).hook
def rects (A : X → Bar D) (i : X) := (A i).rect

section Slots

variable (K : Type u) [Field K]

def Slot (P : Prop) : Submodule K K where
  carrier := {x | ¬P → x = 0}
  zero_mem' _ := rfl
  add_mem' := fun {x y} hx hy h => by rw [hx h, hy h, add_zero]
  smul_mem' := fun a x hx h => by rw [hx h, smul_zero]

open Classical in
/-- Copy the scalar exactly when the destination slot is live. -/
def keep (P Q : Prop) : Slot K P →ₗ[K] Slot K Q where
  toFun x := ⟨if Q then x.val else 0, fun h => if_neg h⟩
  map_add' x y := by
    apply Subtype.ext
    change (if Q then x.val + y.val else 0) =
      (if Q then x.val else 0) + (if Q then y.val else 0)
    split <;> simp
  map_smul' a x := by
    apply Subtype.ext
    change (if Q then a • x.val else 0) = a • (if Q then x.val else 0)
    split <;> simp

variable {K} {P Q R : Prop}

theorem slot_dead (h : ¬P) (x : Slot K P) : x = 0 :=
  Subtype.ext (x.property h)

theorem slot_live {x : Slot K P} (hx : x ≠ 0) : P :=
  by_contra fun h => hx (slot_dead h x)

def slotEquiv (h : P) : Slot K P ≃ₗ[K] K where
  toFun x := x.val
  invFun a := ⟨a, fun hp => (hp h).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem keep_live (h : Q) (x : Slot K P) : (keep K P Q x).val = x.val :=
  if_pos h

theorem keep_nonzero (h : Q) {x : Slot K P} (hx : x ≠ 0) : keep K P Q x ≠ 0 := by
  intro e
  apply hx
  apply Subtype.ext
  exact (keep_live h x).symm.trans (congrArg Subtype.val e)

theorem keep_id (x : Slot K P) : keep K P P x = x := by
  by_cases h : P
  · exact Subtype.ext (keep_live h x)
  · exact (slot_dead h _).trans (slot_dead h x).symm

theorem keep_comp (h : P → R → Q) (x : Slot K P) :
    keep K Q R (keep K P Q x) = keep K P R x := by
  by_cases hr : R
  · by_cases hp : P
    · apply Subtype.ext
      rw [keep_live hr, keep_live (h hp hr), keep_live hr]
    · rw [slot_dead hp x, map_zero, map_zero, map_zero]
  · exact (slot_dead hr _).trans (slot_dead hr _).symm

end Slots

section Fibers

variable (K : Type u) [Field K] (U : X → Support D)

/-- Algebraic direct sum of the individual indicator spaces at a grade. -/
abbrev Fiber (p : Grade D) := ⨁ i, ↥(Slot K ((U i).live p))

theorem fiber_finite [Finite X] (p : Grade D) : FiniteDimensional K (Fiber K U p) := by
  classical
  letI := Fintype.ofFinite X
  exact Module.Finite.equiv (DirectSum.linearEquivFunOnFintype K X
    (fun i => ↥(Slot K ((U i).live p)))).symm

/-- Coordinatewise projection between two support families with the same labels. -/
def transfer (V : X → Support D) (p q : Grade D) : Fiber K U p →ₗ[K] Fiber K V q :=
  DirectSum.lmap fun i => keep K ((U i).live p) ((V i).live q)

variable {K U} {V W : X → Support D} {p q r : Grade D}

theorem transfer_apply (x : Fiber K U p) (i : X) :
    transfer K U V p q x i = keep K ((U i).live p) ((V i).live q) (x i) := rfl

theorem transfer_id (x : Fiber K U p) : transfer K U U p p x = x :=
  DFinsupp.ext fun i => keep_id (x i)

theorem transfer_comp (h : ∀ i, (U i).live p → (W i).live r → (V i).live q)
    (x : Fiber K U p) :
    transfer K V W q r (transfer K U V p q x) = transfer K U W p r x :=
  DFinsupp.ext fun i => keep_comp (h i) (x i)

variable (K U)

/-- Structure map along the product order. -/
def move (_ : p ≤ q) : Fiber K U p →ₗ[K] Fiber K U q := transfer K U U p q

theorem move_id (p : Grade D) : move K U (le_refl p) = LinearMap.id :=
  LinearMap.ext fun x => transfer_id x

theorem move_comp (h : p ≤ q) (l : q ≤ r) :
    (move K U l).comp (move K U h) = move K U (h.trans l) :=
  LinearMap.ext fun x => transfer_comp (fun i => (U i).between h l) x

variable {K U}

theorem move_apply (h : p ≤ q) (x : Fiber K U p) (i : X) :
    move K U h x i = keep K ((U i).live p) ((U i).live q) (x i) := rfl

theorem move_lof [DecidableEq X] (h : p ≤ q) (i : X) (x : Slot K ((U i).live p)) :
    move K U h (DirectSum.lof K X _ i x) =
      DirectSum.lof K X _ i (keep K ((U i).live p) ((U i).live q) x) :=
  DirectSum.lmap_lof (fun i => keep K ((U i).live p) ((U i).live q)) i x

end Fibers

end HookDescent

end

/-!
# Shifted natural maps and the canonical quotient

A shift is monotone separately in the corresponding input coordinate.
This includes every vector addition and is closed under composition.
The only splitting used below is a linear section at each grade.
-/

noncomputable section
open scoped DirectSum
namespace HookDescent

universe u
variable {D X Y Z : Type}

/-- A coordinatewise monotone reindexing. -/
structure Shift (D : Type) where
  atGrade : Grade D → Grade D
  coord : ∀ {p q : Grade D} (k : D), p k ≤ q k → atGrade p k ≤ atGrade q k

namespace Shift

instance : CoeFun (Shift D) (fun _ => Grade D → Grade D) := ⟨atGrade⟩

theorem mono (T : Shift D) {p q : Grade D} (h : p ≤ q) : T p ≤ T q :=
  fun k => T.coord k (h k)

def comp (S T : Shift D) : Shift D where
  atGrade p := S (T p)
  coord k h := S.coord k (T.coord k h)

def identity : Shift D where
  atGrade p := p
  coord _ h := h

def add (a : Grade D) : Shift D where
  atGrade p k := p k + a k
  coord k h := add_le_add_left h (a k)

def diag (D : Type) (ε : ℝ) : Shift D := add (fun _ => ε)

def Extensive (T : Shift D) : Prop := ∀ p, p ≤ T p

theorem extensive_comp {T S : Shift D} (hS : S.Extensive) (hT : T.Extensive) :
    (S.comp T).Extensive := fun p => (hT p).trans (hS (T p))

theorem extensive_add {a : Grade D} (ha : 0 ≤ a) : (add a).Extensive :=
  fun _ k => le_add_of_nonneg_right (ha k)

theorem extensive_diag (D : Type) {ε : ℝ} (hε : 0 ≤ ε) : (diag D ε).Extensive :=
  extensive_add (fun _ => hε)

end Shift

/-- A genuinely linear map at every grade, natural on every comparable pair. -/
structure Natural (K : Type u) [Field K] (U : X → Support D) (V : Y → Support D)
    (T : Shift D) where
  app : ∀ p, Fiber K U p →ₗ[K] Fiber K V (T p)
  natural : ∀ {p q : Grade D} (h : p ≤ q) (x : Fiber K U p),
    app q (move K U h x) = move K V (T.mono h) (app p x)

variable {K : Type u} [Field K]
variable {U : X → Support D} {V : Y → Support D} {W : Z → Support D}
variable {T S : Shift D}

namespace Natural

theorem ext {f g : Natural K U V T} (h : ∀ p x, f.app p x = g.app p x) : f = g := by
  have he : f.app = g.app := funext fun p => LinearMap.ext (h p)
  cases f
  cases g
  congr

/-- Composition evaluates the second map at the translated grade. -/
def comp (g : Natural K V W S) (f : Natural K U V T) :
    Natural K U W (S.comp T) where
  app p := (g.app (T p)).comp (f.app p)
  natural {p q} h x :=
    (congrArg (g.app (T q)) (f.natural h x)).trans (g.natural (T.mono h) (f.app p x))

/-- Canonical translation along an extensive shift. -/
def eta (K : Type u) [Field K] (U : X → Support D) (hT : T.Extensive) :
    Natural K U U T where
  app p := move K U (hT p)
  natural {p q} h x := by
    change ((move K U (hT q)).comp (move K U h)) x =
      ((move K U (T.mono h)).comp (move K U (hT p))) x
    rw [move_comp, move_comp]

end Natural

section Quotient

variable (K : Type u) [Field K] (A : X → Bar D)

/-- Canonical projection from the hook sum to the rectangle sum. -/
def cut (p : Grade D) : Fiber K (hooks A) p →ₗ[K] Fiber K (rects A) p :=
  transfer K (hooks A) (rects A) p p

/-- A pointwise section for a nonempty set of dimensions. -/
def sectionAt (p : Grade D) : Fiber K (rects A) p →ₗ[K] Fiber K (hooks A) p :=
  transfer K (rects A) (hooks A) p p

variable {K A} {p q : Grade D}

theorem cut_section [Nonempty D] (x : Fiber K (rects A) p) :
    cut K A p (sectionAt K A p x) = x :=
  (transfer_comp (V := hooks A) (U := rects A) (W := rects A)
    (q := p) (r := p) (fun _ hp _ => Bar.rect_hook hp) x).trans (transfer_id x)

theorem cut_surjective [Nonempty D] (K : Type u) [Field K] (A : X → Bar D) (p : Grade D) :
    Function.Surjective (cut K A p) :=
  fun x => ⟨sectionAt K A p x, cut_section x⟩

theorem cut_natural [Nonempty D] (h : p ≤ q) (x : Fiber K (hooks A) p) :
    cut K A q (move K (hooks A) h x) = move K (rects A) h (cut K A p x) := by
  exact (transfer_comp (U := hooks A) (V := hooks A) (W := rects A) (q := q) (r := q)
    (fun _ _ hq => Bar.rect_hook hq) x).trans
    (transfer_comp (U := hooks A) (V := rects A) (W := rects A) (q := p) (r := q)
      (fun _ => Bar.mixed h) x).symm

def projection [Nonempty D] (K : Type u) [Field K] (A : X → Bar D) :
    Natural K (hooks A) (rects A) Shift.identity where
  app := cut K A
  natural := cut_natural

theorem rect_finite_of_hook_finite [Nonempty D]
    (h : FiniteDimensional K (Fiber K (hooks A) p)) :
    FiniteDimensional K (Fiber K (rects A) p) :=
  Module.Finite.of_surjective (cut K A p) (cut_surjective K A p)

end Quotient

end HookDescent

end

/-!
# Every shifted hook morphism descends

The endpoint test comes directly from naturality at the generator and
relation of each source summand. The proof of descent compares linear maps
on all direct sum inclusions, so no enumeration or summability hypothesis
on the indexing sets is needed.
-/

noncomputable section
open scoped DirectSum
namespace HookDescent

universe u
variable {D X Y Z : Type}
variable {K : Type u} [Field K]
variable {A : X → Bar D} {B : Y → Bar D} {C : Z → Bar D}
variable {T S : Shift D} {p : Grade D}

section Entries

variable [Nonempty D] [DecidableEq X]

/-- Nonzero contribution at any grade forces a live target at the shifted
birth and a dead target at the shifted death. -/
theorem entry_endpoints (f : Natural K (hooks A) (hooks B) T) (i : X) (j : Y)
    (x : Slot K ((hooks A i).live p))
    (hne : (f.app p (DirectSum.lof K X _ i x)) j ≠ 0) :
    (hooks B j).live (T (A i).birth) ∧ (B j).death ≤ T (A i).death := by
  have hp : (hooks A i).live p := by
    apply slot_live (K := K) (x := x)
    intro hx
    apply hne
    rw [hx, map_zero, map_zero]
    rfl
  let y := keep K ((hooks A i).live p) ((hooks A i).live (A i).birth) x
  have hy : keep K ((hooks A i).live (A i).birth) ((hooks A i).live p) y = x :=
    (keep_comp (Q := (hooks A i).live (A i).birth) (R := (hooks A i).live p)
      (fun _ _ => (A i).hook_birth) x).trans (keep_id x)
  have hn : (f.app (A i).birth (DirectSum.lof K X _ i y)) j ≠ 0 := by
    intro z
    apply hne
    have e := f.natural hp.1 (DirectSum.lof K X _ i y)
    rw [move_lof, hy] at e
    rw [e, move_apply, z, map_zero]
  have hb := slot_live hn
  refine ⟨hb, ?_⟩
  by_contra bad
  have hd : (hooks B j).live (T (A i).death) :=
    ⟨hb.1.trans (T.mono (A i).birth_le_death), bad⟩
  have e := f.natural (A i).birth_le_death (DirectSum.lof K X _ i y)
  have hz := slot_dead (P := (hooks A i).live (A i).death) (A i).hook_death
    (keep K ((hooks A i).live (A i).birth) ((hooks A i).live (A i).death) y)
  rw [move_lof, hz, map_zero, map_zero] at e
  apply keep_nonzero hd hn
  exact congrArg (fun v : Fiber K (hooks B) (T (A i).death) => v j) e.symm

/-- A surviving target rectangle coordinate forces the source rectangle
coordinate to survive as well. The strict inequality excludes equality on
each upper face, including equality after translation. -/
theorem entry_rect (f : Natural K (hooks A) (hooks B) T) (i : X) (j : Y)
    (x : Slot K ((hooks A i).live p))
    (hne : (f.app p (DirectSum.lof K X _ i x)) j ≠ 0)
    (hj : (rects B j).live (T p)) : (rects A i).live p := by
  have hx : x ≠ 0 := by
    intro h
    apply hne
    rw [h, map_zero, map_zero]
    rfl
  have hdeath := (entry_endpoints f i j x hne).2
  refine ⟨(slot_live hx).1, fun k => ?_⟩
  exact lt_of_not_ge fun h => (hj.2 k).not_ge ((hdeath k).trans (T.coord k h))

end Entries

section Descent

/-- The linear map on the quotient at a grade, using representatives from
the pointwise section. Its independence of representatives is proved below. -/
def induceAt (f : Natural K (hooks A) (hooks B) T) (p : Grade D) :
    Fiber K (rects A) p →ₗ[K] Fiber K (rects B) (T p) :=
  (cut K B (T p)).comp ((f.app p).comp (sectionAt K A p))

private theorem cut_lof [DecidableEq X] (i : X) (x : Slot K ((hooks A i).live p)) :
    cut K A p (DirectSum.lof K X _ i x) =
      DirectSum.lof K X _ i (keep K ((hooks A i).live p) ((rects A i).live p) x) :=
  DirectSum.lmap_lof (fun i => keep K ((hooks A i).live p) ((rects A i).live p)) i x

private theorem section_lof [DecidableEq X] (i : X) (x : Slot K ((rects A i).live p)) :
    sectionAt K A p (DirectSum.lof K X _ i x) =
      DirectSum.lof K X _ i (keep K ((rects A i).live p) ((hooks A i).live p) x) :=
  DirectSum.lmap_lof (fun i => keep K ((rects A i).live p) ((hooks A i).live p)) i x

variable [Nonempty D]

private theorem induceAt_cut_lof [DecidableEq X] (f : Natural K (hooks A) (hooks B) T)
    (i : X) (x : Slot K ((hooks A i).live p)) :
    induceAt f p (cut K A p (DirectSum.lof K X _ i x)) =
      cut K B (T p) (f.app p (DirectSum.lof K X _ i x)) := by
  by_cases hp : (rects A i).live p
  · have h : sectionAt K A p (cut K A p (DirectSum.lof K X _ i x)) =
        DirectSum.lof K X _ i x := by
      rw [cut_lof, section_lof, keep_comp (fun _ _ => hp), keep_id]
    exact congrArg (fun v => cut K B (T p) (f.app p v)) h
  · have z : cut K B (T p) (f.app p (DirectSum.lof K X _ i x)) = 0 := by
      apply DFinsupp.ext
      intro j
      change keep K ((hooks B j).live (T p)) ((rects B j).live (T p))
        (f.app p (DirectSum.lof K X _ i x) j) = 0
      by_cases hj : (rects B j).live (T p)
      · have hzero : f.app p (DirectSum.lof K X _ i x) j = 0 :=
          by_contra fun hn => hp (entry_rect f i j x hn hj)
        rw [hzero, map_zero]
      · exact slot_dead hj _
    have hx := slot_dead hp (keep K ((hooks A i).live p) ((rects A i).live p) x)
    rw [z, cut_lof, hx, map_zero, map_zero]

/-- The defining square for all vectors, by the coproduct universal property. -/
theorem induceAt_cut (f : Natural K (hooks A) (hooks B) T) (x : Fiber K (hooks A) p) :
    induceAt f p (cut K A p x) = cut K B (T p) (f.app p x) := by
  classical
  have e : (induceAt f p).comp (cut K A p) = (cut K B (T p)).comp (f.app p) := by
    apply DirectSum.linearMap_ext
    intro i
    exact LinearMap.ext fun y => induceAt_cut_lof f i y
  exact LinearMap.congr_fun e x

theorem kernel_preserved (f : Natural K (hooks A) (hooks B) T)
    {x : Fiber K (hooks A) p} (hx : x ∈ LinearMap.ker (cut K A p)) :
    f.app p x ∈ LinearMap.ker (cut K B (T p)) := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← induceAt_cut, hx, map_zero]

/-- The unique natural map on the corresponding rectangle sums. -/
def descend (f : Natural K (hooks A) (hooks B) T) :
    Natural K (rects A) (rects B) T where
  app := induceAt f
  natural {p q} h x := by
    obtain ⟨y, rfl⟩ := cut_surjective K A p x
    rw [← cut_natural, induceAt_cut, f.natural, cut_natural, induceAt_cut]

theorem descend_cut (f : Natural K (hooks A) (hooks B) T) (x : Fiber K (hooks A) p) :
    (descend f).app p (cut K A p x) = cut K B (T p) (f.app p x) :=
  induceAt_cut f x

theorem descend_unique (f : Natural K (hooks A) (hooks B) T)
    (g : Natural K (rects A) (rects B) T)
    (h : ∀ p x, g.app p (cut K A p x) = cut K B (T p) (f.app p x)) :
    g = descend f := by
  apply Natural.ext
  intro p x
  obtain ⟨y, rfl⟩ := cut_surjective K A p x
  exact (h p y).trans (descend_cut f y).symm

/-- Descent commutes with translated composition. -/
theorem descend_comp (g : Natural K (hooks B) (hooks C) S)
    (f : Natural K (hooks A) (hooks B) T) :
    descend (g.comp f) = (descend g).comp (descend f) := by
  symm
  apply descend_unique
  intro p x
  exact (congrArg ((descend g).app (T p)) (descend_cut f x)).trans
    (descend_cut g (f.app p x))

/-- The canonical translation maps descend to canonical translation maps. -/
theorem descend_eta (K : Type u) [Field K] (A : X → Bar D) (hT : T.Extensive) :
    descend (Natural.eta K (hooks A) hT) = Natural.eta K (rects A) hT := by
  symm
  apply descend_unique
  intro p x
  exact (cut_natural (hT p) x).symm

end Descent

end HookDescent

end

/-!
# Interleavings descend at the very same shifts

The two reindexings may be different. In the ordinary specialization
both are diagonal translations by the same nonnegative real number.
-/

noncomputable section
open scoped ENNReal
namespace HookDescent

universe u
variable {D X Y : Type} {K : Type u} [Field K]
variable {U : X → Support D} {V : Y → Support D}
variable {A : X → Bar D} {B : Y → Bar D}
variable {T S : Shift D}

/-- The two return laws use the actual structure maps at the twice
reindexed grades. -/
structure Interleaving (K : Type u) [Field K] (U : X → Support D) (V : Y → Support D)
    (T S : Shift D) where
  hT : T.Extensive
  hS : S.Extensive
  f : Natural K U V T
  g : Natural K V U S
  left : g.comp f = Natural.eta K U (Shift.extensive_comp hS hT)
  right : f.comp g = Natural.eta K V (Shift.extensive_comp hT hS)

theorem Interleaving.return_left (h : Interleaving K U V T S)
    (p : Grade D) (x : Fiber K U p) :
    h.g.app (T p) (h.f.app p x) = move K U ((h.hT p).trans (h.hS (T p))) x :=
  congrArg (fun k : Natural K U U (S.comp T) => k.app p x) h.left

theorem Interleaving.return_right (h : Interleaving K U V T S)
    (p : Grade D) (x : Fiber K V p) :
    h.f.app (S p) (h.g.app p x) = move K V ((h.hS p).trans (h.hT (S p))) x :=
  congrArg (fun k : Natural K V V (T.comp S) => k.app p x) h.right

/-- The descended maps form an interleaving, with exactly the same shifts. -/
def Interleaving.toRectangles [Nonempty D] (h : Interleaving K (hooks A) (hooks B) T S) :
    Interleaving K (rects A) (rects B) T S where
  hT := h.hT
  hS := h.hS
  f := descend h.f
  g := descend h.g
  left := by rw [← descend_comp, h.left, descend_eta]
  right := by rw [← descend_comp, h.right, descend_eta]

/-- Ordinary interleavings on the entire real product. -/
def Interleaved (K : Type u) [Field K] (U : X → Support D) (V : Y → Support D) (ε : ℝ) :
    Prop := 0 ≤ ε ∧ Nonempty (Interleaving K U V (Shift.diag D ε) (Shift.diag D ε))

/-- Reverse question after Lemma 4.6 of Botnan, Oppermann, Oudot and Scoccola.
No condition excluding short summands is needed. -/
theorem hooks_to_rectangles [Nonempty D] {ε : ℝ}
    (h : Interleaved K (hooks A) (hooks B) ε) :
    Interleaved K (rects A) (rects B) ε := by
  obtain ⟨he, ⟨w⟩⟩ := h
  exact ⟨he, ⟨w.toRectangles⟩⟩

/-- Extended distance, with the empty infimum equal to infinity. -/
def dI (K : Type u) [Field K] (U : X → Support D) (V : Y → Support D) : ℝ≥0∞ :=
  sInf {r | ∃ ε, Interleaved K U V ε ∧ ENNReal.ofReal ε = r}

/-- The comparison does not require an interleaving at either infimum. -/
theorem distance_le [Nonempty D] (K : Type u) [Field K] (A : X → Bar D) (B : Y → Bar D) :
    dI K (rects A) (rects B) ≤ dI K (hooks A) (hooks B) := by
  apply sInf_le_sInf
  rintro r ⟨ε, h, e⟩
  exact ⟨ε, hooks_to_rectangles h, e⟩

end HookDescent

end
