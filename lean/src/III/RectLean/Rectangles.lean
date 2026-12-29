import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact matrix tests for sums of boxes

The grading poset is the entire product of copies of ℝ. Each label describes a
half-open product with a finite birth and with optional finite deaths. Labels
need not have distinct boxes, and the two label types can differ.

The families of linear maps below commute on all ordered pairs of grades.
Both returns are equations with the actual twice-shifted structure maps.
-/

noncomputable section
open scoped ENNReal DirectSum
namespace RectCI

universe u

variable {D X Y : Type}

/-- The grading poset with its pointwise order. -/
abbrev Grade (D : Type) := D → ℝ

/-- Translate every coordinate by the same real number. -/
def shift (p : Grade D) (t : ℝ) : Grade D := fun k => p k + t

theorem shift_mono {p q : Grade D} (h : p ≤ q) (t : ℝ) : shift p t ≤ shift q t :=
  fun k => add_le_add_left (h k) t

theorem le_shift (p : Grade D) {t : ℝ} (ht : 0 ≤ t) : p ≤ shift p t :=
  fun _ => le_add_of_nonneg_right ht

theorem shift_le {s t : ℝ} (h : s ≤ t) (p : Grade D) : shift p s ≤ shift p t :=
  fun _ => add_le_add_right h _

theorem le_double (p : Grade D) {t : ℝ} (ht : 0 ≤ t) : p ≤ shift (shift p t) t :=
  (le_shift p ht).trans (le_shift _ ht)

/-- A missing upper face means no upper bound in that coordinate. -/
structure Box (D : Type) where
  lo : Grade D
  hi : Grade D
  bounded : D → Prop

namespace Box

/-- Closed lower and open upper boundaries, with the strict comparison on each bounded axis. -/
def Alive (b : Box D) (p : Grade D) : Prop :=
  b.lo ≤ p ∧ ∀ k, b.bounded k → p k < b.hi k

/-- Principal upper orthant, the support of a free generator. -/
def free (a : Grade D) : Box D := ⟨a, 0, fun _ => False⟩

/-- A bounded box, allowed to be empty. -/
def rect (a b : Grade D) : Box D := ⟨a, b, fun _ => True⟩

theorem free_alive (a p : Grade D) : (free a).Alive p ↔ a ≤ p :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ h' => h'.elim⟩⟩

theorem rect_alive (a b p : Grade D) :
    (rect a b).Alive p ↔ a ≤ p ∧ ∀ k, p k < b k :=
  ⟨fun h => ⟨h.1, fun k => h.2 k trivial⟩, fun h => ⟨h.1, fun k _ => h.2 k⟩⟩

variable {b c : Box D} {p q r : Grade D} {t : ℝ}

theorem Alive.between (hr : b.Alive r) (hp : b.lo ≤ p) (hpr : p ≤ r) : b.Alive p :=
  ⟨hp, fun k hk => (hpr k).trans_lt (hr.2 k hk)⟩

theorem Alive.birth (hp : b.Alive p) : b.Alive b.lo := hp.between le_rfl hp.1

/-- Constraints on the upper faces, with no overlap assumed. -/
def Upper (b c : Box D) (t : ℝ) : Prop :=
  ∀ k, b.bounded k → c.bounded k ∧ c.hi k ≤ b.hi k + t

/-- Lower and upper inequalities only. -/
def Arrow (b c : Box D) (t : ℝ) : Prop :=
  c.lo ≤ shift b.lo t ∧ b.Upper c t

/-- The exact single-entry gate for arbitrary boxes, including empty summands. -/
def Permitted (b c : Box D) (t : ℝ) : Prop :=
  b.Alive b.lo ∧ c.Alive (shift b.lo t) ∧ b.Upper c t

theorem Permitted.arrow (h : b.Permitted c t) : b.Arrow c t := ⟨h.2.1.1, h.2.2⟩

theorem Upper.retreat (h : b.Upper c t) (hlo : b.lo ≤ p) (hc : c.Alive (shift p t)) :
    b.Alive p := by
  refine ⟨hlo, fun k hk => ?_⟩
  have hh := (hc.2 k (h k hk).1).trans_le (h k hk).2
  exact lt_of_add_lt_add_right hh

theorem Arrow.past (h : b.Arrow c t) (hp : b.Alive p) (hpq : p ≤ q)
    (hc : c.Alive (shift q t)) : c.Alive (shift p t) :=
  hc.between (h.1.trans (shift_mono hp.1 t)) (shift_mono hpq t)

/-- If the target is alive at birth, test upper faces by moving to the first
excluded grade of the source on each bounded axis. -/
theorem upper_of_retreat (hc : c.Alive (shift b.lo t)) (hb : b.Alive b.lo)
    (h : ∀ p, b.lo ≤ p → c.Alive (shift p t) → b.Alive p) : b.Upper c t := by
  classical
  intro k hk
  by_contra bad
  let r := Function.update b.lo k (b.hi k)
  have hrr : r k = b.hi k := Function.update_self _ _ _
  have hr : b.lo ≤ r := by
    intro a
    by_cases ha : a = k
    · subst a
      rw [hrr]
      exact (hb.2 k hk).le
    · exact (Function.update_of_ne ha _ _).symm.le
  have hc' : c.Alive (shift r t) := by
    refine ⟨hc.1.trans (shift_mono hr t), fun a ha => ?_⟩
    by_cases hak : a = k
    · subst a
      change r k + t < c.hi k
      rw [hrr]
      exact lt_of_not_ge fun hle => bad ⟨ha, hle⟩
    · change r a + t < c.hi a
      rw [show r a = b.lo a from Function.update_of_ne hak _ _]
      exact hc.2 a ha
  exact (hrr.not_lt ((h r hr hc').2 k hk))

theorem free_arrow (a a' : Grade D) (s : ℝ) :
    (free a).Arrow (free a') s ↔ ∀ k, a' k ≤ a k + s :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hk => hk.elim⟩⟩

theorem rect_arrow (a d a' d' : Grade D) (s : ℝ) :
    (rect a d).Arrow (rect a' d') s ↔
      (∀ k, a' k ≤ a k + s) ∧ (∀ k, d' k ≤ d k + s) :=
  ⟨fun h => ⟨h.1, fun k => (h.2 k trivial).2⟩,
    fun h => ⟨h.1, fun k _ => ⟨trivial, h.2 k⟩⟩⟩

end Box

section Fibers

variable (K : Type u) [Field K] (U : X → Box D)

/-- The coordinate subspace supported on the active labels. -/
def Fiber (p : Grade D) : Submodule K (X → K) where
  carrier := {v | ∀ i, ¬ (U i).Alive p → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro v w hv hw i hi
    exact (Pi.add_apply v w i).trans (by rw [hv i hi, hw i hi, add_zero])
  smul_mem' := by
    intro a v hv i hi
    exact (Pi.smul_apply a v i).trans (by rw [hv i hi, smul_zero])

theorem fiber_finite [Finite X] (p : Grade D) : FiniteDimensional K (Fiber K U p) := by
  infer_instance

open Classical in
/-- Projection of the ambient coordinates onto a fiber. -/
def project (p : Grade D) : (X → K) →ₗ[K] Fiber K U p where
  toFun v := ⟨fun i => if (U i).Alive p then v i else 0,
    fun i hi => if_neg hi⟩
  map_add' v w := by
    apply Subtype.ext
    funext i
    change (if (U i).Alive p then v i + w i else 0) =
      (if (U i).Alive p then v i else 0) + (if (U i).Alive p then w i else 0)
    split <;> simp
  map_smul' a v := by
    apply Subtype.ext
    funext i
    change (if (U i).Alive p then a • v i else 0) =
      a • (if (U i).Alive p then v i else 0)
    split <;> simp

variable {K U} {p q r : Grade D}

theorem project_live (v : X → K) {i : X} (hi : (U i).Alive p) :
    (project K U p v).val i = v i := if_pos hi

theorem project_dead (v : X → K) {i : X} (hi : ¬ (U i).Alive p) :
    (project K U p v).val i = 0 := if_neg hi

theorem project_same (v : Fiber K U p) : project K U p v.val = v := by
  apply Subtype.ext
  funext i
  by_cases hi : (U i).Alive p
  · exact project_live _ hi
  · exact (project_dead _ hi).trans (v.property i hi).symm

theorem project_full (h : ∀ i, (U i).Alive p) (v : X → K) :
    (project K U p v).val = v := funext fun i => project_live _ (h i)

/-- The structure map retains exactly the coordinates still alive at the upper grade. -/
def move (K : Type u) [Field K] (U : X → Box D) (_ : p ≤ q) :
    Fiber K U p →ₗ[K] Fiber K U q :=
  (project K U q).comp (Fiber K U p).subtype

theorem move_live (h : p ≤ q) (v : Fiber K U p) {i : X} (hi : (U i).Alive q) :
    (move K U h v).val i = v.val i := project_live _ hi

theorem move_id (K : Type u) [Field K] (U : X → Box D) (p : Grade D) :
    move K U (le_refl p) = LinearMap.id :=
  LinearMap.ext fun v => project_same v

theorem move_comp (K : Type u) [Field K] (U : X → Box D) (h : p ≤ q) (l : q ≤ r) :
    (move K U l).comp (move K U h) = move K U (h.trans l) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext i
  rw [LinearMap.comp_apply]
  by_cases hi : (U i).Alive r
  · rw [move_live l _ hi, move_live (h.trans l) _ hi]
    by_cases hq : (U i).Alive q
    · exact move_live h _ hq
    · exact ((move K U h v).property i hq).trans (v.property i
        (fun hp => hq (hi.between (hp.1.trans h) l))).symm
  · exact ((move K U l (move K U h v)).property i hi).trans
      ((move K U (h.trans l) v).property i hi).symm

variable (K U)

/-- Finite products of the singleton indicators give the displayed coordinates. -/
def coordEquiv (p : Grade D) :
    (∀ i, ↥(Fiber K (fun _ : Unit => U i) p)) ≃ₗ[K] Fiber K U p where
  toFun v := ⟨fun i => (v i).val (), fun i hi => (v i).property () hi⟩
  invFun v i := ⟨fun _ => v.val i, fun _ hi => v.property i hi⟩
  left_inv _ := funext fun _ => Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The direct sum uses one copy per label, preserving repetitions. -/
def sumEquiv [Fintype X] (p : Grade D) :
    (⨁ i, ↥(Fiber K (fun _ : Unit => U i) p)) ≃ₗ[K] Fiber K U p :=
  (DirectSum.linearEquivFunOnFintype K X
    (fun i => ↥(Fiber K (fun _ : Unit => U i) p))).trans (coordEquiv K U p)

theorem sumEquiv_natural [Fintype X] (h : p ≤ q) :
    (sumEquiv K U q).toLinearMap.comp
      (DirectSum.lmap (fun i => move K (fun _ : Unit => U i) h)) =
    (move K U h).comp (sumEquiv K U p).toLinearMap :=
  LinearMap.ext fun _ => Subtype.ext rfl

end Fibers

/-- A shifted natural transformation on the entire real grading. -/
structure Natural (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D) (t : ℝ) where
  app : ∀ p : Grade D, Fiber K U p →ₗ[K] Fiber K V (shift p t)
  comm : ∀ {p q} (h : p ≤ q) (v : Fiber K U p),
    app q (move K U h v) = move K V (shift_mono h t) (app p v)

/-- Exact return to the twice-translated grade. -/
def Returns {K : Type u} [Field K] {U : X → Box D} {V : Y → Box D} {t : ℝ}
    (ht : 0 ≤ t) (f : Natural K U V t) (g : Natural K V U t) : Prop :=
  ∀ p v, g.app (shift p t) (f.app p v) = move K U (le_double p ht) v

/-- Ordinary interleavings, without a choice of matching. -/
def Interleaved (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D) (t : ℝ) : Prop :=
  ∃ (ht : 0 ≤ t) (f : Natural K U V t) (g : Natural K V U t),
    Returns ht f g ∧ Returns ht g f

/-- The extended infimum, including infinite distance for an empty feasible set. -/
def dI (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D) : ℝ≥0∞ :=
  ⨅ t : ℝ, ⨅ _ : Interleaved K U V t, ENNReal.ofReal t

/-- The two row-by-column support predicates are both indexed by outer and inner label. -/
def InversePair (K : Type u) [Field K] {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (L H : Y → X → Prop) : Prop :=
  ∃ A : Matrix Y X K, ∃ B : Matrix X Y K, A * B = 1 ∧ B * A = 1 ∧
    (∀ y x, A y x ≠ 0 → L y x) ∧ (∀ y x, B x y ≠ 0 → H y x)


section Representation

variable {K : Type u} [Field K] {U : X → Box D} {V : Y → Box D} {t : ℝ}

/-- The projected standard basis vector. It is zero outside its own box. -/
def gen (K : Type u) [Field K] [DecidableEq X] (U : X → Box D)
    (p : Grade D) (i : X) : Fiber K U p :=
  project K U p (Pi.single i 1)

theorem gen_live [DecidableEq X] {p : Grade D} {i : X} (hi : (U i).Alive p) :
    (gen K U p i).val = Pi.single i 1 := by
  funext a
  by_cases ha : (U a).Alive p
  · exact project_live _ ha
  · have hai : a ≠ i := by
      rintro rfl
      exact ha hi
    exact ((gen K U p i).property a ha).trans (Pi.single_eq_of_ne (M := fun _ => K) hai 1).symm

theorem gen_dead [DecidableEq X] {p : Grade D} {i : X} (hi : ¬ (U i).Alive p) :
    gen K U p i = 0 := by
  apply Subtype.ext
  funext a
  by_cases ha : (U a).Alive p
  · have hai : a ≠ i := by
      rintro rfl
      exact hi ha
    exact (project_live _ ha).trans (Pi.single_eq_of_ne hai _)
  · exact (gen K U p i).property a ha

theorem move_gen [DecidableEq X] {p q : Grade D} {i : X} (hi : (U i).Alive p)
    (h : p ≤ q) : move K U h (gen K U p i) = gen K U q i := by
  change project K U q (gen K U p i).val = _
  rw [gen_live hi]
  rfl

/-- A nonzero coefficient must occupy a position allowed by both sets of endpoint tests. -/
def Supported (U : X → Box D) (V : Y → Box D) (t : ℝ) (A : Matrix Y X K) : Prop :=
  ∀ j i, A j i ≠ 0 → (U i).Arrow (V j) t

/-- The exact mask additionally requires overlap and excludes empty source boxes. -/
def Allowed (U : X → Box D) (V : Y → Box D) (t : ℝ) (A : Matrix Y X K) : Prop :=
  ∀ j i, A j i ≠ 0 → (U i).Permitted (V j) t

theorem Allowed.supported {A : Matrix Y X K} (h : Allowed U V t A) : Supported U V t A :=
  fun j i hji => (h j i hji).arrow

namespace Natural

theorem ext {f g : Natural K U V t} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  congr

variable [DecidableEq X] (f : Natural K U V t)

/-- Each column is read at the source birth. This construction needs no common grade. -/
def coefficients : Matrix Y X K :=
  Matrix.of fun j i => (f.app (U i).lo (gen K U (U i).lo i)).val j

theorem coefficients_allowed : Allowed U V t f.coefficients := by
  intro j i hji
  change (f.app (U i).lo (gen K U (U i).lo i)).val j ≠ 0 at hji
  have hi : (U i).Alive (U i).lo := by
    by_contra hn
    rw [gen_dead hn, map_zero] at hji
    exact hji rfl
  have hj : (V j).Alive (shift (U i).lo t) := by
    by_contra hn
    exact hji ((f.app _ _).property j hn)
  refine ⟨hi, hj, Box.upper_of_retreat hj hi ?_⟩
  intro p hp hpj
  by_contra hn
  have e := f.comm hp (gen K U (U i).lo i)
  rw [move_gen hi hp, gen_dead hn, map_zero] at e
  exact hji ((move_live (shift_mono hp t) _ hpj).symm.trans
    (congrArg (fun z : Fiber K V (shift p t) => z.val j) e.symm))

theorem column_at {p : Grade D} {i : X} {j : Y} (hi : (U i).Alive p)
    (hj : (V j).Alive (shift p t)) :
    (f.app p (gen K U p i)).val j = f.coefficients j i := by
  rw [← move_gen hi.birth hi.1, f.comm, move_live _ _ hj]
  rfl

/-- The ambient extension of the map at one grade, with projection on input. -/
def ambient (p : Grade D) : (X → K) →ₗ[K] (Y → K) :=
  (Fiber K V (shift p t)).subtype.comp ((f.app p).comp (project K U p))

omit [DecidableEq X] in
theorem ambient_fiber (p : Grade D) (v : Fiber K U p) :
    f.ambient p v.val = (f.app p v).val := by
  change (f.app p (project K U p v.val)).val = _
  rw [project_same]

variable [Fintype X]

/-- Every natural map is obtained by multiplying by the birth matrix and
projecting to the translated target. -/
theorem matrix_action (p : Grade D) (v : Fiber K U p) :
    f.app p v = project K V (shift p t) (f.coefficients.mulVec v.val) := by
  apply Subtype.ext
  funext j
  by_cases hj : (V j).Alive (shift p t)
  · rw [project_live _ hj, ← f.ambient_fiber p v,
      ← LinearMap.toMatrix'_mulVec (f.ambient p) v.val]
    change ∑ i, LinearMap.toMatrix' (f.ambient p) j i * v.val i =
      ∑ i, f.coefficients j i * v.val i
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (U i).Alive p
    · rw [LinearMap.toMatrix'_apply]
      exact congrArg (· * v.val i) (f.column_at hi hj)
    · rw [v.property i hi, mul_zero, mul_zero]
  · exact ((f.app p v).property j hj).trans (project_dead _ hj).symm

theorem action_live (p : Grade D) (v : Fiber K U p) {j : Y}
    (hj : (V j).Alive (shift p t)) :
    (f.app p v).val j = f.coefficients.mulVec v.val j := by
  rw [f.matrix_action p v, project_live _ hj]

end Natural

variable [Fintype X] {A : Matrix Y X K}

/-- A matrix with endpoint-compatible entries defines a natural transformation.
The proof checks all ordered pairs, including those crossing deaths. -/
def Supported.induce (hA : Supported U V t A) : Natural K U V t where
  app p := (project K V (shift p t)).comp
    (A.mulVecLin.comp (Fiber K U p).subtype)
  comm := by
    intro p q h v
    apply Subtype.ext
    funext j
    change (project K V (shift q t) (A.mulVec (move K U h v).val)).val j =
      (project K V (shift q t) (project K V (shift p t) (A.mulVec v.val)).val).val j
    by_cases hj : (V j).Alive (shift q t)
    · rw [project_live _ hj, project_live _ hj]
      by_cases hpj : (V j).Alive (shift p t)
      · rw [project_live _ hpj]
        change ∑ i, A j i * (move K U h v).val i = ∑ i, A j i * v.val i
        apply Finset.sum_congr rfl
        intro i _
        by_cases hz : A j i = 0
        · rw [hz, zero_mul, zero_mul]
        by_cases hi : (U i).Alive q
        · rw [move_live _ _ hi]
        · have hpi : ¬ (U i).Alive p := fun hp =>
            hi ((hA j i hz).2.retreat (hp.1.trans h) hj)
          rw [(move K U h v).property i hi, v.property i hpi]
      · rw [project_dead _ hpj]
        change ∑ i, A j i * (move K U h v).val i = 0
        apply Finset.sum_eq_zero
        intro i _
        by_cases hz : A j i = 0
        · exact mul_eq_zero_of_left hz _
        have hpi : ¬ (U i).Alive p := fun hp => hpj ((hA j i hz).past hp h hj)
        by_cases hi : (U i).Alive q
        · rw [move_live _ _ hi, v.property i hpi, mul_zero]
        · exact mul_eq_zero_of_right _ ((move K U h v).property i hi)
    · rw [project_dead _ hj, project_dead _ hj]

theorem Supported.induce_apply (hA : Supported U V t A) (p : Grade D) (v : Fiber K U p) :
    hA.induce.app p v = project K V (shift p t) (A.mulVec v.val) := rfl

theorem Allowed.coefficients [DecidableEq X] (hA : Allowed U V t A) :
    hA.supported.induce.coefficients = A := by
  ext j i
  change (project K V (shift (U i).lo t)
    (A.mulVec (gen K U (U i).lo i).val)).val j = A j i
  by_cases hi : (U i).Alive (U i).lo
  · rw [gen_live hi, Matrix.mulVec_single_one]
    by_cases hj : (V j).Alive (shift (U i).lo t)
    · exact project_live _ hj
    · have hz : A j i = 0 := by
        by_contra h
        exact hj (hA j i h).2.1
      rw [project_dead _ hj, hz]
  · have hz : A j i = 0 := by
      by_contra h
      exact hi (hA j i h).1
    rw [gen_dead hi]
    change (hA.supported.induce.app (U i).lo 0).val j = A j i
    rw [map_zero, hz]
    rfl

/-- Natural maps correspond bijectively to the matrices satisfying the full mask. -/
def naturalEquiv [DecidableEq X] (K : Type u) [Field K]
    (U : X → Box D) (V : Y → Box D) (t : ℝ) :
    Natural K U V t ≃ {A : Matrix Y X K // Allowed U V t A} where
  toFun f := ⟨f.coefficients, f.coefficients_allowed⟩
  invFun A := A.property.supported.induce
  left_inv f := by
    have h : f.coefficients_allowed.supported.induce.app = f.app := by
      funext p
      exact LinearMap.ext fun v => (f.matrix_action p v).symm
    exact Natural.ext h
  right_inv A := Subtype.ext A.property.coefficients

end Representation


section Composites

variable {K : Type u} [Field K] {U : X → Box D} {V : Y → Box D} {t : ℝ}
  [Fintype X] [Fintype Y] {A : Matrix Y X K} {B : Matrix X Y K}

/-- At an active final coordinate, every nonzero two-step term already
passes through an active intermediate coordinate. The intermediate lower
bound follows from the first arrow, its upper bound from the second. -/
theorem composite_live (hA : Supported U V t A) (hB : Supported V U t B)
    (p : Grade D) (v : Fiber K U p) {i : X} (hi : (U i).Alive (shift (shift p t) t)) :
    (hB.induce.app (shift p t) (hA.induce.app p v)).val i = (B * A).mulVec v.val i := by
  rw [hB.induce_apply, hA.induce_apply, project_live _ hi, ← Matrix.mulVec_mulVec]
  change ∑ j, B i j * (project K V (shift p t) (A.mulVec v.val)).val j =
    ∑ j, B i j * A.mulVec v.val j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (V j).Alive (shift p t)
  · rw [project_live _ hj]
  by_cases hz : B i j = 0
  · rw [hz, zero_mul, zero_mul]
  have hzero : A.mulVec v.val j = 0 := by
    change ∑ k, A j k * v.val k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : A j k = 0
    · exact mul_eq_zero_of_left hk _
    have hd : ¬ (U k).Alive p := fun h =>
      hj ((hB i j hz).2.retreat ((hA j k hk).1.trans (shift_mono h.1 t)) hi)
    exact mul_eq_zero_of_right _ (v.property k hd)
  rw [project_dead _ hj, hzero]

variable [DecidableEq X]

/-- Entries whose output box is already past an upper face at the shifted
input birth are exempt. The missing lower and source tests are automatic
for a two-step product of supported matrices. -/
def ReturnTest (U : X → Box D) (t : ℝ) (M : Matrix X X K) : Prop :=
  ∀ i k, (∀ d, (U i).bounded d → (U k).lo d + t + t < (U i).hi d) →
    M i k = (1 : Matrix X X K) i k

theorem returns_iff_test (ht : 0 ≤ t) (hA : Supported U V t A) (hB : Supported V U t B) :
    Returns ht hA.induce hB.induce ↔ ReturnTest U t (B * A) := by
  constructor
  · intro h i k hh
    by_cases active : (U k).Alive (U k).lo ∧ (U i).Alive (shift (shift (U k).lo t) t)
    · have e := composite_live hA hB (U k).lo (gen K U (U k).lo k) active.2
      rw [h, move_live _ _ active.2, gen_live active.1, Matrix.mulVec_single_one] at e
      exact e.symm.trans (by simp [Pi.single_apply, Matrix.one_apply])
    · have hne : i ≠ k := by
        rintro rfl
        have hi : (U i).Alive (shift (shift (U i).lo t) t) := ⟨le_double _ ht, hh⟩
        exact active ⟨hi.birth, hi⟩
      rw [Matrix.one_apply_ne hne, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hb : B i j = 0
      · exact mul_eq_zero_of_left hb _
      by_cases ha : A j k = 0
      · exact mul_eq_zero_of_right _ ha
      have a := hA j k ha
      have b := hB i j hb
      have hi : (U i).Alive (shift (shift (U k).lo t) t) :=
        ⟨b.1.trans (shift_mono a.1 t), hh⟩
      exact (active ⟨a.2.retreat le_rfl (b.2.retreat a.1 hi), hi⟩).elim
  · intro h p v
    apply Subtype.ext
    funext i
    by_cases hi : (U i).Alive (shift (shift p t) t)
    · rw [composite_live hA hB p v hi, move_live _ _ hi]
      have hvec : (B * A).mulVec v.val i = (1 : Matrix X X K).mulVec v.val i := by
        change ∑ k, (B * A) i k * v.val k = ∑ k, (1 : Matrix X X K) i k * v.val k
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : (U k).Alive p
        · have hle := shift_mono (shift_mono hk.1 t) t
          rw [h i k (fun d hd => (hle d).trans_lt (hi.2 d hd))]
        · rw [v.property k hk, mul_zero, mul_zero]
      rw [hvec, Matrix.one_mulVec]
    · exact ((hB.induce.app _ _).property i hi).trans
        ((move K U (le_double p ht) v).property i hi).symm

/-- The common grade can depend on the list. No common grade between the two
lists is needed. -/
def Full (U : X → Box D) (p : Grade D) (t : ℝ) : Prop :=
  ∀ i, (U i).Alive p ∧ (U i).Alive (shift (shift p t) t)

theorem returns_iff_identity (ht : 0 ≤ t) (hA : Supported U V t A) (hB : Supported V U t B)
    {p : Grade D} (hp : Full U p t) :
    Returns ht hA.induce hB.induce ↔ B * A = 1 := by
  constructor
  · intro h
    apply Matrix.mulVec_injective
    funext v i
    have e := composite_live hA hB p (project K U p v) (hp i).2
    rw [h, move_live _ _ (hp i).2, project_full (fun a => (hp a).1)] at e
    rw [Matrix.one_mulVec]
    exact e.symm
  · intro h
    apply (returns_iff_test ht hA hB).mpr
    intro i k _
    rw [h]

variable [DecidableEq Y]

/-- Matrix realizations of the two return equations, valid for arbitrary finite
families with no overlap or nonemptiness assumptions. -/
theorem interleaved_iff_test (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D)
    {t : ℝ} (ht : 0 ≤ t) :
    Interleaved K U V t ↔
    ∃ A : Matrix Y X K, ∃ B : Matrix X Y K, Supported U V t A ∧ Supported V U t B ∧
      ReturnTest V t (A * B) ∧ ReturnTest U t (B * A) := by
  constructor
  · rintro ⟨_, f, g, hfg, hgf⟩
    have hA := f.coefficients_allowed.supported
    have hB := g.coefficients_allowed.supported
    have hf : hA.induce = f := (naturalEquiv K U V t).symm_apply_apply f
    have hg : hB.induce = g := (naturalEquiv K V U t).symm_apply_apply g
    refine ⟨f.coefficients, g.coefficients, hA, hB,
      (returns_iff_test ht hB hA).mp ?_, (returns_iff_test ht hA hB).mp ?_⟩
    · rw [hg, hf]
      exact hgf
    · rw [hf, hg]
      exact hfg
  · rintro ⟨A, B, hA, hB, hAB, hBA⟩
    exact ⟨ht, hA.induce, hB.induce, (returns_iff_test ht hA hB).mpr hBA,
      (returns_iff_test ht hB hA).mpr hAB⟩

/-- Common-region realization of constrained invertibility for actual sums
of box indicators at a fixed delay. -/
theorem interleaved_iff_inverse (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D)
    {p q : Grade D} {t : ℝ} (ht : 0 ≤ t) (hp : Full U p t) (hq : Full V q t) :
    Interleaved K U V t ↔ InversePair K
      (fun y x => (U x).Arrow (V y) t) (fun y x => (V y).Arrow (U x) t) := by
  rw [interleaved_iff_test K U V ht]
  constructor
  · rintro ⟨A, B, hA, hB, hAB, hBA⟩
    exact ⟨A, B, (returns_iff_identity ht hB hA hq).mp ((returns_iff_test ht hB hA).mpr hAB),
      (returns_iff_identity ht hA hB hp).mp ((returns_iff_test ht hA hB).mpr hBA),
      hA, fun y x => hB x y⟩
  · rintro ⟨A, B, hAB, hBA, hA, hB⟩
    have ha : Supported U V t A := hA
    have hb : Supported V U t B := fun x y => hB y x
    exact ⟨A, B, ha, hb, (returns_iff_test ht hb ha).mp
      ((returns_iff_identity ht hb ha hq).mpr hAB),
      (returns_iff_test ht ha hb).mp ((returns_iff_identity ht ha hb hp).mpr hBA)⟩

/-- The free case needs no supplied region, since a finite family of births
has a coordinatewise upper bound. -/
theorem free_iff (K : Type u) [Field K] (a : X → Grade D) (b : Y → Grade D)
    {t : ℝ} (ht : 0 ≤ t) :
    Interleaved K (fun i => Box.free (a i)) (fun j => Box.free (b j)) t ↔
    InversePair K (fun j i => ∀ k, b j k ≤ a i k + t)
      (fun j i => ∀ k, a i k ≤ b j k + t) := by
  obtain ⟨p, hp⟩ := Finite.exists_le a
  obtain ⟨q, hq⟩ := Finite.exists_le b
  have hp' : Full (fun i => Box.free (a i)) p t := fun i =>
    ⟨(Box.free_alive _ _).mpr (hp i), (Box.free_alive _ _).mpr ((hp i).trans (le_double p ht))⟩
  have hq' : Full (fun j => Box.free (b j)) q t := fun j =>
    ⟨(Box.free_alive _ _).mpr (hq j), (Box.free_alive _ _).mpr ((hq j).trans (le_double q ht))⟩
  rw [interleaved_iff_inverse K _ _ ht hp' hq']
  simp only [Box.free_arrow]

end Composites


section Distance

variable {K : Type u} [Field K] {U : X → Box D} {V : Y → Box D} {r t : ℝ}

theorem Interleaved.dI_le (h : Interleaved K U V t) :
    dI K U V ≤ ENNReal.ofReal t :=
  iInf_le_of_le t (iInf_le_of_le h le_rfl)

theorem lower_dI (h : ∀ t, Interleaved K U V t → r ≤ t) :
    ENNReal.ofReal r ≤ dI K U V :=
  le_iInf fun t => le_iInf fun ht => ENNReal.ofReal_le_ofReal (h t ht)

/-- A property holding up to some strict upper bound greater than r. -/
private def Below (r : ℝ) (P : ℝ → Prop) : Prop :=
  ∃ s : ℝ, r < s ∧ ∀ t, t < s → P t

private theorem Below.both {P Q : ℝ → Prop} (h : Below r P) (k : Below r Q) :
    Below r (fun t => P t ∧ Q t) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  exact ⟨min a b, lt_min ha hb, fun t ht =>
    ⟨h t (lt_min_iff.mp ht).1, k t (lt_min_iff.mp ht).2⟩⟩

private theorem Below.all {I : Type} [Finite I] {P : I → ℝ → Prop}
    (h : ∀ i, Below r (P i)) : Below r (fun t => ∀ i, P i t) := by
  classical
  letI := Fintype.ofFinite I
  have h' (s : Finset I) : Below r (fun t => ∀ i ∈ s, P i t) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨r + 1, by linarith, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨b, hb, hbs⟩ := (h a).both ih
      refine ⟨b, hb, fun t ht i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hai | his
      · subst i
        exact (hbs t ht).1
      · exact (hbs t ht).2 i his
  simpa using h' Finset.univ

private theorem right_le (a b r : ℝ) : Below r (fun t => a ≤ b + t → a ≤ b + r) := by
  by_cases h : a ≤ b + r
  · exact ⟨r + 1, by linarith, fun _ _ _ => h⟩
  · exact ⟨a - b, by linarith, fun _ _ _ => by linarith⟩

private theorem right_lt (a b r : ℝ) :
    Below r (fun t => a + r + r < b → a + t + t < b) := by
  by_cases h : a + r + r < b
  · exact ⟨(b - a) / 2, by linarith, fun _ _ _ => by linarith⟩
  · exact ⟨r + 1, by linarith, fun _ _ h' => (h h').elim⟩

variable [Finite D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
private theorem right_arrow (U : X → Box D) (V : Y → Box D) (r : ℝ) :
    Below r (fun t => ∀ i j, (U i).Arrow (V j) t → (U i).Arrow (V j) r) := by
  apply Below.all
  intro i
  apply Below.all
  intro j
  obtain ⟨s, hs, h⟩ := Below.all (fun d =>
    (right_le ((V j).lo d) ((U i).lo d) r).both (right_le ((V j).hi d) ((U i).hi d) r))
  refine ⟨s, hs, fun t ht h' => ⟨fun d => (h t ht d).1 (h'.1 d), ?_⟩⟩
  exact fun d hd => ⟨(h'.2 d hd).1, (h t ht d).2 (h'.2 d hd).2⟩

private theorem right_test (K : Type u) [Field K] (U : X → Box D) (r : ℝ) :
    Below r (fun t => ∀ M : Matrix X X K, ReturnTest U t M → ReturnTest U r M) := by
  obtain ⟨s, hs, h⟩ := Below.all (fun i => Below.all (fun k => Below.all (fun d =>
    right_lt ((U k).lo d) ((U i).hi d) r)))
  exact ⟨s, hs, fun t ht M hm i k hh => hm i k (fun d hd => h t ht i k d (hh d hd))⟩

/-- Feasibility immediately above a nonnegative real threshold transfers to
the threshold. The argument uses a finite family of inequalities independent
of matrix entries, so it also works over infinite fields. -/
theorem interleaved_right (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ s : ℝ, r < s ∧ ∀ t, t < s → Interleaved K U V t → Interleaved K U V r := by
  obtain ⟨s, hs, h⟩ := ((right_arrow U V r).both (right_arrow V U r)).both
    ((right_test K U r).both (right_test K V r))
  refine ⟨s, hs, fun t ht e => ?_⟩
  have ht' : 0 ≤ t := e.choose
  obtain ⟨A, B, hA, hB, hAB, hBA⟩ := (interleaved_iff_test K _ _ ht').mp e
  obtain ⟨⟨a, b⟩, c, d⟩ := h t ht
  exact (interleaved_iff_test K _ _ hr).mpr ⟨A, B,
    fun j i hij => a i j (hA j i hij), fun i j hji => b j i (hB i j hji),
    d _ hAB, c _ hBA⟩

/-- The ordinary extended infimum gives exactly the fixed-delay decision
for all finite sums of these boxes in any finite number of parameters. -/
theorem dI_le_iff (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D)
    {r : ℝ} (hr : 0 ≤ r) :
    dI K U V ≤ ENNReal.ofReal r ↔ Interleaved K U V r := by
  refine ⟨fun h => ?_, Interleaved.dI_le⟩
  obtain ⟨s, hs, h'⟩ := interleaved_right K U V hr
  by_contra bad
  have lb : ENNReal.ofReal s ≤ dI K U V :=
    lower_dI fun t ht => le_of_not_gt fun l => bad (h' t l ht)
  exact hs.not_ge ((ENNReal.ofReal_le_ofReal_iff hr).mp (lb.trans h))

theorem interleaved_mono (h : Interleaved K U V t) (htr : t ≤ r) :
    Interleaved K U V r :=
  (dI_le_iff K U V (h.choose.trans htr)).mp
    (h.dI_le.trans (ENNReal.ofReal_le_ofReal htr))

theorem distance_iff_inverse (K : Type u) [Field K] (U : X → Box D) (V : Y → Box D)
    {p q : Grade D} {t : ℝ} (ht : 0 ≤ t) (hp : Full U p t) (hq : Full V q t) :
    dI K U V ≤ ENNReal.ofReal t ↔ InversePair K
      (fun y x => (U x).Arrow (V y) t) (fun y x => (V y).Arrow (U x) t) :=
  (dI_le_iff K U V ht).trans (interleaved_iff_inverse K U V ht hp hq)

end Distance


section Folding

variable {n : ℕ}

/-- Fold two equal blocks of coordinates into lower and upper faces, adding
a common offset to the second block. -/
def folded (offset : ℝ) (z : Grade (Fin (n + n))) : Box (Fin n) :=
  Box.rect (fun d => z (Fin.castAdd n d)) (fun d => offset + z (Fin.natAdd n d))

theorem folded_arrow (offset : ℝ) (z w : Grade (Fin (n + n))) (t : ℝ) :
    (folded offset z).Arrow (folded offset w) t ↔ ∀ k, w k ≤ z k + t := by
  unfold folded
  rw [Box.rect_arrow]
  constructor
  · rintro ⟨h, h'⟩ k
    refine Fin.addCases (m := n) (n := n) (motive := fun k => w k ≤ z k + t) h ?_ k
    intro j
    specialize h' j
    linarith
  · intro h
    exact ⟨fun j => h _, fun j => by linarith [h (Fin.natAdd n j)]⟩

theorem Full.mono {U : X → Box D} {p : Grade D} {s t : ℝ}
    (h : Full U p s) (ht : 0 ≤ t) (hle : t ≤ s) : Full U p t := by
  intro i
  exact ⟨(h i).1, (h i).2.between ((h i).1.1.trans (le_double _ ht))
    ((shift_mono (shift_le hle p) t).trans (shift_le hle _))⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- At every tested scale with a common region, folding preserves and reflects
actual interleavings. -/
theorem folded_iff_free (K : Type u) [Field K] (a : X → Grade (Fin (n + n)))
    (b : Y → Grade (Fin (n + n))) {offset : ℝ} {p q : Grade (Fin n)} {t : ℝ}
    (ht : 0 ≤ t) (hp : Full (fun i => folded offset (a i)) p t)
    (hq : Full (fun j => folded offset (b j)) q t) :
    Interleaved K (fun i => folded offset (a i)) (fun j => folded offset (b j)) t ↔
      Interleaved K (fun i => Box.free (a i)) (fun j => Box.free (b j)) t := by
  rw [interleaved_iff_inverse K _ _ ht hp hq, free_iff K a b ht]
  simp only [folded_arrow]

theorem folded_distance_iff_free (K : Type u) [Field K] (a : X → Grade (Fin (n + n)))
    (b : Y → Grade (Fin (n + n))) {offset : ℝ} {p q : Grade (Fin n)} {t : ℝ}
    (ht : 0 ≤ t) (hp : Full (fun i => folded offset (a i)) p t)
    (hq : Full (fun j => folded offset (b j)) q t) :
    dI K (fun i => folded offset (a i)) (fun j => folded offset (b j)) ≤ ENNReal.ofReal t ↔
      dI K (fun i => Box.free (a i)) (fun j => Box.free (b j)) ≤ ENNReal.ofReal t :=
  (dI_le_iff K _ _ ht).trans ((folded_iff_free K a b ht hp hq).trans
    (dI_le_iff K _ _ ht).symm)

end Folding

section Integral

/-- Regard an integer label as a real birth grade. -/
def realGrade (z : D → ℤ) : Grade D := fun k => (z k : ℝ)

/-- Free four-parameter generator of a label. -/
def free4 (z : Fin 4 → ℤ) : Box (Fin 4) := Box.free (realGrade z)

/-- The bounded planar box used in the four-coordinate construction. -/
def plane (R : ℤ) (z : Fin 4 → ℤ) : Box (Fin 2) :=
  folded (n := 2) (8 * (R : ℝ) + 8) (realGrade z)

/-- Integer masks are constant on a half-open unit interval. -/
theorem integer_mask (a b : D → ℤ) {R : ℤ} {t : ℝ}
    (hlo : (R : ℝ) ≤ t) (hhi : t < (R : ℝ) + 1) :
    (∀ k, realGrade b k ≤ realGrade a k + t) ↔ ∀ k, b k ≤ a k + R := by
  constructor
  · intro h k
    have h' : (b k : ℝ) < ((a k + R + 1 : ℤ) : ℝ) := by
      simp only [Int.cast_add, Int.cast_one]
      have hk := h k
      unfold realGrade at hk
      linarith
    exact Int.lt_add_one_iff.mp (Int.cast_lt.mp h')
  · intro h k
    have h' : (b k : ℝ) ≤ ((a k + R : ℤ) : ℝ) := Int.cast_le.mpr (h k)
    rw [Int.cast_add] at h'
    exact h'.trans (add_le_add_right hlo _)

/-- Uniform common region including the full twice-translated endpoint R+1. -/
theorem plane_full {R : ℤ} (hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (hp : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 3 * R) :
    Full (fun i => plane R (p i)) (fun _ => 3 * (R : ℝ)) ((R : ℝ) + 1) := by
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  intro i
  have lo : (plane R (p i)).lo ≤ (fun _ => 3 * (R : ℝ)) := by
    intro k
    change (p i (Fin.castAdd 2 k) : ℝ) ≤ 3 * (R : ℝ)
    exact_mod_cast (hp i (Fin.castAdd 2 k)).2
  have hi : (plane R (p i)).Alive
      (shift (shift (fun _ => 3 * (R : ℝ)) ((R : ℝ) + 1)) ((R : ℝ) + 1)) := by
    refine ⟨lo.trans (le_double _ (by linarith)), fun k _ => ?_⟩
    change 3 * (R : ℝ) + ((R : ℝ) + 1) + ((R : ℝ) + 1) <
      8 * (R : ℝ) + 8 + (p i (Fin.natAdd 2 k) : ℝ)
    have h0 : 0 ≤ (p i (Fin.natAdd 2 k) : ℝ) :=
      by exact_mod_cast (hp i (Fin.natAdd 2 k)).1
    linarith
  exact ⟨hi.between lo (le_double _ (by linarith)), hi⟩

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Integer coordinates, arbitrary axis set. -/
theorem free_integer_iff (K : Type u) [Field K] {R : ℤ} (p : X → D → ℤ) (q : Y → D → ℤ)
    {t : ℝ} (ht : 0 ≤ t) (hlo : (R : ℝ) ≤ t) (hhi : t < (R : ℝ) + 1) :
    Interleaved K (fun x => Box.free (realGrade (p x))) (fun y => Box.free (realGrade (q y))) t ↔
      InversePair K (fun y x => ∀ k, q y k ≤ p x k + R)
        (fun y x => ∀ k, p x k ≤ q y k + R) := by
  rw [free_iff K _ _ ht]
  simp only [integer_mask _ _ hlo hhi]

/-- Exclusion of all scales below the next integer, including those below R. -/
theorem free_integer_gap (K : Type u) [Field K] {R : ℤ} (_hR : 0 ≤ R)
    (p : X → D → ℤ) (q : Y → D → ℤ)
    (bad : ¬ InversePair K (fun y x => ∀ k, q y k ≤ p x k + R)
      (fun y x => ∀ k, p x k ≤ q y k + R)) :
    ENNReal.ofReal ((R : ℝ) + 1) ≤
      dI K (fun x => Box.free (realGrade (p x))) (fun y => Box.free (realGrade (q y))) := by
  apply lower_dI
  intro t ht
  by_contra! h
  have h' : max t (R : ℝ) < (R : ℝ) + 1 := max_lt h (by linarith)
  obtain ⟨A, B, hAB, hBA, hA, hB⟩ := (free_iff K _ _ ht.choose).mp ht
  apply bad
  refine ⟨A, B, hAB, hBA, fun y x hyx => ?_, fun y x hxy => ?_⟩
  · apply (integer_mask (p x) (q y) le_sup_right h').mp
    exact fun k => (hA y x hyx k).trans (add_le_add_right (le_max_left _ _) _)
  · apply (integer_mask (q y) (p x) le_sup_right h').mp
    exact fun k => (hB y x hxy k).trans (add_le_add_right (le_max_left _ _) _)

/-- Free four-parameter threshold test, with the same bounded input interface
as the planar specialization. -/
theorem free4_iff (K : Type u) [Field K] {R : ℤ} (hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (q : Y → Fin 4 → ℤ) (_hp : ∀ x k, 0 ≤ p x k ∧ p x k ≤ 3 * R)
    (_hq : ∀ y k, 0 ≤ q y k ∧ q y k ≤ 3 * R) :
    dI K (fun x => free4 (p x)) (fun y => free4 (q y)) ≤ ENNReal.ofReal (R : ℝ) ↔
      InversePair K (fun y x => ∀ k, q y k ≤ p x k + R)
        (fun y x => ∀ k, p x k ≤ q y k + R) := by
  have ht : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  exact (dI_le_iff K _ _ ht).trans (free_integer_iff K p q ht le_rfl (by linarith))

theorem free4_gap (K : Type u) [Field K] {R : ℤ} (hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (q : Y → Fin 4 → ℤ) (_hp : ∀ x k, 0 ≤ p x k ∧ p x k ≤ 3 * R)
    (_hq : ∀ y k, 0 ≤ q y k ∧ q y k ≤ 3 * R)
    (bad : ¬ InversePair K (fun y x => ∀ k, q y k ≤ p x k + R)
      (fun y x => ∀ k, p x k ≤ q y k + R)) :
    ENNReal.ofReal ((R : ℝ) + 1) ≤ dI K (fun x => free4 (p x)) (fun y => free4 (q y)) :=
  free_integer_gap K hR p q bad

/-- Planar and four-parameter tests agree throughout the entire interval
from zero to R+1, including both endpoints. -/
theorem plane_free4 (K : Type u) [Field K] {R : ℤ} (hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (q : Y → Fin 4 → ℤ) (hp : ∀ x k, 0 ≤ p x k ∧ p x k ≤ 3 * R)
    (hq : ∀ y k, 0 ≤ q y k ∧ q y k ≤ 3 * R)
    {t : ℝ} (ht : 0 ≤ t) (hhi : t ≤ (R : ℝ) + 1) :
    Interleaved K (fun x => plane R (p x)) (fun y => plane R (q y)) t ↔
    Interleaved K (fun x => free4 (p x)) (fun y => free4 (q y)) t :=
  folded_iff_free (n := 2) K (fun x => realGrade (p x)) (fun y => realGrade (q y)) ht
    ((plane_full hR p hp).mono ht hhi) ((plane_full hR q hq).mono ht hhi)

theorem plane_iff (K : Type u) [Field K] {R : ℤ} (hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (q : Y → Fin 4 → ℤ) (hp : ∀ x k, 0 ≤ p x k ∧ p x k ≤ 3 * R)
    (hq : ∀ y k, 0 ≤ q y k ∧ q y k ≤ 3 * R) :
    dI K (fun x => plane R (p x)) (fun y => plane R (q y)) ≤ ENNReal.ofReal (R : ℝ) ↔
      InversePair K (fun y x => ∀ k, q y k ≤ p x k + R)
        (fun y x => ∀ k, p x k ≤ q y k + R) := by
  have ht : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  rw [dI_le_iff K _ _ ht, plane_free4 K hR p q hp hq ht (by linarith), ← dI_le_iff K _ _ ht]
  exact free4_iff K hR p q hp hq

theorem plane_gap (K : Type u) [Field K] {R : ℤ} (hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (q : Y → Fin 4 → ℤ) (hp : ∀ x k, 0 ≤ p x k ∧ p x k ≤ 3 * R)
    (hq : ∀ y k, 0 ≤ q y k ∧ q y k ≤ 3 * R)
    (bad : ¬ InversePair K (fun y x => ∀ k, q y k ≤ p x k + R)
      (fun y x => ∀ k, p x k ≤ q y k + R)) :
    ENNReal.ofReal ((R : ℝ) + 1) ≤ dI K (fun x => plane R (p x)) (fun y => plane R (q y)) := by
  apply lower_dI
  intro t e
  by_contra! h
  have e' := (plane_free4 K hR p q hp hq e.choose h.le).mp e
  exact h.not_ge ((ENNReal.ofReal_le_ofReal_iff e.choose).mp
    ((free4_gap K hR p q hp hq bad).trans e'.dI_le))


/-- Four real support tests below the horizon, with all integer data kept fixed. -/
theorem free4_real (K : Type u) [Field K] {R : ℤ} (_hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (q : Y → Fin 4 → ℤ) (_hp : ∀ x k, 0 ≤ p x k ∧ p x k ≤ 3 * R)
    (_hq : ∀ y k, 0 ≤ q y k ∧ q y k ≤ 3 * R)
    {t : ℝ} (ht : 0 ≤ t) (_hhi : t ≤ (R : ℝ) + 1) :
    dI K (fun x => free4 (p x)) (fun y => free4 (q y)) ≤ ENNReal.ofReal t ↔
      InversePair K (fun y x => ∀ k, (q y k : ℝ) ≤ (p x k : ℝ) + t)
        (fun y x => ∀ k, (p x k : ℝ) ≤ (q y k : ℝ) + t) :=
  (dI_le_iff K _ _ ht).trans (free_iff K (fun x => realGrade (p x))
    (fun y => realGrade (q y)) ht)

/-- Planar real support tests below the horizon, with the same fixed boxes at all t. -/
theorem plane_real (K : Type u) [Field K] {R : ℤ} (hR : 0 ≤ R) (p : X → Fin 4 → ℤ)
    (q : Y → Fin 4 → ℤ) (hp : ∀ x k, 0 ≤ p x k ∧ p x k ≤ 3 * R)
    (hq : ∀ y k, 0 ≤ q y k ∧ q y k ≤ 3 * R)
    {t : ℝ} (ht : 0 ≤ t) (hhi : t ≤ (R : ℝ) + 1) :
    dI K (fun x => plane R (p x)) (fun y => plane R (q y)) ≤ ENNReal.ofReal t ↔
      InversePair K (fun y x => ∀ k, (q y k : ℝ) ≤ (p x k : ℝ) + t)
        (fun y x => ∀ k, (p x k : ℝ) ≤ (q y k : ℝ) + t) := by
  rw [dI_le_iff K _ _ ht, plane_free4 K hR p q hp hq ht hhi, ← dI_le_iff K _ _ ht]
  exact free4_real K hR p q hp hq ht hhi

end Integral



section Indicators

variable (K : Type u) [Field K] {b : Box D} {p q : Grade D}

/-- At an active grade the singleton indicator is the ground field. -/
def scalarEquiv (hp : b.Alive p) :
    K ≃ₗ[K] Fiber K (fun _ : Unit => b) p where
  toFun a := ⟨fun _ => a, fun _ h => (h hp).elim⟩
  invFun v := v.val ()
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The singleton structure map on the support acts by the identity scalar. -/
theorem scalar_move (h : p ≤ q) (hp : b.Alive p) (hq : b.Alive q) (a : K) :
    move K (fun _ : Unit => b) h (scalarEquiv K hp a) = scalarEquiv K hq a := by
  apply Subtype.ext
  funext i
  exact move_live h (scalarEquiv K hp a) (i := i) hq

/-- Away from its support the singleton indicator has only the zero vector. -/
theorem scalar_dead (hp : ¬ b.Alive p) (v : Fiber K (fun _ : Unit => b) p) :
    v = 0 := Subtype.ext (funext fun i => v.property i hp)

end Indicators

/-- Finite certificate for the extended-infimum decision on arbitrary mixed lists. -/
theorem distance_iff_test (K : Type u) [Field K] [Finite D]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (U : X → Box D) (V : Y → Box D) {t : ℝ} (ht : 0 ≤ t) :
    dI K U V ≤ ENNReal.ofReal t ↔
    ∃ A : Matrix Y X K, ∃ B : Matrix X Y K, Supported U V t A ∧ Supported V U t B ∧
      ReturnTest V t (A * B) ∧ ReturnTest U t (B * A) :=
  (dI_le_iff K U V ht).trans (interleaved_iff_test K U V ht)

#print axioms Box.upper_of_retreat
#print axioms Box.rect_arrow
#print axioms fiber_finite
#print axioms move_id
#print axioms move_comp
#print axioms sumEquiv_natural
#print axioms scalarEquiv
#print axioms scalar_move
#print axioms scalar_dead
#print axioms Natural.coefficients_allowed
#print axioms Natural.matrix_action
#print axioms Supported.induce
#print axioms Allowed.coefficients
#print axioms naturalEquiv
#print axioms composite_live
#print axioms returns_iff_test
#print axioms returns_iff_identity
#print axioms interleaved_iff_test
#print axioms interleaved_iff_inverse
#print axioms free_iff
#print axioms interleaved_right
#print axioms dI_le_iff
#print axioms interleaved_mono
#print axioms distance_iff_test
#print axioms distance_iff_inverse
#print axioms folded_arrow
#print axioms folded_iff_free
#print axioms folded_distance_iff_free
#print axioms integer_mask
#print axioms free_integer_iff
#print axioms free_integer_gap
#print axioms plane_full
#print axioms free4_iff
#print axioms free4_gap
#print axioms plane_free4
#print axioms plane_iff
#print axioms plane_gap
#print axioms free4_real
#print axioms plane_real

end RectCI
end

