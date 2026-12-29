import HookDescent.Examples

/-!
# Sufficient matrix criterion for interleaving hook sums

Full matrix inverse equations suffice when all nonzero entries satisfy
the two directed endpoint inequalities. The criterion does not assume
support overlap or a lower bound on the side lengths.
-/

noncomputable section
namespace HookDescent.MatrixTest

universe u
variable {K : Type u} [Field K] {D X Y : Type}
variable {A : X → Bar D} {B : Y → Bar D} {T : Shift D}
variable {w : X → Y → K} {v : Y → X → K}

def Arrow (a b : Bar D) (T : Shift D) : Prop :=
  b.birth ≤ T a.birth ∧ b.death ≤ T a.death

def Allowed (A : X → Bar D) (B : Y → Bar D) (T : Shift D) (w : X → Y → K) : Prop :=
  ∀ i j, w i j ≠ 0 → Arrow (A i) (B j) T

theorem compatible (hw : Allowed A B T w) :
    Weighted.Compatible (hooks A) (hooks B) T w := by
  intro p q h i j hne hp hq
  obtain ⟨hl, hu⟩ := hw i j hne
  exact ⟨⟨hp.1.trans h, fun e => hq.2 (hu.trans (T.mono e))⟩,
    ⟨hl.trans (T.mono hp.1), fun e => hq.2 (e.trans (T.mono h))⟩⟩

theorem middle (hw : Allowed A B T w) (hv : Allowed B A T v)
    {p : Grade D} {i k : X} {j : Y} (hi : (hooks A i).live p)
    (hk : (hooks A k).live (T (T p))) (h : w i j ≠ 0) (l : v j k ≠ 0) :
    (hooks B j).live (T p) :=
  ⟨(hw i j h).1.trans (T.mono hi.1), fun e => hk.2 ((hv j k l).2.trans (T.mono e))⟩

variable [Fintype X] [Fintype Y] [DecidableEq X]

def Inverse (w : X → Y → K) (v : Y → X → K) : Prop :=
  ∀ i k, ∑ j, v j k * w i j = if i = k then 1 else 0

open Weighted

theorem full_return (hw : Allowed A B T w) (hv : Allowed B A T v)
    (hT : T.Extensive) (h : Inverse w v) :
    (induce (compatible hv)).comp (induce (compatible hw)) =
      Natural.eta K (hooks A) (Shift.extensive_comp hT hT) := by
  apply Natural.ext
  intro p x
  change applyAt (hooks B) (hooks A) T v (T p) (applyAt (hooks A) (hooks B) T w p x) =
    move K (hooks A) ((hT p).trans (hT (T p))) x
  apply DFinsupp.ext
  intro k
  by_cases hk : (hooks A k).live (T (T p))
  · apply Subtype.ext
    rw [entry v _ hk, move_apply, keep_live hk]
    calc
      _ = ∑ j, ∑ i, (v j k * w i j) * (x i).val := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : (hooks B j).live (T p)
        · rw [entry w x hj, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
        · rw [(applyAt (hooks A) (hooks B) T w p x j).property hj, mul_zero]
          symm
          apply Finset.sum_eq_zero
          intro i _
          by_cases hi : (hooks A i).live p
          · by_cases h1 : w i j = 0
            · rw [h1, mul_zero, zero_mul]
            have h2 : v j k = 0 := by_contra fun h2 => hj (middle hw hv hi hk h1 h2)
            rw [h2, zero_mul, zero_mul]
          · rw [(x i).property hi, mul_zero]
      _ = (x k).val := by
        rw [Finset.sum_comm]
        unfold Inverse at h
        simp only [← Finset.sum_mul, h]
        simp
  · exact (slot_dead hk _).trans (slot_dead hk _).symm

variable [DecidableEq Y]

def witness (hw : Allowed A B T w) (hv : Allowed B A T v)
    (hT : T.Extensive) (h : Inverse w v) (g : Inverse v w) :
    Interleaving K (hooks A) (hooks B) T T where
  hT := hT
  hS := hT
  f := induce (compatible hw)
  g := induce (compatible hv)
  left := full_return hw hv hT h
  right := full_return hv hw hT g

end HookDescent.MatrixTest

end

/-!
# Bottleneck matchings of hook barcodes

A partial matching is a relation on labels, injective in each direction,
with both sets of unmatched labels interleaved with zero at the tested
scale. This is the unsigned matching convention.
-/

noncomputable section
namespace HookDescent

universe u
variable {K : Type u} [Field K] {D X Y : Type}

def singleHook (a : Bar D) := hooks (fun _ : Unit => a)

structure Matching (K : Type u) [Field K] (A : X → Bar D) (B : Y → Bar D) (t : ℝ) where
  pair : X → Y → Prop
  uniqueRight : ∀ i j j', pair i j → pair i j' → j = j'
  uniqueLeft : ∀ i i' j, pair i j → pair i' j → i = i'
  cost : ∀ i j, pair i j → Interleaved K (singleHook (A i)) (singleHook (B j)) t
  unmatchedLeft : ∀ i, (¬ ∃ j, pair i j) → Interleaved K (singleHook (A i)) (empty D) t
  unmatchedRight : ∀ j, (¬ ∃ i, pair i j) → Interleaved K (singleHook (B j)) (empty D) t

def dB (K : Type u) [Field K] (A : X → Bar D) (B : Y → Bar D) : ENNReal :=
  sInf {r | ∃ t, 0 ≤ t ∧ Nonempty (Matching K A B t) ∧ ENNReal.ofReal t = r}

open MatrixTest
variable {a b : Bar D} {T : Shift D}

/-- A returning singleton generator forces a nonzero shifted map at birth. -/
theorem singleton_arrow [Nonempty D]
    (w : Interleaving K (singleHook a) (singleHook b) T T)
    (h : a.hook.live (T (T a.birth))) : Arrow a b T := by
  let src : Unit → Bar D := fun _ => a
  let dst : Unit → Bar D := fun _ => b
  let v : Slot K ((hooks src ()).live a.birth) := ⟨1, fun hn => (hn a.hook_birth).elim⟩
  let x : Fiber K (hooks src) a.birth := DirectSum.lof K Unit _ () v
  have hn : w.f.app a.birth x () ≠ 0 := by
    intro z
    have hx : w.f.app a.birth x = 0 := DFinsupp.ext fun t => by cases t; exact z
    have eq := w.return_left a.birth x
    rw [hx, map_zero] at eq
    have hi := gen_survives (U := hooks src) K () a.hook_birth h
      ((w.hT a.birth).trans (w.hS (T a.birth)))
    change (move K (hooks src) ((w.hT a.birth).trans (w.hS (T a.birth))) x ()).val = 1 at hi
    exact zero_ne_one ((congrArg (fun y : Fiber K (hooks src) (T (T a.birth)) =>
      (y ()).val) eq).trans hi)
  have e := entry_endpoints (A := src) (B := dst) (p := a.birth) w.f () () v hn
  exact ⟨e.1.1, e.2⟩

theorem singleton_sufficient (K : Type u) [Field K] {t : ℝ} (ht : 0 ≤ t)
    (h : Arrow a b (Shift.diag D t)) (g : Arrow b a (Shift.diag D t)) :
    Interleaved K (singleHook a) (singleHook b) t := by
  let l : Unit → Bar D := fun _ => a
  let r : Unit → Bar D := fun _ => b
  let w : Unit → Unit → K := fun _ _ => 1
  have f : Allowed l r (Shift.diag D t) w := fun _ _ _ => h
  have bck : Allowed r l (Shift.diag D t) w := fun _ _ _ => g
  have inv : Inverse w w := by
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
    simp [w]
  exact ⟨ht, ⟨MatrixTest.witness f bck (Shift.extensive_diag D ht) inv inv⟩⟩

end HookDescent

end

/-!
# Direct planar sharpness, independent of rectangle lifting

Corners and source-row coefficients are from Bjerkevik, arXiv:1609.02086v3,
Example 5.2, Equation (15). We evaluate these data on hook indicators.
-/

noncomputable section
namespace HookDescent.Sharp

open MatrixTest Gap
universe u

def triple {α : Type*} (x y z : α) (i : Fin 3) : α :=
  if i.val = 0 then x else if i.val = 1 then y else z

def bar (x y X Y : ℝ) (hx : x < X := by norm_num) (hy : y < Y := by norm_num) : Bar Bool where
  birth := Planar.pt x y
  death := Planar.pt X Y
  strict k := by cases k; exact hy; exact hx

def I : Fin 3 → Bar Bool :=
  triple (bar 0 1 10 11) (bar 0 (-1) 12 11) (bar 2 1 10 9)

def J : Fin 3 → Bar Bool :=
  triple (bar 1 0 11 10) (bar 1 0 9 12) (bar (-1) 2 11 10)

def F (K : Type u) [Field K] : Fin 3 → Fin 3 → K :=
  triple (triple 1 1 1) (triple 1 1 0) (triple 1 0 1)

def G (K : Type u) [Field K] : Fin 3 → Fin 3 → K :=
  triple (triple (-1) 1 1) (triple 1 0 (-1)) (triple 1 (-1) 0)

theorem forward (K : Type u) [Field K] : Allowed I J (Shift.diag Bool 1) (F K) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (h rfl).elim
    | (constructor <;> intro k <;> cases k <;>
       norm_num [I, J, triple, Planar.pt, bar, Shift.add, Shift.diag])

theorem backward (K : Type u) [Field K] : Allowed J I (Shift.diag Bool 1) (G K) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (h rfl).elim
    | (constructor <;> intro k <;> cases k <;>
       norm_num [I, J, triple, Planar.pt, bar, Shift.add, Shift.diag])

theorem fg (K : Type u) [Field K] : Inverse (F K) (G K) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Fin.sum_univ_three, F, G, triple]

theorem gf (K : Type u) [Field K] : Inverse (G K) (F K) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Fin.sum_univ_three, F, G, triple]

theorem interleave (K : Type u) [Field K] : Interleaved K (hooks I) (hooks J) 1 :=
  ⟨zero_le_one, ⟨witness (forward K) (backward K) (Shift.extensive_diag Bool zero_le_one)
    (fg K) (gf K)⟩⟩

theorem bounds (i : Fin 3) :
    (I i).birth true + 6 < (I i).death true ∧
    (J i).birth true + 6 < (J i).death true := by
  fin_cases i <;> norm_num [I, J, triple, Planar.pt, bar]

theorem survives {b : Bar Bool} (hb : b.birth true + 6 < b.death true)
    {t : ℝ} (ht : 0 ≤ t) (h : t < 3) :
    b.hook.live (Shift.diag Bool t (Shift.diag Bool t b.birth)) := by
  have T := Shift.extensive_diag Bool ht
  refine ⟨(T b.birth).trans (T _), fun bad => ?_⟩
  have hx : b.death true ≤ b.birth true + t + t := bad true
  linarith

theorem interleave_lower {K : Type u} [Field K] {t : ℝ}
    (h : Interleaved K (hooks I) (hooks J) t) : 1 ≤ t := by
  by_contra! lt
  obtain ⟨ht,w⟩ := h
  refine through_dead (U := hooks I) (W := hooks J) (p := (I 0).birth)
    (T := Shift.diag Bool t) (S := Shift.diag Bool t) K 0 (I 0).hook_birth
    (survives (bounds 0).1 ht (by linarith)) ?_ w
  intro j live
  have x := live.1 true
  have y := live.1 false
  fin_cases j <;> norm_num [I, J, triple, bar, Planar.pt, Shift.diag, Shift.add] at x y <;>
    linarith

theorem matching (K : Type u) [Field K] : Nonempty (Matching K I J 3) := by
  refine ⟨⟨Eq, fun _ _ _ a b => a.symm.trans b, fun _ _ _ a b => a.trans b.symm, ?_,
    fun i h => (h ⟨i, rfl⟩).elim, fun j h => (h ⟨j, rfl⟩).elim⟩⟩
  rintro i _ rfl
  apply singleton_sufficient K (by norm_num)
  all_goals fin_cases i <;> constructor <;> intro k <;> cases k <;>
    norm_num [I, J, triple, bar, Planar.pt, Shift.diag, Shift.add]

theorem necessary {K : Type u} [Field K] {t : ℝ} (low : t < 3)
    (m : Matching K I J t) {i j : Fin 3} (hi : i ≠ 0) (h : m.pair i j) : j = 0 := by
  obtain ⟨ht,⟨w⟩⟩ := m.cost i j h
  have f := singleton_arrow w (survives (bounds i).1 ht low)
  let w' : Interleaving K (singleHook (J j)) (singleHook (I i))
      (Shift.diag Bool t) (Shift.diag Bool t) :=
    ⟨w.hS,w.hT,w.g,w.f,w.right,w.left⟩
  have g := singleton_arrow w' (survives (bounds j).2 ht low)
  have a := f.1 false
  have b := f.2 false
  have c := g.1 true
  have d := g.2 true
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hi rfl).elim
    | rfl
    | (norm_num [I, J, triple, bar, Planar.pt, Shift.diag, Shift.add] at a b c d; linarith)

theorem matching_lower {K : Type u} [Field K] {t : ℝ} (ht : 0 ≤ t)
    (m : Matching K I J t) : 3 ≤ t := by
  by_contra! low
  have forced (i : Fin 3) (hi : i ≠ 0) : m.pair i 0 := by
    have ex : ∃ j, m.pair i j := by
      by_contra h
      exact survives_zero (U := singleHook (I i)) (T := Shift.diag Bool t)
        (S := Shift.diag Bool t) K () (I i).hook_birth (survives (bounds i).1 ht low)
        (m.unmatchedLeft i h).2
    obtain ⟨j, hj⟩ := ex
    exact (necessary low m hi hj) ▸ hj
  have impossible := m.uniqueLeft 1 2 0 (forced 1 (by decide)) (forced 2 (by decide))
  exact (by decide : (1 : Fin 3) ≠ 2) impossible

theorem sharpness (K : Type u) [Field K] :
    dI K (hooks I) (hooks J) = ENNReal.ofReal 1 ∧
    dB K I J = ENNReal.ofReal 3 := by
  constructor
  · refine le_antisymm (sInf_le ⟨_, interleave K, rfl⟩) ?_
    apply le_sInf
    rintro _ ⟨t,h,rfl⟩
    exact ENNReal.ofReal_le_ofReal (interleave_lower h)
  · refine le_antisymm (sInf_le ⟨_, by norm_num, matching K, rfl⟩) ?_
    apply le_sInf
    rintro _ ⟨t,ht,⟨m⟩,rfl⟩
    exact ENNReal.ofReal_le_ofReal (matching_lower ht m)

end HookDescent.Sharp

end
