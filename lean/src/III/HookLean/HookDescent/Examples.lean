import HookDescent.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ZMod

/-!
# An obstruction to lifting rectangle interleavings

Both sides have three equal cubes. The nonzero entries run along five
edges. The product on the central edge is minus one, so each diagonal
return is one over every field.
-/

noncomputable section
open scoped ENNReal
namespace HookDescent.Gap

universe u
variable {D X Y : Type} {K : Type u} [Field K]

structure Scale where
  side : ℝ
  delay : ℝ
  pos : 0 < delay
  long : delay + delay < side

def cubes (s : Scale) (a : X → Grade D) (i : X) : Bar D where
  birth := a i
  death k := a i k + s.side
  strict k := by linarith [s.pos, s.long]

def Close (s : Scale) (x y : Grade D) : Prop :=
  ∀ k, x k ≤ y k + s.delay ∧ y k ≤ x k + s.delay

def Separated (s : Scale) (a : X → Grade D) : Prop :=
  ∀ i j, i ≠ j → ∃ k, a j k + s.side ≤ a i k + s.delay + s.delay

variable {s : Scale} {a : X → Grade D} {b : Y → Grade D} {w : X → Y → K}

theorem compatible (h : ∀ i j, w i j ≠ 0 → Close s (a i) (b j)) :
    Weighted.Compatible (rects (cubes s a)) (rects (cubes s b))
      (Shift.diag D s.delay) w := by
  intro p q hpq i j hw hi hj
  refine ⟨⟨hi.1.trans hpq, fun k => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩
  · change q k < a i k + s.side
    have hh : q k + s.delay < b j k + s.side := hj.2 k
    linarith [(h i j hw k).2]
  · exact (h i j hw k).2.trans (add_le_add_left (hi.1 k) s.delay)
  · exact (add_le_add_left (hpq k) s.delay).trans_lt (hj.2 k)

theorem returns (h : ∀ i j, w i j ≠ 0 → Close s (a i) (b j)) (sep : Separated s a) :
    Weighted.Returns (rects (cubes s a)) (rects (cubes s b))
      (Shift.diag D s.delay) w := by
  intro p i j hi hj
  have ij : i = j := by
    by_contra e
    obtain ⟨k, hk⟩ := sep i j e
    have hp : a i k ≤ p k := hi.1 k
    have hq : p k + s.delay + s.delay < a j k + s.side := hj.2 k
    linarith
  subst j
  refine ⟨rfl, fun j hw => ⟨fun k => ?_, fun k => ?_⟩⟩
  · exact (h i j hw k).2.trans (add_le_add_left (hi.1 k) s.delay)
  · change p k + s.delay < b j k + s.side
    have hq : p k + s.delay + s.delay < a i k + s.side := hj.2 k
    linarith [(h i j hw k).1]

theorem long (K : Type u) [Field K] (s : Scale) (a : X → Grade D) (i : X) :
    ¬ Interleaved K (rects (fun _ : Unit => cubes s a i)) (empty D) s.delay := by
  rintro ⟨_, h⟩
  refine survives_zero (U := rects (fun _ : Unit => cubes s a i)) (p := a i)
    (T := Shift.diag D s.delay) (S := Shift.diag D s.delay) K ()
    (cubes s a i).rect_birth ?_ h
  refine ⟨fun k => ?_, fun k => ?_⟩
  · change a i k ≤ a i k + s.delay + s.delay
    linarith [s.pos]
  · change a i k + s.delay + s.delay < a i k + s.side
    linarith [s.long]

/-- The full list of geometric conditions for the two distance calculations. -/
structure Data (D : Type) where
  scale : Scale
  left : Fin 3 → Grade D
  right : Fin 3 → Grade D
  near : ∀ i j, i = 2 ∨ j = 0 → Close scale (left i) (right j)
  sepL : Separated scale left
  sepR : Separated scale right
  early : ∃ k, ∀ j, left 0 k + scale.delay ≤ right j k
  test : Grade D
  start0 : left 0 ≤ test
  start1 : left 1 ≤ test
  equal0 : ∃ k, test k = left 0 k
  equal1 : ∃ k, test k = left 1 k
  late : ∀ j, j ≠ 0 → ∃ k, test k + scale.side / 2 ≤ right j k

namespace Data

variable (d : Data D)

def A := cubes d.scale d.left
def B := cubes d.scale d.right

def forward (K : Type u) [Field K] (i j : Fin 3) : K :=
  if i = 2 ∨ j = 0 then 1 else 0

def backward (K : Type u) [Field K] (j i : Fin 3) : K :=
  if i = 2 ∧ j = 0 then -1 else forward K i j

theorem row (K : Type u) [Field K] (i : Fin 3) :
    ∑ j, backward K j i * forward K i j = 1 := by
  fin_cases i <;> simp +decide [Fin.sum_univ_three, backward, forward]

theorem column (K : Type u) [Field K] (j : Fin 3) :
    ∑ i, forward K i j * backward K j i = 1 := by
  fin_cases j <;> simp +decide [Fin.sum_univ_three, backward, forward]

/-- One interleaving for every field. -/
theorem rectangles (K : Type u) [Field K] :
    Interleaved K (rects d.A) (rects d.B) d.scale.delay := by
  have f : ∀ i j, forward K i j ≠ 0 → Close d.scale (d.left i) (d.right j) := by
    intro i j h
    apply d.near
    by_contra e
    exact h (if_neg e)
  have g : ∀ j i, backward K j i ≠ 0 → Close d.scale (d.right j) (d.left i) := by
    intro j i h k
    have he : i = 2 ∨ j = 0 := by
      by_contra e
      exact h ((if_neg (show ¬ (i = 2 ∧ j = 0) from fun a => e (.inl a.1))).trans (if_neg e))
    exact (d.near i j he k).symm
  exact ⟨d.scale.pos.le, ⟨Weighted.witness (compatible f) (compatible g)
    (returns f d.sepL) (returns g d.sepR) (Shift.extensive_diag D d.scale.pos.le)
    (row K) (column K)⟩⟩

theorem rectangles_lower {ε : ℝ} (h : Interleaved K (rects d.A) (rects d.B) ε) :
    d.scale.delay ≤ ε := by
  by_contra! low
  obtain ⟨he, w'⟩ := h
  obtain ⟨k, hk⟩ := d.early
  refine through_dead (U := rects d.A) (W := rects d.B) (p := d.left 0)
    (T := Shift.diag D ε) (S := Shift.diag D ε) K 0 (d.A 0).rect_birth ?_ ?_ w'
  · refine ⟨fun t => ?_, fun t => ?_⟩
    · change d.left 0 t ≤ d.left 0 t + ε + ε
      linarith
    · change d.left 0 t + ε + ε < d.left 0 t + d.scale.side
      linarith [d.scale.long]
  · intro j bad
    have hh : d.right j k ≤ d.left 0 k + ε := bad.1 k
    linarith [hk j]

theorem hooks_lower {ε : ℝ} (h : Interleaved K (hooks d.A) (hooks d.B) ε) :
    d.scale.side / 2 ≤ ε := by
  by_contra! low
  obtain ⟨he, w'⟩ := h
  let T := Shift.diag D ε
  have hp : d.test ≤ T (T d.test) := (Shift.extensive_diag D he d.test).trans
    (Shift.extensive_diag D he (T d.test))
  have survive (i : Fin 3) (hi : ∃ k, d.test k = d.left i k) :
      ¬ (d.A i).death ≤ T (T d.test) := by
    intro bad
    obtain ⟨k, hk⟩ := hi
    have hh : d.left i k + d.scale.side ≤ d.test k + ε + ε := bad k
    linarith
  have z0 := survive 0 d.equal0
  have z1 := survive 1 d.equal1
  refine two_through_at_most_one (U := hooks d.A) (W := hooks d.B)
    (p := d.test) (T := T) (S := T) 0 ?_ K 0 1 (by decide)
    ⟨d.start0, fun e => z0 (e.trans hp)⟩ ⟨d.start1, fun e => z1 (e.trans hp)⟩
    ⟨d.start0.trans hp, z0⟩ ⟨d.start1.trans hp, z1⟩ w'
  intro j hj
  by_contra nej
  obtain ⟨k, hk⟩ := d.late j nej
  have hh : d.right j k ≤ d.test k + ε := hj.1 k
  linarith

theorem no_hooks (K : Type u) [Field K] :
    ¬ Interleaved K (hooks d.A) (hooks d.B) d.scale.delay := by
  intro h
  linarith [d.hooks_lower h, d.scale.long]

private def zeroMap (K : Type u) [Field K] (U : X → Support D)
    (V : Y → Support D) (T : Shift D) : Natural K U V T where
  app _ := 0
  natural _ _ := (map_zero _).symm

private theorem zero_return (K : Type u) [Field K] (s : Scale) (a : X → Grade D)
    (V : Y → Support D) {T : Shift D} (hT : T.Extensive)
    (ht : ∀ p k, p k + s.side ≤ T (T p) k) :
    (zeroMap K V (hooks (cubes s a)) T).comp (zeroMap K (hooks (cubes s a)) V T) =
      Natural.eta K (hooks (cubes s a)) (Shift.extensive_comp hT hT) := by
  apply Natural.ext
  intro p x
  change 0 = move K (hooks (cubes s a)) ((hT p).trans (hT (T p))) x
  symm
  apply DFinsupp.ext
  intro i
  by_cases hi : (hooks (cubes s a) i).live p
  · have dead : ¬ (hooks (cubes s a) i).live (T (T p)) := by
      intro bad
      apply bad.2
      intro k
      exact (add_le_add_left (hi.1 k) s.side).trans (ht p k)
    exact slot_dead dead _
  · rw [move_apply, slot_dead hi (x i), map_zero]
    rfl

theorem hooks_upper (K : Type u) [Field K] :
    Interleaved K (hooks d.A) (hooks d.B) (d.scale.side / 2) := by
  let T := Shift.diag D (d.scale.side / 2)
  have he : 0 ≤ d.scale.side / 2 := by linarith [d.scale.pos, d.scale.long]
  have hT : T.Extensive := Shift.extensive_diag D he
  have ht : ∀ p k, p k + d.scale.side ≤ T (T p) k := by
    intro p k
    change p k + d.scale.side ≤ p k + d.scale.side / 2 + d.scale.side / 2
    linarith
  exact ⟨he, ⟨⟨hT, hT, zeroMap K (hooks d.A) (hooks d.B) T,
    zeroMap K (hooks d.B) (hooks d.A) T,
    zero_return K d.scale d.left (hooks d.B) hT ht,
    zero_return K d.scale d.right (hooks d.A) hT ht⟩⟩⟩

theorem distances (K : Type u) [Field K] :
    dI K (rects d.A) (rects d.B) = ENNReal.ofReal d.scale.delay ∧
    dI K (hooks d.A) (hooks d.B) = ENNReal.ofReal (d.scale.side / 2) := by
  constructor
  · refine le_antisymm (sInf_le ⟨_, d.rectangles K, rfl⟩) ?_
    apply le_sInf
    rintro _ ⟨ε, h, rfl⟩
    exact ENNReal.ofReal_le_ofReal (d.rectangles_lower h)
  · refine le_antisymm (sInf_le ⟨_, d.hooks_upper K, rfl⟩) ?_
    apply le_sInf
    rintro _ ⟨ε, h, rfl⟩
    exact ENNReal.ofReal_le_ofReal (d.hooks_lower h)

end Data
end HookDescent.Gap

end

/-!
# Two explicit three-by-three examples over every field

The planar example has rectangle distance 2 and hook distance 5/2.
The spatial example has rectangle distance 1 and hook distance 2.
-/

noncomputable section
namespace HookDescent.Gap

universe u

def triple {α : Type} (x y z : α) (i : Fin 3) : α :=
  if i.val = 0 then x else if i.val = 1 then y else z

namespace Planar

def pt (a b : ℝ) (k : Bool) := if k then a else b

def scale : Scale := ⟨5, 2, by norm_num, by norm_num⟩

def left := triple (pt (-2) 2) (pt (-1) 1) (pt 2 (-2))
def right := triple (pt 0 0) (pt 2 (-2)) (pt 3 (-3))

theorem close : ∀ i j, i = 2 ∨ j = 0 → Close scale (left i) (right j) := by
  intro i j e k
  rcases e with rfl | rfl
  · fin_cases j <;> cases k <;> norm_num [left, right, triple, pt, scale]
  · fin_cases i <;> cases k <;> norm_num [left, right, triple, pt, scale]

private theorem exists_coord (P : Bool → Prop) : (∃ k, P k) ↔ P true ∨ P false := by
  constructor
  · rintro ⟨k,h⟩
    cases k
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

theorem sepL : Separated scale left := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | exact (h rfl).elim | norm_num [left, triple, scale, pt, exists_coord]

theorem sepR : Separated scale right := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | exact (h rfl).elim | norm_num [right, triple, scale, pt, exists_coord]

def exampleData : Data Bool where
  scale := scale
  left := left
  right := right
  near := close
  sepL := sepL
  sepR := sepR
  early := by
    refine ⟨true, fun j => ?_⟩
    fin_cases j <;> norm_num [left, right, scale, pt, triple]
  test := pt (-1) 2
  start0 := by intro k; cases k <;> norm_num [pt, left, triple]
  start1 := by intro k; cases k <;> norm_num [pt, left, triple]
  equal0 := ⟨false, rfl⟩
  equal1 := ⟨true, rfl⟩
  late := by
    intro j h
    refine ⟨true, ?_⟩
    fin_cases j
    all_goals first | exact (h rfl).elim | norm_num [pt, right, triple, scale]

def A := exampleData.A
def B := exampleData.B

/-- All displayed summands meet the length condition in the printed lemma. -/
theorem counterexample (K : Type u) [Field K] :
    (∀ i, ¬ Interleaved K (rects (fun _ : Unit => A i)) (empty Bool) 2) ∧
    (∀ j, ¬ Interleaved K (rects (fun _ : Unit => B j)) (empty Bool) 2) ∧
    Interleaved K (rects A) (rects B) 2 ∧
    ¬ Interleaved K (hooks A) (hooks B) 2 :=
  ⟨long K scale left, long K scale right, exampleData.rectangles K, exampleData.no_hooks K⟩

theorem distances (K : Type u) [Field K] :
    dI K (rects A) (rects B) = ENNReal.ofReal 2 ∧
    dI K (hooks A) (hooks B) = ENNReal.ofReal (5 / 2) :=
  exampleData.distances K

end Planar

namespace Spatial

def scale : Scale := ⟨4, 1, by norm_num, by norm_num⟩

def left : Fin 3 → Grade (Fin 3) :=
  triple (triple (-1) 1 (-1)) (triple (-1) (-1) 1) (triple 1 (-1) (-1))

def right : Fin 3 → Grade (Fin 3) :=
  triple (triple 0 0 0) (triple 2 0 (-2)) (triple 2 (-2) 0)

theorem close : ∀ i j, i = 2 ∨ j = 0 → Close scale (left i) (right j) := by
  intro i j e k
  rcases e with rfl | rfl
  · fin_cases j <;> fin_cases k <;> norm_num [left, right, triple, scale]
  · fin_cases i <;> fin_cases k <;> norm_num [left, right, triple, scale]

private theorem exists_coord (P : Fin 3 → Prop) : (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨k,h⟩
    fin_cases k
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem sepL : Separated scale left := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | exact (h rfl).elim | norm_num [left, triple, scale, exists_coord]
  all_goals (simp +decide; norm_num)

theorem sepR : Separated scale right := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | exact (h rfl).elim | norm_num [right, triple, scale, exists_coord]
  all_goals (simp +decide; norm_num)

def exampleData : Data (Fin 3) where
  scale := scale
  left := left
  right := right
  near := close
  sepL := sepL
  sepR := sepR
  early := by
    refine ⟨0, fun j => ?_⟩
    fin_cases j <;> norm_num [left, right, scale, triple]
  test := triple (-1) 1 1
  start0 := by intro k; fin_cases k <;> norm_num [left, triple]
  start1 := by intro k; fin_cases k <;> norm_num [left, triple]
  equal0 := ⟨0, rfl⟩
  equal1 := ⟨0, rfl⟩
  late := by
    intro j h
    refine ⟨0, ?_⟩
    fin_cases j
    all_goals first | exact (h rfl).elim | norm_num [right, triple, scale]

def A := exampleData.A
def B := exampleData.B

theorem counterexample (K : Type u) [Field K] :
    (∀ i, ¬ Interleaved K (rects (fun _ : Unit => A i)) (empty (Fin 3)) 1) ∧
    (∀ j, ¬ Interleaved K (rects (fun _ : Unit => B j)) (empty (Fin 3)) 1) ∧
    Interleaved K (rects A) (rects B) 1 ∧
    ¬ Interleaved K (hooks A) (hooks B) 1 :=
  ⟨long K scale left, long K scale right, exampleData.rectangles K, exampleData.no_hooks K⟩

theorem distances (K : Type u) [Field K] :
    dI K (rects A) (rects B) = ENNReal.ofReal 1 ∧
    dI K (hooks A) (hooks B) = ENNReal.ofReal 2 := by
  have h := exampleData.distances K
  change dI K (rects A) (rects B) = ENNReal.ofReal 1 ∧
    dI K (hooks A) (hooks B) = ENNReal.ofReal (4 / 2) at h
  rw [show (4 : ℝ) / 2 = 2 by norm_num] at h
  exact h

end Spatial

end HookDescent.Gap

end

/-!
# Three squares against one

The forward assertion of Lemma 4.6 in arXiv:2208.00300v3 fails over
the field with two elements. The reverse statement proved in the
main files is independent of this example.
-/

noncomputable section
namespace HookDescent.Example

universe u
variable {D X Y : Type} {K : Type u} [Field K]

def box (v : Grade D) : Bar D where
  birth := v
  death k := v k + 3
  strict k := by linarith

def Near (a : X → Grade D) (b : Y → Grade D) : Prop :=
  ∀ i j k, a i k ≤ b j k + 1 ∧ b j k ≤ a i k + 1

def Separated (a : X → Grade D) : Prop :=
  ∀ i j, i ≠ j → ∃ k, a j k + 1 ≤ a i k

theorem near_symm {a : X → Grade D} {b : Y → Grade D} (h : Near a b) :
    Near b a := fun i j k => (h j i k).symm

theorem compatible (K : Type u) [Field K] {a : X → Grade D} {b : Y → Grade D} (h : Near a b) :
    Weighted.Compatible (rects (box ∘ a)) (rects (box ∘ b)) (Shift.diag D 1) (fun _ _ => (1 : K)) := by
  intro p q hpq i j _ hi hj
  refine ⟨⟨hi.1.trans hpq, fun k => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩
  · change q k < a i k + 3
    have hh : q k + 1 < b j k + 3 := hj.2 k
    linarith [(h i j k).2]
  · change b j k ≤ p k + 1
    exact (h i j k).2.trans (add_le_add_left (hi.1 k) _)
  · exact (add_le_add_left (hpq k) 1).trans_lt (hj.2 k)

theorem returns (K : Type u) [Field K] {a : X → Grade D} {b : Y → Grade D} (h : Near a b) (s : Separated a) :
    Weighted.Returns (rects (box ∘ a)) (rects (box ∘ b)) (Shift.diag D 1) (fun _ _ => (1 : K)) := by
  intro p i j hi hj
  have ij : i = j := by
    by_contra e
    obtain ⟨k, hk⟩ := s i j e
    have hp : a i k ≤ p k := hi.1 k
    have hq : p k + 1 + 1 < a j k + 3 := hj.2 k
    linarith
  subst j
  refine ⟨rfl, fun j _ => ⟨fun k => ?_, fun k => ?_⟩⟩
  · exact (h i j k).2.trans (add_le_add_left (hi.1 k) 1)
  · change p k + 1 < b j k + 3
    have hq : p k + 1 + 1 < a i k + 3 := hj.2 k
    linarith [(h i j k).1]

/-- Translates by (-1,1), (0,0) and (1,-1), with the true axis first. -/
def offset (i : Fin 3) (k : Bool) : ℝ :=
  if k then (i.val : ℝ) - 1 else 1 - (i.val : ℝ)

def center (_ : Unit) (_ : Bool) : ℝ := 0

def A : Fin 3 → Bar Bool := box ∘ offset
def B : Unit → Bar Bool := box ∘ center

theorem close : Near offset center := by
  intro i j k
  fin_cases i <;> cases k <;> norm_num [offset, center]

theorem distinct : Separated offset := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨false, by norm_num [offset]⟩
  · exact ⟨false, by norm_num [offset]⟩
  · exact ⟨true, by norm_num [offset]⟩
  · exact (hij rfl).elim
  · exact ⟨false, by norm_num [offset]⟩
  · exact ⟨true, by norm_num [offset]⟩
  · exact ⟨true, by norm_num [offset]⟩
  · exact (hij rfl).elim

theorem single : Separated center := fun i j h => (h (Subsingleton.elim i j)).elim

/-- The rectangle interleaving over any field with three equal to one. -/
theorem rectangles (h : (3 : K) = 1) : Interleaved K (rects A) (rects B) 1 := by
  refine ⟨zero_le_one, ⟨Weighted.witness (compatible K close) (compatible K (near_symm close))
    (returns K close distinct) (returns K (near_symm close) single)
    (Shift.extensive_diag Bool zero_le_one) ?_ ?_⟩⟩
  · intro i
    simp
  · intro j
    simpa using h

/-- Every single rectangle is significant at this delay. -/
theorem long_box (K : Type u) [Field K] (v : Grade D) :
    ¬ Interleaved K (rects (fun _ : Unit => box v)) (empty D) 1 := by
  rintro ⟨_, w⟩
  refine survives_zero (U := rects (fun _ : Unit => box v)) (p := v)
    (T := Shift.diag D 1) (S := Shift.diag D 1) K () (box v).rect_birth ?_ w
  refine ⟨fun k => ?_, fun k => ?_⟩
  · change v k ≤ v k + 1 + 1
    linarith
  · change v k + 1 + 1 < v k + 3
    linarith

/-- The two outside summands survive from (1,1) to (1+2ε,1+2ε) until ε=3/2. -/
theorem hooks_lower {ε : ℝ} (h : Interleaved K (hooks A) (hooks B) ε) : 3 / 2 ≤ ε := by
  by_contra! low
  obtain ⟨he, w⟩ := h
  let p : Grade Bool := fun _ => 1
  let T := Shift.diag Bool ε
  have hp : p ≤ T (T p) := (Shift.extensive_diag Bool he p).trans
    (Shift.extensive_diag Bool he (T p))
  have l0 : (A 0).birth ≤ p := by
    intro k
    cases k <;> norm_num [A, box, offset, p]
  have l2 : (A 2).birth ≤ p := by
    intro k
    cases k <;> norm_num [A, box, offset, p]
  have z0 : ¬ (A 0).death ≤ T (T p) := by
    intro bad
    have hh := bad false
    norm_num [A, box, offset, p, T, Shift.diag, Shift.add] at hh
    linarith
  have z2 : ¬ (A 2).death ≤ T (T p) := by
    intro bad
    have hh := bad true
    norm_num [A, box, offset, p, T, Shift.diag, Shift.add] at hh
    linarith
  exact two_through_one (U := hooks A) (V := hooks B) (p := p) (T := T) (S := T)
    K 0 2 (by decide) ⟨l0, fun e => z0 (e.trans hp)⟩ ⟨l2, fun e => z2 (e.trans hp)⟩
    ⟨l0.trans hp, z0⟩ ⟨l2.trans hp, z2⟩ w

theorem no_hooks (K : Type u) [Field K] : ¬ Interleaved K (hooks A) (hooks B) 1 := by
  intro h
  have := hooks_lower h
  norm_num at this

/-- A counterexample in positive dimension, with finite endpoints and
every displayed rectangle summand significant. -/
theorem counterexample :
    (∀ i, ¬ Interleaved (ZMod 2) (rects (fun _ : Unit => A i)) (empty Bool) 1) ∧
    (∀ j, ¬ Interleaved (ZMod 2) (rects (fun _ : Unit => B j)) (empty Bool) 1) ∧
    Interleaved (ZMod 2) (rects A) (rects B) 1 ∧
    ¬ Interleaved (ZMod 2) (hooks A) (hooks B) 1 :=
  ⟨fun i => long_box (ZMod 2) (offset i), fun j => long_box (ZMod 2) (center j),
    rectangles (K := ZMod 2) (by decide), no_hooks (ZMod 2)⟩

end HookDescent.Example

end
