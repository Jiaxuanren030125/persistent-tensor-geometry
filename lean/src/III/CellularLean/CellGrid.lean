import CellLine

/-!
# The cellular complex of a rectangle

A target a keeps the cells whose upper corner lies at or below a.
Coefficients on each cell come from its lower corner. All four groups
are submodules of the same array module, with unoccupied entries zero.
-/

namespace TensorTDA.Cell

variable {K E : Type*} [Ring K] [AddCommGroup E] [Module K E] {m n : ℕ}

abbrev Grid (m n : ℕ) := Axis m × Axis n
abbrev Table (m n : ℕ) (E : Type*) := Axis m → Axis n → E

variable (L : Grid m n → Submodule K E) (a : Grid m n)

def box (r s : ℕ) : Submodule K (Table m n E) :=
  strip (fun i => strip (fun j => L (i,j)) a.2 s) a.1 r

def edges : Submodule K (Table m n E × Table m n E) :=
  (box L a 1 0).prod (box L a 0 1)

section Operators

variable (K) in
def dy : Table m n E →ₗ[K] Table m n E := (diff K).compLeft _

variable (K) in
def mass : Table m n E →ₗ[K] E := (total K).comp (total K)

variable (K) in
def boundary : (Table m n E × Table m n E) →ₗ[K] Table m n E :=
  (diff K).coprod (dy K)

variable (K) in
def square : Table m n E →ₗ[K] (Table m n E × Table m n E) :=
  (-dy K).prod (diff K)

variable (K) in
def spike (p : Grid m n) : E →ₗ[K] Table m n E :=
  (LinearMap.single K (fun _ => Axis n → E) p.1).comp
    (LinearMap.single K (fun _ => E) p.2)

theorem boundary_apply (x y : Table m n E) : boundary K (x,y) = diff K x + dy K y := rfl
theorem square_apply (x : Table m n E) : square K x = (-dy K x, diff K x) := rfl
theorem dy_apply (x : Table m n E) (i : Axis m) : dy K x i = diff K (x i) := rfl
theorem dx_dy (x : Table m n E) : diff K (dy K x) = dy K (diff K x) :=
  diff_map (diff K) x

theorem sum_dy (x : Table m n E) : total K (dy K x) = diff K (total K x) :=
  total_map (diff K) x

theorem boundary_square (x : Table m n E) : boundary K (square K x) = 0 := by
  rw [square_apply, boundary_apply, map_neg, dx_dy, neg_add_cancel]

theorem square_injective : Function.Injective (square K (m := m) (n := n) (E := E)) :=
  fun _ _ h => diff_injective (congrArg Prod.snd h)

theorem mass_spike (x : E) : mass K (spike K a x) = x := by
  change total K (total K (Pi.single a.1 (Pi.single a.2 x))) = x
  rw [total_single, total_single]

end Operators

section Rectangle

variable {L a} {r s : ℕ} {x : Table m n E}

theorem box_mono {L' : Grid m n → Submodule K E} {a' : Grid m n}
    (hL : ∀ p, L p ≤ L' p) (ha : a ≤ a') : box L a r s ≤ box L' a' r s :=
  strip_mono (fun i => strip_mono (fun j => hL (i,j)) ha.2) ha.1

theorem boxes_mono (hL : Monotone L) :
    Monotone (fun i => strip (fun j => L (i,j)) a.2 s) :=
  fun _ _ h => strip_mono (fun _ => hL ⟨h, le_rfl⟩) le_rfl

theorem dx_mem (hL : Monotone L) (hx : x ∈ box L a 1 s) : diff K x ∈ box L a 0 s :=
  diff_mem (boxes_mono hL) hx

theorem dy_mem (hL : Monotone L) (hx : x ∈ box L a r 1) : dy K x ∈ box L a r 0 := by
  intro i
  rw [dy_apply]
  exact ⟨diff_mem (L := fun j => L (i,j)) (a := a.2) (fun _ _ h => hL ⟨le_rfl, h⟩) (hx i).1,
    fun h => by rw [(hx i).2 h, map_zero]⟩

theorem col_mem (hL : Monotone L) (hx : x ∈ box L a 0 s) :
    total K x ∈ strip (fun j => L (a.1,j)) a.2 s :=
  total_mem (boxes_mono hL) hx

theorem mass_mem (hL : Monotone L) (hx : x ∈ box L a 0 0) :
    mass K x ∈ L a :=
  total_mem (L := fun j => L (a.1,j)) (a := a.2)
    (fun _ _ h => hL ⟨le_rfl, h⟩) (col_mem hL hx)

theorem spike_mem {w : E} (hw : w ∈ L a) : spike K a w ∈ box L a 0 0 :=
  single_mem (L := fun i => strip (fun j => L (i,j)) a.2 0) (a := a.1)
    (single_mem (L := fun j => L (a.1,j)) (a := a.2) hw)

theorem boundary_mem (hL : Monotone L) {e : Table m n E × Table m n E}
    (he : e ∈ edges L a) : boundary K e ∈ box L a 0 0 :=
  (box L a 0 0).add_mem (dx_mem hL he.1) (dy_mem hL he.2)

theorem square_mem (hL : Monotone L) (hx : x ∈ box L a 1 1) :
    square K x ∈ edges L a :=
  ⟨(box L a 1 0).neg_mem (dy_mem hL hx), dx_mem hL hx⟩

/-- Only the terminal column remains after solving in the horizontal direction. -/
theorem rectangle_exact₀ (hL : Monotone L) (hx : x ∈ box L a 0 0) :
    mass K x = 0 ↔ ∃ e ∈ edges L a, boundary K e = x := by
  constructor
  · intro hz
    obtain ⟨v, hv, hv'⟩ := (line_exact (L := fun j => L (a.1,j))
      (fun _ _ h => hL ⟨le_rfl, h⟩) (col_mem hL hx)).mp hz
    have hv0 : Pi.single a.1 v ∈ box L a 0 1 :=
      single_mem (L := fun i => strip (fun j => L (i,j)) a.2 1) hv
    have hs := (box L a 0 0).sub_mem hx (dy_mem hL hv0)
    have h0 : total K (x - dy K (Pi.single a.1 v)) = 0 := by
      rw [map_sub, sum_dy, total_single, hv', sub_self]
    obtain ⟨u, hu, hu'⟩ := (line_exact (boxes_mono hL) hs).mp h0
    exact ⟨(u, Pi.single a.1 v), ⟨hu, hv0⟩, by rw [boundary_apply, hu', sub_add_cancel]⟩
  · rintro ⟨⟨u,v⟩, he, rfl⟩
    change total K (total K (boundary K (u,v))) = 0
    rw [boundary_apply, map_add, diff_total_zero (show u ∈ box L a 1 0 from he.1),
      zero_add, sum_dy]
    exact diff_total_zero (col_mem hL (show v ∈ box L a 0 1 from he.2))

/-- The vertical component of a cycle determines its unique square filling. -/
theorem rectangle_exact₁ (hL : Monotone L) {e : Table m n E × Table m n E}
    (he : e ∈ edges L a) :
    boundary K e = 0 ↔ ∃ w ∈ box L a 1 1, square K w = e := by
  constructor
  · rcases e with ⟨u,v⟩
    intro hz
    have hu : u ∈ box L a 1 0 := he.1
    have hv : v ∈ box L a 0 1 := he.2
    have h := congrArg (total K) hz
    rw [boundary_apply, map_add, diff_total_zero hu, zero_add, sum_dy, map_zero] at h
    have h0 : total K v = 0 := diff_injective (h.trans (map_zero (diff K)).symm)
    obtain ⟨w, hw, hw'⟩ := (line_exact (boxes_mono hL) hv).mp h0
    refine ⟨w, hw, Prod.ext ?_ hw'⟩
    change -dy K w = u
    apply diff_injective (K := K)
    rw [map_neg, dx_dy, hw']
    exact (eq_neg_of_add_eq_zero_left hz).symm
  · rintro ⟨w, _, rfl⟩
    exact boundary_square w

end Rectangle

#print axioms dx_dy
#print axioms boundary_square
#print axioms square_injective
#print axioms mass_spike
#print axioms box_mono
#print axioms mass_mem
#print axioms spike_mem
#print axioms boundary_mem
#print axioms square_mem
#print axioms rectangle_exact₀
#print axioms rectangle_exact₁

end TensorTDA.Cell
