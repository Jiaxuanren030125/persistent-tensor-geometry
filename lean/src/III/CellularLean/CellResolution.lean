import CellBudget
import CellSeries

/-!
# The ordinary product resolution in dimension two

Each frame selects bases in the source slices. The cellular operators
act in the original coefficient modules, so arbitrary basis choices
give natural differentials after conjugation.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic TensorTDA.Cubic.FiniteSource Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {m n : ℕ}

section Frames

variable (M : Presentation K E (Grade m n))

def vertices (p : Grid m n) := C₀ (lifted M p)
def links (p : Grid m n) := C₁ (lifted M p)
def faces (p : Grid m n) := C₂ (lifted M p)

theorem lifted_mono (p : Grid m n) : Monotone (lifted M p) :=
  fun _ _ h => M.lift_mono le_rfl h

theorem aug_mem {z : Points m n} {x : Vert m n E} (hx : x ∈ restrictGrid (vertices M) z) :
    augment K x ∈ restrictGrid (lifted M) z :=
  augment_mem (lifted_mono M (src z)) hx

theorem first_mem {z : Points m n} {x : Edge m n E} (hx : x ∈ restrictGrid (links M) z) :
    d₁ K x ∈ restrictGrid (vertices M) z :=
  d₁_mem (lifted_mono M (src z)) hx

theorem second_mem {z : Points m n} {x : Table m n E} (hx : x ∈ restrictGrid (faces M) z) :
    d₂ K x ∈ restrictGrid (links M) z :=
  d₂_mem (lifted_mono M (src z)) hx

variable (R : Frame (vertices M)) (S : Frame (links M)) (T : Frame (faces M))

/-- The maps on labelled principal sums are defined on all pairs of grades
with finite first coordinate and arbitrary second coordinate. -/
noncomputable def ordinary : FiniteSource.Resolution (lastGrid m n) M
    (grades R.birth S.birth T.birth) (grades R.v S.v T.v) :=
  assemble
    (S.chart.map R.chart (d₁ K) (first_mem M))
    (T.chart.map S.chart (d₂ K) (second_mem M))
    (R.chart.map (targetChart M) (augment K) (aug_mem M))
    R.finite_birth S.finite_birth T.finite_birth
    (R.chart.map_surjective (targetChart M) (augment K) (aug_mem M)
      (fun {z} {_} hx => onto (L := lifted M (src z)) (y := z.2) hx))
    (S.chart.map_exact R.chart (targetChart M) (d₁ K) (first_mem M)
      (augment K) (aug_mem M)
      (fun {z} {_} hx => exact₀ (lifted_mono M (src z)) (y := z.2) hx))
    (T.chart.map_exact S.chart R.chart (d₂ K) (second_mem M)
      (d₁ K) (first_mem M)
      (fun {z} {_} hx => exact₁ (lifted_mono M (src z)) (y := z.2) hx))
    (T.chart.map_injective S.chart (d₂ K) (second_mem M) d₂_injective)

end Frames

section Size

variable [FiniteDimensional K E] (M : Presentation K E (Grade m n))

/-- Finite cells have weight at most four. The extra terminal vertex and
the edge from the maximum are charged individually. -/
noncomputable def bound : ℕ :=
  4 * finiteCost (lifted M) + finrank K (lifted M ⊤ ⊤) +
    finrank K (lifted M ⊤ (lastGrid m n))

theorem frames (X : ∀ b, Splitting (fun p => lifted M p b)) :
    ∃ (R : Frame (vertices M)) (S : Frame (links M)) (T : Frame (faces M)),
      (∑ i ∈ Finset.range 3, Fintype.card (Labels R.Label S.Label T.Label i)) ≤ bound M := by
  obtain ⟨R,hR⟩ := vertices_free (L := lifted M) X
  obtain ⟨S,hS⟩ := edges_free (L := lifted M) X
  obtain ⟨T,hT⟩ := squares_free (L := lifted M) X
  refine ⟨R,S,T,?_⟩
  rw [count_labels, bound]
  omega

end Size

section Coordinates

variable {G : Type*} [Fintype G] (M : Presentation K (G → K) (Grade m n)) (s : G → Grade m n)

/-- Splittings exist at every target, including the adjoined top. -/
theorem choose_frames (hU : M.U = active K s) :
    ∃ (R : Frame (vertices M)) (S : Frame (links M)) (T : Frame (faces M)),
      (∑ i ∈ Finset.range 3, Fintype.card (Labels R.Label S.Label T.Label i)) ≤ bound M := by
  have he (b : Grade m n) : Nonempty (Splitting (fun p => lifted M p b)) := by
    unfold lifted Presentation.Lift
    rw [hU]
    exact split_slice s (M.D b) (fun p : Grid m n => (↑p : Grade m n)) WithTop.coe_inf
  exact frames M (fun b => (he b).some)

/-- A finite-source principal resolution, stopping in degree two, with
the count obtained from the actual free slices. -/
theorem ordinary_exists (hU : M.U = active K s) :
    ∃ (I J H : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype H)
      (u v : ∀ i, Labels I J H i → Grade m n),
      Nonempty (FiniteSource.Resolution (lastGrid m n) M u v) ∧
      (∀ i, 3 ≤ i → IsEmpty (Labels I J H i)) ∧
      (∑ i ∈ Finset.range 3, Fintype.card (Labels I J H i)) ≤ bound M := by
  obtain ⟨R,S,T,h⟩ := choose_frames M s hU
  exact ⟨R.Label,S.Label,T.Label,R.finite,S.finite,T.finite,_,_,
    ⟨ordinary M R S T⟩,stop _ _ _,h⟩

end Coordinates

#print axioms lifted_mono
#print axioms aug_mem
#print axioms first_mem
#print axioms second_mem
#print axioms ordinary
#print axioms frames
#print axioms choose_frames
#print axioms ordinary_exists

end TensorTDA.Cell
