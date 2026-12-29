import FourFlags
import FlagImage

/-!
# The actual image-intersection cube

The four-coordinate value is the image of the selected target coordinate
subspace intersected with two source subspaces. Its two-face spaces are
computed at the lower corners directly. They are not replaced by pairwise
intersections of images.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

variable {V : Type*} [AddCommGroup V] [Module K V]

def readStep (w : Step K E) (i : Fin 4) (S : Finset (Fin 4)) : Submodule K E :=
  if i ∈ S then w.1 else w.2

def atCorner (D : Fin 4 → Step K E) (S : Finset (Fin 4)) : Submodule K E :=
  ⨅ i, readStep (D i) i S

def Nested (D : Fin 4 → Step K E) : Prop := ∀ i, (D i).1 ≤ (D i).2

theorem atCorner_mem (D : Fin 4 → Step K E) (h : Nested D) (S : Finset (Fin 4)) (v : E) :
    v ∈ atCorner D S ↔ v ∈ vertex D ∧ ∀ i ∈ S, v ∈ (D i).1 := by
  rw [atCorner, Submodule.mem_iInf, vertex, Submodule.mem_iInf]
  constructor
  · intro hv
    constructor
    · intro i
      have hi := hv i
      unfold readStep at hi
      split at hi
      · exact h i hi
      exact hi
    intro i hi
    simpa only [readStep, if_pos hi] using hv i
  rintro ⟨hu, hl⟩ i
  unfold readStep
  split
  · exact hl i (by assumption)
  exact hu i

theorem atCorner_one (D : Fin 4 → Step K E) (h : Nested D) (i : Fin 4) :
    atCorner D {i} = sides D i := by
  ext x
  rw [atCorner_mem D h]
  simp only [Finset.mem_singleton, forall_eq, sides, Submodule.mem_inf]

theorem atCorner_two (D : Fin 4 → Step K E) (h : Nested D) (i j : Fin 4) :
    atCorner D {i,j} = sides D i ⊓ sides D j := by
  ext x
  rw [atCorner_mem D h]
  simp only [Finset.mem_insert, Finset.mem_singleton, sides, Submodule.mem_inf]
  constructor
  · exact fun hx => ⟨⟨hx.1, hx.2 i (Or.inl rfl)⟩, hx.1, hx.2 j (Or.inr rfl)⟩
  rintro ⟨⟨hz, hi⟩, _, hj⟩
  refine ⟨hz, ?_⟩
  rintro k (rfl | rfl)
  · exact hi
  exact hj

theorem atCorner_four (a b c d : Step K E) (S : Finset (Fin 4)) :
    atCorner ![a,b,c,d] S =
      readStep a 0 S ⊓ readStep b 1 S ⊓ readStep c 2 S ⊓ readStep d 3 S := by
  ext x
  rw [atCorner, Submodule.mem_iInf, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_inf]
  constructor
  · exact fun h => ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
  rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  exact hd

variable (A : E →ₗ[K] V) (a b : Step K E) (c d : Step K V)

def pull (A : E →ₗ[K] V) (c : Step K V) : Step K E :=
  (c.1.comap A, c.2.comap A)

def lifted := ![a, b, pull A c, pull A d]

def imageCorner (S : Finset (Fin 4)) : Submodule K V :=
  (readStep a 0 S ⊓ readStep b 1 S).map A ⊓ readStep c 2 S ⊓ readStep d 3 S

theorem read_pull (i : Fin 4) (S : Finset (Fin 4)) :
    readStep (pull A c) i S = (readStep c i S).comap A := by
  unfold readStep
  split <;> rfl

theorem imageCorner_eq (S : Finset (Fin 4)) :
    imageCorner A a b c d S = (atCorner (lifted A a b c d) S).map A := by
  rw [imageCorner, lifted, atCorner_four, read_pull, read_pull,
    Submodule.map_inf_eq_map_inf_comap, Submodule.map_inf_eq_map_inf_comap]

/-- Multiplicity using the four individual neighbours and six lower corners.
Repeated or reversed ordered pairs only add zero or signed duplicates. -/
def imageBeta : ℕ :=
  finrank K (CornerHomology
    (fun i => imageCorner A a b c d {i}) (fun i j => imageCorner A a b c d {i,j}))

theorem lifted_nested (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) (hc : c.1 ≤ c.2) (hd : d.1 ≤ d.2) :
    Nested (lifted A a b c d) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact Submodule.comap_mono hc
  exact Submodule.comap_mono hd

theorem lifted_correction :
    vertex (lifted A a b c d) ⊓ ker A ≤ sides (lifted A a b c d) 2 := by
  rintro v ⟨hv, hz⟩
  refine ⟨hv, ?_⟩
  change A v ∈ c.1
  rw [mem_ker.mp hz]
  exact zero_mem _

theorem imageBeta_eq [FiniteDimensional K E] [FiniteDimensional K V]
    (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) (hc : c.1 ≤ c.2) (hd : d.1 ≤ d.2) :
    imageBeta A a b c d = cube a b (pull A c) (pull A d) := by
  have h := lifted_nested A a b c d ha hb hc hd
  let D := lifted A a b c d
  have h1 : (fun i => imageCorner A a b c d {i}) = fun i => (sides D i).map A := by
    funext i
    rw [imageCorner_eq, atCorner_one _ h]
  have h2 : (fun i j => imageCorner A a b c d {i,j}) =
      fun i j => (sides D i ⊓ sides D j).map A := by
    funext i j
    rw [imageCorner_eq, atCorner_two _ h]
  rw [imageBeta, h1, h2]
  exact image_homology_eq A (sides D) (vertex D) 2 (fun _ => inf_le_left)
    (lifted_correction A a b c d)

#print axioms imageCorner_eq
#print axioms imageBeta_eq

end
end TensorTDA.Flag
