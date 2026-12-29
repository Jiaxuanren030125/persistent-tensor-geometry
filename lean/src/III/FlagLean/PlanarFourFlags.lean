import FlagTransport

/-!
# The planar four-flags lemma for a matrix of relation columns

In the final theorem `planar_four_flags`, the target grades of relation
labels and the source grades of generator labels are arbitrary pairs.
The field and matrix are unrestricted. Degree one is computed from the
actual neighbouring spaces of the image-intersection module and the
actual lower corners of its predecessor cubes.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

variable {V : Type*} [AddCommGroup V] [Module K V]
variable {X Y J T : Type*} [LinearOrder X] [LinearOrder Y] [LinearOrder J] [LinearOrder T]

def ChainFlag.preimage (F : ChainFlag K V J) (A : E →ₗ[K] V) : ChainFlag K E J where
  space j := (F.space j).comap A
  prior j := (F.prior j).comap A
  le j := Submodule.comap_mono (F.le j)
  earlier := fun _ _ h => Submodule.comap_mono (F.earlier h)

variable [Fintype I]

/-- Coordinate filtration, with the strict subspace at every grade.
It includes the zero predecessor at the first grade. -/
def gradeFlag (K : Type*) [Field K] (x : I → X) : ChainFlag K (I → K) X where
  prior i := (gradeStep K x i).1
  space i := (gradeStep K x i).2
  le _ := coord_mono fun _ h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.le⟩
  earlier := fun _ _ hij => coord_mono fun _ h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.trans_lt hij⟩

variable [Fintype X] [Fintype Y] [Fintype J] [Fintype T]

def imageSum (A : (I → K) →ₗ[K] V) (x : I → X) (y : I → Y)
    (F : ChainFlag K V J) (G : ChainFlag K V T) : ℕ :=
  ∑ b, ∑ b', ∑ a, ∑ a', imageBeta A
    (gradeStep K x b) (gradeStep K y b') (F.atStep a) (G.atStep a')

theorem imageSum_eq [FiniteDimensional K V]
    (A : (I → K) →ₗ[K] V) (x : I → X) (y : I → Y)
    (F : ChainFlag K V J) (G : ChainFlag K V T) :
    imageSum A x y F G = gridMass (gradeStep K x) (gradeStep K y)
      (F.preimage A).atStep (G.preimage A).atStep := by
  unfold imageSum gridMass
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  exact imageBeta_eq A (gradeStep K x b) (gradeStep K y b') (F.atStep a) (G.atStep a')
    ((gradeFlag K x).le b) ((gradeFlag K y).le b') (F.le a) (G.le a')

/-- The image-intersection version, for arbitrary source chains of subspaces. -/
theorem image_four_flags [FiniteDimensional K V]
    (A : (I → K) →ₗ[K] V) (x : I → X) (y : I → Y)
    (F : ChainFlag K V J) (G : ChainFlag K V T) :
    imageSum A x y F G ≤ coefficient K * (Fintype.card I + 1).choose 3 := by
  rw [imageSum_eq]
  exact four_flags_arbitrary x y (F.preimage A) (G.preimage A)

variable {B : Type*} [Fintype B]

/-- For relation labels `I` at targets `(x,y)` and generator labels `B` at
sources `(u,v)`, bound the total first multiplicity of the finite grid. -/
theorem planar_four_flags (A : (I → K) →ₗ[K] (B → K))
    (x : I → X) (y : I → Y) (u : B → J) (v : B → T) :
    (∑ b, ∑ b', ∑ a, ∑ a', imageBeta A (gradeStep K x b) (gradeStep K y b')
      (gradeStep K u a) (gradeStep K v a')) ≤
        coefficient K * (Fintype.card I + 1).choose 3 :=
  image_four_flags A x y (gradeFlag K u) (gradeFlag K v)

theorem planar_four_flags_binary (A : (I → K) →ₗ[K] (B → K))
    (x : I → X) (y : I → Y) (u : B → J) (v : B → T) (hk : Nat.card K = 2) :
    (∑ b, ∑ b', ∑ a, ∑ a', imageBeta A (gradeStep K x b) (gradeStep K y b')
      (gradeStep K u a) (gradeStep K v a')) ≤
        (Fintype.card I + 1).choose 3 := by
  simpa only [coefficient, if_pos hk, one_mul] using planar_four_flags A x y u v

#print axioms imageSum_eq
#print axioms image_four_flags
#print axioms planar_four_flags
#print axioms planar_four_flags_binary

end
end TensorTDA.Flag
