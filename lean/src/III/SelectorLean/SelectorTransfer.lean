import SelectorDescent
import ThinComplete

/-!
# Extending a natural isomorphism of sums in the vertex coordinates

Every extension matrix is defined by its original columns. Homogeneity
alone sufficed for descent of scalar isomorphisms in SelectorDescent.
Extending a possibly non-diagonal natural isomorphism uses linearity.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical

variable {K L X Y : Type*} [Field K] [Field L] (φ : K →+* L)

/-- Two linear maps out of the extension space agree once they agree on
all vectors of ground coordinates. -/
theorem linear_ext_of_ground [Fintype X] {F G : (X → L) →ₗ[L] (Y → L)}
    (h : ∀ v : X → K, F (φ ∘ v) = G (φ ∘ v)) : F = G := by
  apply LinearMap.ext
  intro z
  have hd : ∑ i, z i • (φ ∘ Pi.single i (1 : K)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hd, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

/-- The same coordinate matrix over the larger field. -/
def extendMatrix [Fintype X] (F : (X → K) →ₗ[K] (Y → K)) :
    (X → L) →ₗ[L] (Y → L) :=
  ∑ i : X, (LinearMap.proj i : (X → L) →ₗ[L] L).smulRight
    (φ ∘ F (Pi.single i 1))

theorem extendMatrix_ground [Fintype X] (F : (X → K) →ₗ[K] (Y → K)) (v : X → K) :
    extendMatrix φ F (φ ∘ v) = φ ∘ F v := by
  have hd : ∑ i, v i • Pi.single i (1 : K) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have he : F v = ∑ i, v i • F (Pi.single i (1 : K)) := by
    simpa only [map_sum, map_smul] using congrArg F hd.symm
  funext y
  rw [he]
  simp only [extendMatrix, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Finset.sum_apply, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul]

theorem extendMatrix_inverse [Fintype X] [Fintype Y] (F : (X → K) ≃ₗ[K] (Y → K)) :
    Function.LeftInverse (extendMatrix φ F.symm.toLinearMap) (extendMatrix φ F.toLinearMap) := by
  have he : (extendMatrix φ F.symm.toLinearMap).comp (extendMatrix φ F.toLinearMap) =
      LinearMap.id := by
    apply linear_ext_of_ground φ
    intro v
    rw [LinearMap.comp_apply, extendMatrix_ground, extendMatrix_ground]
    simp
  exact fun z => LinearMap.congr_fun he z

namespace Diagram

variable {P I J : Type*} [PartialOrder P] (a : I → Diagram P K) (b : J → Diagram P K)

/-- Extend every entry, including all comparable structure maps. -/
def extendFamily (i : I) : Diagram P L := (a i).extendField φ

theorem transition_ground (p q : P) (v : Fibre a p) :
    transition (extendFamily φ a) p q (φ ∘ v) = φ ∘ transition a p q v := by
  funext i
  change φ ((a i).value p q) * pad (live a p) (φ ∘ v) i.val =
    φ ((a i).value p q * pad (live a p) v i.val)
  rw [map_mul, pad_apply, pad_apply]
  split <;> simp

/-- Arbitrary changes of basis in the vertex spaces still intertwine
after extension of all entries. -/
theorem extend_natural [Fintype I] [Fintype J] (h : NaturallyIsomorphic a b) :
    NaturallyIsomorphic (extendFamily φ a) (extendFamily φ b) := by
  obtain ⟨e, he⟩ := h
  let E (p : P) : Fibre (extendFamily φ a) p ≃ₗ[L] Fibre (extendFamily φ b) p :=
    LinearEquiv.ofBijective (extendMatrix φ (e p).toLinearMap)
      ⟨(extendMatrix_inverse φ (e p)).injective,
        (extendMatrix_inverse φ (e p).symm).surjective⟩
  refine ⟨E, ?_⟩
  intro p q hpq
  have hmap : (extendMatrix φ (e q).toLinearMap).comp (transition (extendFamily φ a) p q) =
      (transition (extendFamily φ b) p q).comp (extendMatrix φ (e p).toLinearMap) := by
    apply linear_ext_of_ground (X := live a p) (Y := live b q) φ
    intro v
    calc
      _ = extendMatrix φ (e q).toLinearMap (φ ∘ transition a p q v) :=
        congrArg (extendMatrix φ (e q).toLinearMap) (transition_ground φ a p q v)
      _ = φ ∘ (e q) (transition a p q v) := extendMatrix_ground φ (e q).toLinearMap _
      _ = φ ∘ transition b p q (e p v) := by rw [he p q hpq]
      _ = transition (extendFamily φ b) p q (φ ∘ e p v) :=
        (transition_ground φ b p q (e p v)).symm
      _ = _ := congrArg (transition (extendFamily φ b) p q)
        (extendMatrix_ground φ (e p).toLinearMap v).symm
  exact fun z => LinearMap.congr_fun hmap z

end Diagram

end

#print axioms linear_ext_of_ground
#print axioms extendMatrix_ground
#print axioms extendMatrix_inverse
#print axioms Diagram.transition_ground
#print axioms Diagram.extend_natural

end TensorTDA.Thin
