import ThinScalings

/-!
# Actual block maps

A coefficient vector Y is shared by all blocks. The component indices
are labels and may repeat the same array. The rank of the resulting
linear map is the sum of the individual ranks.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical
open Module LinearMap

variable {K I X Z : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Z] [Module K Z]

theorem rank_blocks [Fintype I] [FiniteDimensional K X] (F : I → X →ₗ[K] Z) :
    finrank K (LinearMap.range (LinearMap.piMap F)) =
      ∑ i, finrank K (LinearMap.range (F i)) := by
  let P : (∀ i, LinearMap.range (F i)) →ₗ[K] (I → Z) :=
    LinearMap.pi fun i => (LinearMap.range (F i)).subtype.comp (LinearMap.proj i)
  have hp : Function.Injective P := by
    intro x y he
    funext i
    exact Subtype.ext (congrFun he i)
  have hr : LinearMap.range (LinearMap.piMap F) = LinearMap.range P := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => ⟨F i (x i), x i, rfl⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      have hf (i : I) : ∃ x, F i x = (v i).val := (v i).property
      choose x hx using hf
      exact ⟨x, funext hx⟩
  rw [hr, LinearMap.finrank_range_of_inj hp, Module.finrank_pi_fintype]

namespace Pattern

variable {R C E : Type*} [Fintype E] (G : Pattern R C E)

/-- Use each row and column space once, with one shared edge probe. -/
def blockTest (a : I → E → K) (Y : E → K) :
    (I → C → K) →ₗ[K] (I → R → K) :=
  LinearMap.piMap (fun i => G.test (a i) Y)

theorem block_apply (a : I → E → K) (Y : E → K) (x : I → C → K) (i : I) (r : R) :
    G.blockTest a Y x i r =
      ∑ e, if G.row e = r then a i e * Y e * x i (G.col e) else 0 :=
  G.test_apply _ _ _ _

def blockRank (a : I → E → K) (Y : E → K) : ℤ :=
  finrank K (LinearMap.range (G.blockTest a Y))

theorem block_rank [Fintype I] [Fintype C] (a : I → E → K) (Y : E → K) :
    G.blockRank a Y = ∑ i, G.rank (a i) Y := by
  rw [blockRank, blockTest, rank_blocks (fun i => G.test (a i) Y), Nat.cast_sum]
  rfl

end Pattern

end

#print axioms rank_blocks
#print axioms Pattern.block_apply
#print axioms Pattern.block_rank

end TensorTDA.Thin

