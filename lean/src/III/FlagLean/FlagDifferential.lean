import PlanarFourFlags

/-!
# The signed degree-two differential and the finite Euler expression

Only strictly increasing pairs occur in the domain. Removing the smaller
index has positive sign and leaves the larger index. The differential
lands in ambient tuples, and the image is a subspace of the cycle space.
-/

namespace TensorTDA.Flag

noncomputable section
open Module Submodule LinearMap

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

variable {V : Type*} [AddCommGroup V] [Module K V]

abbrev Face := {p : Fin 4 × Fin 4 // p.1 < p.2}

theorem six_faces : Fintype.card Face = 6 := by decide

variable (P : Fin 4 → Fin 4 → Submodule K V)

abbrev TwoChains := (p : Face) → P p.val.1 p.val.2

def signedPair (p : Face) : P p.val.1 p.val.2 →ₗ[K] (Fin 4 → V) :=
  (LinearMap.single K (fun _ : Fin 4 => V) p.val.2 -
    LinearMap.single K (fun _ : Fin 4 => V) p.val.1).comp (P p.val.1 p.val.2).subtype

theorem signedPair_apply (p : Face) (v : P p.val.1 p.val.2) :
    signedPair P p v = Pi.single p.val.2 v.val - Pi.single p.val.1 v.val := rfl

def d₂ : TwoChains P →ₗ[K] (Fin 4 → V) :=
  LinearMap.lsum K (fun p : Face => ↥(P p.val.1 p.val.2)) K (signedPair P)

theorem d₂_on_face (p : Face) (v : P p.val.1 p.val.2) :
    d₂ P (Pi.single p v) = Pi.single p.val.2 v.val - Pi.single p.val.1 v.val := by
  rw [d₂, LinearMap.lsum_piSingle]
  rfl

theorem d₂_range (hs : ∀ i j, P i j = P j i) :
    range (d₂ P) = cornerRelations P := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [d₂, LinearMap.lsum_apply, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro p _
    rw [comp_apply, proj_apply, signedPair_apply]
    exact subset_span ⟨p.val.2, p.val.1, (u p).val, (hs _ _).le (u p).property, rfl⟩
  apply span_le.mpr
  rintro _ ⟨i, j, x, hx, rfl⟩
  rcases lt_trichotomy i j with h | h | h
  · let p : Face := ⟨(i,j), h⟩
    have hr : (Pi.single j x - Pi.single i x : Fin 4 → V) ∈ range (d₂ P) :=
      ⟨_, d₂_on_face P p ⟨x, hx⟩⟩
    exact neg_sub (Pi.single j x : Fin 4 → V) (Pi.single i x) ▸
      (range (d₂ P)).neg_mem hr
  · subst j
    rw [sub_self]
    exact zero_mem _
  let p : Face := ⟨(j,i), h⟩
  exact ⟨_, d₂_on_face P p ⟨x, (hs _ _).le hx⟩⟩

variable (A : E →ₗ[K] V) (a b : Step K E) (c d : Step K V)

def lowerFaces (i j : Fin 4) := imageCorner A a b c d {i,j}

def neighbours (i : Fin 4) := imageCorner A a b c d {i}

theorem lowerFaces_symm (i j : Fin 4) :
    lowerFaces A a b c d i j = lowerFaces A a b c d j i := by
  rw [lowerFaces, lowerFaces, Finset.pair_comm]

theorem boundaries_are_cycles
    (ha : a.1 ≤ a.2) (hb : b.1 ≤ b.2) (hc : c.1 ≤ c.2) (hd : d.1 ≤ d.2) :
    range (d₂ (lowerFaces A a b c d)) ≤ cycles (neighbours A a b c d) := by
  have h := lifted_nested A a b c d ha hb hc hd
  let D := lifted A a b c d
  have h1 : neighbours A a b c d = fun i => (sides D i).map A := by
    funext i
    rw [neighbours, imageCorner_eq, atCorner_one _ h]
  have h2 : lowerFaces A a b c d = fun i j => (sides D i ⊓ sides D j).map A := by
    funext i j
    rw [lowerFaces, imageCorner_eq, atCorner_two _ h]
  rw [d₂_range _ (lowerFaces_symm A a b c d), h1, h2, ← map_relations_exact,
    ← map_cycles A (sides D) (vertex D) 2 (fun _ => inf_le_left)
      (lifted_correction A a b c d)]
  exact Submodule.map_mono (relations_le _)

theorem imageBeta_signed :
    imageBeta A a b c d = finrank K ((cycles (neighbours A a b c d)) ⧸
      ((range (d₂ (lowerFaces A a b c d))).submoduleOf (cycles (neighbours A a b c d)))) := by
  rw [d₂_range _ (lowerFaces_symm A a b c d)]
  rfl

variable {X Y J T : Type*} [LinearOrder X] [LinearOrder Y] [LinearOrder J] [LinearOrder T]
  [Fintype I] [Fintype X] [Fintype Y] [Fintype J] [Fintype T]

/-- The upper estimate on the expression that appears on the right side of
the planar Euler identity. No assumption on the rank of the matrix. -/
theorem finite_expression [FiniteDimensional K V]
    (M : (I → K) →ₗ[K] V) (x : I → X) (y : I → Y)
    (F : ChainFlag K V J) (G : ChainFlag K V T) :
    finrank K (range M) + 2 * imageSum M x y F G ≤
      Fintype.card I + 2 * coefficient K * (Fintype.card I + 1).choose 3 := by
  have h := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  rw [mul_assoc]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (image_four_flags M x y F G))

#print axioms d₂_range
#print axioms boundaries_are_cycles
#print axioms imageBeta_signed
#print axioms finite_expression

end
end TensorTDA.Flag
