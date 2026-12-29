import ThinPosets

/-!
# Naturality of the recovered direct sums

At a vertex p we use just the labels occupied there. A matched pair of
families induces an explicit permutation and rescaling on those coordinates.
All structure maps commute with this family of linear equivalences.
-/

namespace TensorTDA.Thin.Diagram

noncomputable section

open scoped Classical

variable {P I J K : Type*} [PartialOrder P] [Field K]
  (a : I → Diagram P K) (b : J → Diagram P K)

def live (p : P) : Set I := {i | p ∈ (a i).occupied}

abbrev Fibre (p : P) := live a p → K

/-- The direct sum of structure maps after removing the absent coordinates. -/
def transition (p q : P) : Fibre a p →ₗ[K] Fibre a q :=
  LinearMap.pi fun i : live a q =>
    (a i).value p q • ((LinearMap.proj i.val).comp (pad (live a p)))

theorem transition_pad {p q : P} (hpq : p ≤ q) (x : Fibre a p) (i : I) :
    pad (live a q) (transition a p q x) i =
      (a i).value p q * pad (live a p) x i := by
  rw [pad_apply]
  split
  · rfl
  · rename_i hn
    have he : (a i).value p q = 0 := by
      by_contra h
      exact hn ((a i).endpoints hpq h).1
    rw [he, zero_mul]

theorem transition_identity (p : P) : transition a p p = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change (a i).value p p * pad (live a p) x i = x i
  rw [(a i).identity, if_pos (show p ∈ (a i).occupied from i.property), one_mul,
    pad_apply, dif_pos i.property]

theorem transition_composition {p q r : P} (hpq : p ≤ q) (hqr : q ≤ r) :
    transition a p r = (transition a q r).comp (transition a p q) := by
  apply LinearMap.ext
  intro x
  apply pad_injective (live a r)
  funext i
  rw [LinearMap.comp_apply, transition_pad _ (hpq.trans hqr), transition_pad _ hqr,
    transition_pad _ hpq, (a i).compose hpq hqr, mul_assoc]

def NaturallyIsomorphic : Prop :=
  ∃ e : ∀ p : P, Fibre a p ≃ₗ[K] Fibre b p,
    ∀ p q, p ≤ q → ∀ x, e q (transition a p q x) = transition b p q (e p x)

variable (σ : I ≃ J) (u : I → P → K)

def transfer (p : P) : Fibre a p →ₗ[K] Fibre b p :=
  LinearMap.pi fun j : live b p =>
    u (σ.symm j) p • ((LinearMap.proj (σ.symm j)).comp (pad (live a p)))

theorem transfer_pad (ho : ∀ i, (a i).occupied = (b (σ i)).occupied)
    (p : P) (x : Fibre a p) (i : I) :
    pad (live b p) (transfer a b σ u p x) (σ i) =
      u i p * pad (live a p) x i := by
  rw [pad_apply]
  split
  · change u (σ.symm (σ i)) p * pad (live a p) x (σ.symm (σ i)) = _
    rw [σ.symm_apply_apply]
  · rename_i hn
    have hn' : i ∉ live a p := by
      change p ∉ (a i).occupied
      rw [ho]
      exact hn
    rw [pad_apply, dif_neg hn', mul_zero]

theorem transfer_bijective (ho : ∀ i, (a i).occupied = (b (σ i)).occupied)
    (hu : ∀ i p, u i p ≠ 0) (p : P) : Function.Bijective (transfer a b σ u p) := by
  constructor
  · intro x y he
    apply pad_injective (live a p)
    funext i
    apply mul_left_cancel₀ (hu i p)
    rw [← transfer_pad a b σ u ho, ← transfer_pad a b σ u ho, he]
  · intro y
    let x : Fibre a p := fun i => (u i p)⁻¹ * pad (live b p) y (σ i)
    refine ⟨x, ?_⟩
    apply pad_injective (live b p)
    funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [transfer_pad a b σ u ho, pad_apply]
    split
    · change u i p * ((u i p)⁻¹ * pad (live b p) y (σ i)) = _
      rw [← mul_assoc, mul_inv_cancel₀ (hu _ _), one_mul]
    · rename_i hn
      have hn' : σ i ∉ live b p := by
        change p ∉ (b (σ i)).occupied
        rw [← ho]
        exact hn
      rw [pad_apply, dif_neg hn', mul_zero]

theorem matching_natural (h : ∀ i, (a i).Isomorphic (b (σ i))) :
    NaturallyIsomorphic a b := by
  have ho := fun i => (h i).1
  choose v hv he using fun i => (h i).2
  let e (p : P) := LinearEquiv.ofBijective _ (transfer_bijective a b σ v ho hv p)
  refine ⟨e, ?_⟩
  intro p q hpq x
  change transfer a b σ v q (transition a p q x) =
    transition b p q (transfer a b σ v p x)
  apply pad_injective (live b q)
  funext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [transfer_pad a b σ v ho, transition_pad a hpq, transition_pad b hpq,
    transfer_pad a b σ v ho, ← mul_assoc, he i p q hpq, mul_assoc]

end

#print axioms transition_pad
#print axioms transition_identity
#print axioms transition_composition
#print axioms transfer_pad
#print axioms transfer_bijective
#print axioms matching_natural

end TensorTDA.Thin.Diagram

