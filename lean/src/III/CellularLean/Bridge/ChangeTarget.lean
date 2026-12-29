import CellResult

/-!
# Transport of a rank-exact resolution through an isomorphism
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic Module

variable {K E F V P : Type*} [Field K] [Lattice P]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup V] [Module K V]
    {M : Presentation K E P} {N : Presentation K F P}
    (e : Morphism M N) (he : ∀ p, Function.Bijective (e.linear p))

theorem rank_iso (e : Morphism M N) (he : ∀ p, Function.Bijective (e.linear p))
    {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (M.arrow h)) = finrank K (LinearMap.range (N.arrow h)) := by
  have hmap (x) (hx : x ∈ LinearMap.range (M.arrow h)) :
      e.linear q x ∈ LinearMap.range (N.arrow h) := by
    obtain ⟨v,rfl⟩ := hx
    exact ⟨e.linear p v,(e.natural h v).symm⟩
  let f := (e.linear q).restrict hmap
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ eq => Subtype.ext ((he q).injective (congrArg Subtype.val eq)),?_⟩
    rintro ⟨x,u,rfl⟩
    obtain ⟨v,rfl⟩ := (he p).surjective u
    exact ⟨⟨M.arrow h v,v,rfl⟩,Subtype.ext (e.natural h v)⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

theorem syzygy_rank_aux [FiniteDimensional K V] {X : Presentation K V P}
    (a : Morphism X M) {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (a.syzygy h)) +
        finrank K (LinearMap.ker (a.linear p) ⊓ LinearMap.ker (X.arrow h) :
          Submodule K (X.Fiber p)) =
      finrank K (LinearMap.ker (a.linear p)) := by
  have hmap (x) (hx : x ∈ LinearMap.ker (a.linear p)) :
      X.arrow h x ∈ LinearMap.ker (a.linear q) := by
    rw [LinearMap.mem_ker,a.natural,LinearMap.mem_ker.mp hx,map_zero]
  exact restrict_count (X.arrow h) _ _ hmap

theorem syzygy_rank [FiniteDimensional K V] {X : Presentation K V P}
    (he : ∀ p, Function.Bijective (e.linear p)) (a : Morphism X M) {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (a.syzygy h)) =
      finrank K (LinearMap.range ((e.comp a).syzygy h)) := by
  have hk : LinearMap.ker ((e.comp a).linear p) = LinearMap.ker (a.linear p) := by
    ext x
    exact map_eq_zero_iff (e.linear p) (he p).injective
  have h₁ := syzygy_rank_aux a h
  have h₂ := syzygy_rank_aux (e.comp a) h
  have h₃ := congrArg (fun S : Submodule K (X.Fiber p) => finrank K S) hk
  have h₄ := congrArg (fun S : Submodule K (X.Fiber p) =>
    finrank K (S ⊓ LinearMap.ker (X.arrow h) : Submodule K (X.Fiber p))) hk
  rw [h₃,h₄] at h₂
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {u v : ∀ i, A i → P}

def changeTarget (e : Morphism M N) (he : ∀ p, Function.Bijective (e.linear p))
    (R : HookResolution M u v) : HookResolution N u v where
  d := R.d
  aug := e.comp R.aug
  onto p := (he p).surjective.comp (R.onto p)
  lifts := by
    intro p q h y hy
    obtain ⟨w,rfl⟩ := (he p).surjective y
    rw [← e.natural,map_eq_zero_iff _ (he q).injective] at hy
    obtain ⟨x,hx,hx'⟩ := R.lifts h w hy
    exact ⟨x,hx,congrArg (e.linear p) hx'⟩
  exactAug := by
    intro p x
    change e.linear p (R.aug.linear p x) = 0 ↔ _
    rw [map_eq_zero_iff _ (he p).injective]
    exact R.exactAug p x
  exactSucc := R.exactSucc
  rankTerminal := by
    intro p q h
    rw [← rank_iso e he h,← syzygy_rank e he R.aug h]
    exact R.rankTerminal h
  rankAug := by
    intro p q h
    rw [← syzygy_rank e he R.aug h]
    exact R.rankAug h
  rankSucc := R.rankSucc

#print axioms rank_iso
#print axioms syzygy_rank
#print axioms changeTarget

end TensorTDA.Cell
