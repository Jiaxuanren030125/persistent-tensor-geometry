import Bridge.BOOS

/-!
# The terminal rank identity and the projective-cover criterion

The lifting field in a hook resolution follows from rank additivity
and pointwise surjectivity. Bijectivity of the fibres in right minimality
is equivalent to invertibility by a natural map.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic Module

variable {K E F P : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [Lattice P]
    {X : Presentation K E P} {Y : Presentation K F P}

/-- Only the source of the surjective map needs a finite ambient space. -/
theorem rank_lifts_iff [FiniteDimensional K E] (a : Morphism X Y)
    (hs : ∀ p, Function.Surjective (a.linear p)) :
    (∀ {p q} (h : p ≤ q),
      finrank K (LinearMap.range (X.arrow h)) =
        finrank K (LinearMap.range (a.syzygy h)) +
        finrank K (LinearMap.range (Y.arrow h))) ↔ a.LiftsKernels := by
  have ht {p q : P} (h : p ≤ q) :
      finrank K (LinearMap.range (X.arrow h)) =
        finrank K (LinearMap.range (a.syzygy h)) + finrank K (LinearMap.range (Y.arrow h)) ↔
        ∀ y, Y.arrow h y = 0 → ∃ x, X.arrow h x = 0 ∧ a.linear p x = y := by
    letI : FiniteDimensional K (Y.Fiber p) := Module.Finite.of_surjective _ (hs p)
    let z : Y.Fiber p →ₗ[K] Y.Fiber p := 0
    have he : Function.Exact (a.linear p) z := fun y =>
      ⟨fun _ => hs p y, fun _ => rfl⟩
    have ha (x) (hx : x ∈ LinearMap.ker (a.linear p)) :
        X.arrow h x ∈ LinearMap.ker (a.linear q) := by
      rw [LinearMap.mem_ker,a.natural,LinearMap.mem_ker.mp hx,map_zero]
    have hb : ∀ y ∈ z.ker, Y.arrow h y ∈ (⊤ : Submodule K (Y.Fiber q)) :=
      fun _ _ => Submodule.mem_top
    have hz : z.ker = ⊤ := LinearMap.ker_zero
    have hid := restrict_count (Y.arrow h) _ _ hb
    have hw : finrank K (z.ker ⊓ (Y.arrow h).ker : Submodule K (Y.Fiber p)) =
        finrank K (Y.arrow h).ker := by rw [hz,top_inf_eq]
    have hv : finrank K z.ker = finrank K (Y.Fiber p) := by rw [hz,finrank_top]
    rw [hw,hv] at hid
    have heq := Nat.add_right_cancel
      (hid.trans (Y.arrow h).finrank_range_add_finrank_ker.symm)
    have hh := rank_add_iff_lift (a.linear p) z he (X.arrow h) (Y.arrow h) _ _ ha hb
      (fun x hx => by rw [← a.natural,hx,map_zero])
    rw [heq] at hh
    exact hh.trans ⟨fun H y hy => H y hy rfl, fun H y hy _ => H y hy⟩
  exact ⟨fun h _ _ hp => (ht hp).mp (h hp),fun h _ _ hp => (ht hp).mpr (h hp)⟩

/-- Endomorphisms over the cover have two-sided natural inverses. -/
theorem cover_iff (a : Morphism X Y) :
    RightMinimal a ↔ ∀ e : Morphism X X, a.comp e = a →
      ∃ i : Morphism X X, (∀ p x, i.linear p (e.linear p x) = x) ∧
        ∀ p x, e.linear p (i.linear p x) = x := by
  constructor
  · intro h e he
    exact ⟨inverse e (h e he),inverse_apply e (h e he),apply_inverse e (h e he)⟩
  · intro h e he p
    obtain ⟨i,hi,hj⟩ := h e he
    exact ⟨Function.LeftInverse.injective (hi p),Function.RightInverse.surjective (hj p)⟩

#print axioms rank_lifts_iff
#print axioms cover_iff

end TensorTDA.Cell
