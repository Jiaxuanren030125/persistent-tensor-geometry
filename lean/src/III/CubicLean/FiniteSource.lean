import ProductInput

/-!
# The finite source and the added terminal target

Let `Q` be the lattice with the added greatest point and `m` the largest
finite grade. Extend from `Iic m × Q` to `Q × Q` by clamping the first
coordinate. No new principal labels are introduced.
-/

namespace TensorTDA.Cubic

variable {K E E' E'' Q : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  [AddCommGroup E''] [Module K E''] [Lattice Q]

namespace FiniteSource

abbrev Index (m : Q) := Set.Iic m × Q

def point {m : Q} (z : Index m) : Q × Q := (z.1.val, z.2)

def clamp (m : Q) (p : Q × Q) : Index m := (⟨p.1 ⊓ m, inf_le_right⟩, p.2)

theorem point_mono (m : Q) : Monotone (point (m := m)) := fun _ _ h => ⟨h.1, h.2⟩

theorem clamp_mono (m : Q) : Monotone (clamp m) :=
  fun _ _ h => ⟨inf_le_inf_right m h.1, h.2⟩

def Stable (m : Q) (X : Q × Q →o Submodule K E) : Prop :=
  ∀ p, X (point (clamp m p)) = X p

theorem active_clamp {A : Type*} [Finite A] (K : Type*) [Field K] (m : Q)
    (s : A → Q) (hs : ∀ i, s i ≤ m) (p : Q) :
    active K s (p ⊓ m) = active K s p := by
  have h : {i | s i ≤ p ⊓ m} = {i | s i ≤ p} :=
    Set.ext fun i => ⟨fun hi => hi.trans inf_le_left, fun hi => le_inf hi (hs i)⟩
  exact congrArg (Pi.spanSubset K) h

theorem intersection_stable {G : Type*} [Finite G] (M : Presentation K (G → K) Q)
    (m : Q) (s : G → Q) (hU : M.U = active K s) (hs : ∀ i, s i ≤ m) :
    Stable m (intersectionSpace M) := by
  intro p
  change M.D p.2 ⊓ M.U (p.1 ⊓ m) = M.D p.2 ⊓ M.U p.1
  rw [hU, active_clamp K m s hs]

theorem principal_stable {A : Type*} [Finite A] (K : Type*) [Field K] (m : Q)
    (u v : A → Q) (hu : ∀ i, u i ≤ m) : Stable m (principalSpace K u v) := by
  intro p
  have h : {i | (u i, v i) ≤ point (clamp m p)} = {i | (u i, v i) ≤ p} :=
    Set.ext fun i => ⟨fun hi => ⟨hi.1.trans inf_le_left, hi.2⟩,
      fun hi => ⟨le_inf hi.1 (hu i), hi.2⟩⟩
  exact congrArg (Pi.spanSubset K) h

structure Map (m : Q) (X : Q × Q →o Submodule K E) (Y : Q × Q →o Submodule K E') where
  linear : ∀ p : Index m, X (point p) →ₗ[K] Y (point p)
  natural : ∀ {p q : Index m} (h : p ≤ q) (x : X (point p)),
    linear q (Submodule.inclusion (X.monotone (point_mono m h)) x) =
      Submodule.inclusion (Y.monotone (point_mono m h)) (linear p x)

namespace Map

variable {m : Q} {X : Q × Q →o Submodule K E} {Y : Q × Q →o Submodule K E'}
    {Z : Q × Q →o Submodule K E''} (f : Map m X Y) (hx : Stable m X) (hy : Stable m Y)

noncomputable def extend : ProductMap X Y where
  linear p := (LinearEquiv.ofEq _ _ (hy p)).toLinearMap.comp
    ((f.linear (clamp m p)).comp (LinearEquiv.ofEq _ _ (hx p)).symm.toLinearMap)
  natural := by
    intro p q h x
    apply Subtype.ext
    exact congrArg (fun y : Y (point (clamp m q)) => y.val)
      (f.natural (clamp_mono m h) ((LinearEquiv.ofEq _ _ (hx p)).symm x))

theorem extend_apply (p : Q × Q) (x : X (point (clamp m p))) :
    (f.extend hx hy).linear p (LinearEquiv.ofEq _ _ (hx p) x) =
      LinearEquiv.ofEq _ _ (hy p) (f.linear (clamp m p) x) := by
  simp only [extend, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem extend_onto (hs : ∀ z, Function.Surjective (f.linear z)) (p : Q × Q) :
    Function.Surjective ((f.extend hx hy).linear p) :=
  (LinearEquiv.ofEq _ _ (hy p)).surjective.comp
    ((hs (clamp m p)).comp (LinearEquiv.ofEq _ _ (hx p)).symm.surjective)

theorem extend_exact (g : Map m Y Z) (hz : Stable m Z)
    (he : ∀ z, Function.Exact (f.linear z) (g.linear z)) (p : Q × Q) :
    Function.Exact ((f.extend hx hy).linear p) ((g.extend hy hz).linear p) := by
  intro y
  obtain ⟨y, rfl⟩ := (LinearEquiv.ofEq _ _ (hy p)).surjective y
  rw [g.extend_apply, map_eq_zero_iff _ (LinearEquiv.ofEq _ _ (hz p)).injective, he]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨LinearEquiv.ofEq _ _ (hx p) x, f.extend_apply hx hy p x⟩
  · rintro ⟨x, h⟩
    obtain ⟨x, rfl⟩ := (LinearEquiv.ofEq _ _ (hx p)).surjective x
    rw [f.extend_apply] at h
    exact ⟨x, (LinearEquiv.ofEq _ _ (hy p)).injective h⟩

end Map

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

/-- A resolution on the original product, with no source at infinity. -/
structure Resolution (m : Q) (M : Presentation K E Q) (u v : ∀ n, A n → Q) where
  finiteBirth : ∀ n i, u n i ≤ m
  d : ∀ n, Map m (principalSpace K (u (n+1)) (v (n+1))) (principalSpace K (u n) (v n))
  aug : Map m (principalSpace K (u 0) (v 0)) (intersectionSpace M)
  onto : ∀ z, Function.Surjective (aug.linear z)
  exactAug : ∀ z, Function.Exact ((d 0).linear z) (aug.linear z)
  exactSucc : ∀ n z, Function.Exact ((d (n+1)).linear z) ((d n).linear z)

namespace Resolution

variable {m : Q} {M : Presentation K E Q} {u v : ∀ n, A n → Q}
    (R : Resolution m M u v)

theorem stable (n : ℕ) (R : Resolution m M u v) :
    Stable m (principalSpace K (u n) (v n)) :=
  principal_stable K m _ _ (R.finiteBirth n)

noncomputable def extend (R : Resolution m M u v) (h : Stable m (intersectionSpace M)) :
    ProductResolution M u v where
  d n := (R.d n).extend (R.stable (n+1)) (R.stable n)
  aug := R.aug.extend (R.stable 0) h
  onto := R.aug.extend_onto (R.stable 0) h R.onto
  exactAug := (R.d 0).extend_exact (R.stable 1) (R.stable 0) R.aug h R.exactAug
  exactSucc n := (R.d (n+1)).extend_exact (R.stable (n+2)) (R.stable (n+1))
    (R.d n) (R.stable n) (R.exactSucc n)

theorem transfer [OrderTop Q] {G : Type*} [Fintype G]
    {N : Presentation K (G → K) Q} (R : Resolution m N u v)
    (s : G → Q) (hU : N.U = active K s) (hs : ∀ i, s i ≤ m)
    (ht : N.D ⊤ = N.U ⊤) (degrees : Finset ℕ) :
    Nonempty (HookResolution N u v) ∧
      Hooks.size u v degrees ≤ ∑ n ∈ degrees, Fintype.card (A n) :=
  (R.extend (intersection_stable N m s hU hs)).transfer ht degrees

end Resolution

#print axioms intersection_stable
#print axioms principal_stable
#print axioms Map.extend
#print axioms Map.extend_onto
#print axioms Map.extend_exact
#print axioms Resolution.extend
#print axioms Resolution.transfer

end FiniteSource

end TensorTDA.Cubic
