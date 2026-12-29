import CellPlane

/-!
# Comparing the terms of two rank-exact resolutions

Use the right-minimality definition of a projective cover. Every term
of a resolution by covers is a retract of the corresponding term of
another rank-exact hook resolution. Retractions need only preserve the
cycles in both directions, so they can be normalized one degree at a time.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic TensorTDA.Cubic.Hooks Module

variable {K P A B C D : Type*} [Field K] [Lattice P]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    {X : Presentation K A P} {Y : Presentation K B P}
    {Z : Presentation K C P} {W : Presentation K D P}

/-- Right minimality of the map to its image. The image may be a
syzygy inside a larger module. -/
def RightMinimal (f : Morphism X Y) : Prop :=
  ∀ e : Morphism X X, f.comp e = f → ∀ p, Function.Bijective (e.linear p)

structure Retract (f : Morphism X Y) (g : Morphism Z W) where
  into : Morphism X Z
  back : Morphism Z X
  cancel : ∀ p x, back.linear p (into.linear p x) = x
  into_cycles : ∀ p x, f.linear p x = 0 → g.linear p (into.linear p x) = 0
  back_cycles : ∀ p x, g.linear p x = 0 → f.linear p (back.linear p x) = 0

section Normalize

variable (e : Morphism X X) (he : ∀ p, Function.Bijective (e.linear p))

noncomputable def inverse : Morphism X X where
  linear p := (LinearEquiv.ofBijective (e.linear p) (he p)).symm.toLinearMap
  natural := by
    intro p q h x
    apply (he q).injective
    rw [e.natural]
    change (LinearEquiv.ofBijective _ (he q)) ((LinearEquiv.ofBijective _ (he q)).symm _) =
      X.arrow h ((LinearEquiv.ofBijective _ (he p)) ((LinearEquiv.ofBijective _ (he p)).symm _))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem inverse_apply (p : P) (x : X.Fiber p) :
    (inverse e he).linear p (e.linear p x) = x :=
  (LinearEquiv.ofBijective _ (he p)).symm_apply_apply x

theorem apply_inverse (p : P) (x : X.Fiber p) :
    e.linear p ((inverse e he).linear p x) = x :=
  (LinearEquiv.ofBijective _ (he p)).apply_symm_apply x

theorem normalize {f : Morphism X Y} {g : Morphism Z W}
    (hm : RightMinimal f) (i : Morphism X Z) (r : Morphism Z X)
    (hc : ∀ p x, f.linear p (r.linear p (i.linear p x)) = f.linear p x)
    (hi : ∀ p x, f.linear p x = 0 → g.linear p (i.linear p x) = 0)
    (hr : ∀ p x, g.linear p x = 0 → f.linear p (r.linear p x) = 0) :
    Nonempty (Retract f g) := by
  let t := r.comp i
  have ht : f.comp t = f :=
    Morphism.ext fun p => LinearMap.ext (hc p)
  have h := hm t ht
  refine ⟨⟨i,(inverse t h).comp r, inverse_apply t h, hi, ?_⟩⟩
  intro p x hx
  let w := (inverse t h).linear p (r.linear p x)
  have h₁ : t.linear p w = r.linear p x := apply_inverse t h _ _
  change f.linear p w = 0
  exact (hc p w).symm.trans ((congrArg (f.linear p) h₁).trans (hr p x hx))

end Normalize

section Lift

/-- Vertical-kernel cycles lift along the next differential. -/
def LiftsCycles (f : Morphism X Y) (g : Morphism Y Z) : Prop :=
  ∀ {p q} (h : p ≤ q) (y : Y.Fiber p), Y.arrow h y = 0 → g.linear p y = 0 →
    ∃ x, X.arrow h x = 0 ∧ f.linear p x = y

theorem lift_of_rank (f : Morphism X Y) (g : Morphism Y Z)
    [FiniteDimensional K A] [FiniteDimensional K B]
    (he : ∀ p, Function.Exact (f.linear p) (g.linear p))
    (ha : ∀ {p q} (h : p ≤ q),
      finrank K (LinearMap.range (X.arrow h)) =
        finrank K (LinearMap.range (f.syzygy h)) + finrank K (LinearMap.range (g.syzygy h))) :
    LiftsCycles f g := by
  intro p q h
  have hf (x) (hx : x ∈ LinearMap.ker (f.linear p)) :
      X.arrow h x ∈ LinearMap.ker (f.linear q) := by
    rw [LinearMap.mem_ker, f.natural, LinearMap.mem_ker.mp hx, map_zero]
  have hg (x) (hx : x ∈ LinearMap.ker (g.linear p)) :
      Y.arrow h x ∈ LinearMap.ker (g.linear q) := by
    rw [LinearMap.mem_ker, g.natural, LinearMap.mem_ker.mp hx, map_zero]
  exact (rank_add_iff_lift (f.linear p) (g.linear p) (he p) (X.arrow h) (Y.arrow h)
    _ _ hf hg (fun x hx => by rw [← f.natural, hx, map_zero])).mp (ha h)

variable {I : Type*} [Finite I] {u v : I → P}

/-- Projectivity relative to a syzygy represented as a kernel. -/
theorem cycle_projective {f : Morphism X Y} {g : Morphism Y Z}
    (hf : LiftsCycles f g) (a : Morphism (diagram K u v) Y)
    (ha : ∀ p x, g.linear p (a.linear p x) = 0) :
    ∃ b : Morphism (diagram K u v) X, f.comp b = a := by
  choose x hx he using fun i =>
    hf (show u i ≤ u i ⊔ v i from le_sup_left) (evaluate u v Y a i).val
      (evaluate u v Y a i).property (ha _ _)
  let w : Values u v X := fun i => ⟨x i,hx i⟩
  refine ⟨fromValues u v X w, (homEquiv u v Y).injective ?_⟩
  funext i
  apply Subtype.ext
  change f.linear (u i) (evaluate u v X (fromValues u v X w) i) = _
  rw [evaluate_fromValues]
  exact he i

end Lift

section Steps

variable {I J : Type*} [Finite I] [Finite J] {u v : I → P} {s t : J → P}

theorem first_retract {a : Morphism (diagram K u v) X} {b : Morphism (diagram K s t) X}
    (hm : RightMinimal a) (ha : a.LiftsKernels) (hb : b.LiftsKernels) :
    Nonempty (Retract a b) := by
  obtain ⟨i,hi⟩ := projective u v (diagram K s t) b hb a
  obtain ⟨r,hr⟩ := projective s t (diagram K u v) a ha b
  have hi' (p x) : b.linear p (i.linear p x) = a.linear p x :=
    congrArg (fun m => m.linear p x) hi
  have hr' (p x) : a.linear p (r.linear p x) = b.linear p x :=
    congrArg (fun m => m.linear p x) hr
  exact normalize hm i r (fun p x => (hr' p _).trans (hi' p x))
    (fun p x h => (hi' p x).trans h) (fun p x h => (hr' p x).trans h)

theorem next_retract {f : Morphism X Y} {g : Morphism Z W} (R : Retract f g)
    {a : Morphism (diagram K u v) X} {b : Morphism (diagram K s t) Z}
    (hm : RightMinimal a) (ha : LiftsCycles a f) (hb : LiftsCycles b g)
    (ea : ∀ p, Function.Exact (a.linear p) (f.linear p))
    (eb : ∀ p, Function.Exact (b.linear p) (g.linear p)) :
    Nonempty (Retract a b) := by
  have h₁ (p x) : f.linear p (a.linear p x) = 0 := (ea p _).mpr ⟨x,rfl⟩
  have h₂ (p x) : g.linear p (b.linear p x) = 0 := (eb p _).mpr ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := cycle_projective hb (R.into.comp a)
    (fun p x => R.into_cycles p _ (h₁ p x))
  obtain ⟨r,hr⟩ := cycle_projective ha (R.back.comp b)
    (fun p x => R.back_cycles p _ (h₂ p x))
  have hi' (p x) : b.linear p (i.linear p x) = R.into.linear p (a.linear p x) :=
    congrArg (fun m => m.linear p x) hi
  have hr' (p x) : a.linear p (r.linear p x) = R.back.linear p (b.linear p x) :=
    congrArg (fun m => m.linear p x) hr
  apply normalize hm i r
  · intro p x
    rw [hr',hi',R.cancel]
  · intro p x h
    rw [hi',h,map_zero]
  · intro p x h
    rw [hr',h,map_zero]

end Steps

section AllDegrees

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {u v : ∀ n, I n → P} {s t : ∀ n, J n → P}
    (R : HookResolution X u v) (S : HookResolution X s t)

/-- Each map is a right-minimal cover of its image. -/
def ByCovers : Prop := RightMinimal R.aug ∧ ∀ n, RightMinimal (R.d n)

theorem retract_d (hm : ByCovers R) (n : ℕ) : Nonempty (Retract (R.d n) (S.d n)) := by
  induction n with
  | zero =>
    obtain ⟨h⟩ := first_retract hm.1 R.lifts S.lifts
    exact next_retract h (hm.2 0) (lift_of_rank _ _ R.exactAug R.rankAug)
      (lift_of_rank _ _ S.exactAug S.rankAug) R.exactAug S.exactAug
  | succ n ih =>
    obtain ⟨h⟩ := ih
    exact next_retract h (hm.2 (n+1))
      (lift_of_rank _ _ (R.exactSucc n) (R.rankSucc n))
      (lift_of_rank _ _ (S.exactSucc n) (S.rankSucc n))
      (R.exactSucc n) (S.exactSucc n)

/-- Every term of a resolution by covers is a retract of the other term. -/
theorem term_retract (S : HookResolution X s t) (hm : ByCovers R) (n : ℕ) :
    ∃ (i : Morphism (term K u v n) (term K s t n))
      (r : Morphism (term K s t n) (term K u v n)),
      ∀ p x, r.linear p (i.linear p x) = x := by
  cases n with
  | zero =>
    obtain ⟨h⟩ := first_retract hm.1 R.lifts S.lifts
    exact ⟨h.into,h.back,h.cancel⟩
  | succ n =>
    obtain ⟨h⟩ := retract_d R S hm n
    exact ⟨h.into,h.back,h.cancel⟩

end AllDegrees

#print axioms inverse
#print axioms normalize
#print axioms lift_of_rank
#print axioms cycle_projective
#print axioms first_retract
#print axioms next_retract
#print axioms retract_d
#print axioms term_retract

end TensorTDA.Cell
