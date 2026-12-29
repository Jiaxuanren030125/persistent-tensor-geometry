import SliceCost

/-!
# Restriction from the full product

The input is an ordinary complex on all pairs with both coordinates
independently ordered. The conversion first restricts the complex and
then uses the diagonal quotient. The lattice has a terminal point, which
can be adjoined before forming the full product.
-/

namespace TensorTDA.Cubic

variable {K E E' E'' P : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  [AddCommGroup E''] [Module K E''] [Lattice P]

/-- A natural transformation between two inclusion diagrams on all pairs. -/
structure ProductMap (X : P × P →o Submodule K E) (Y : P × P →o Submodule K E') where
  linear : ∀ p, X p →ₗ[K] Y p
  natural : ∀ {p q} (h : p ≤ q) (x : X p),
    linear q (Submodule.inclusion (X.monotone h) x) =
      Submodule.inclusion (Y.monotone h) (linear p x)

namespace ProductMap

variable {X : P × P →o Submodule K E} {Y : P × P →o Submodule K E'}
    {Z : P × P →o Submodule K E''}
    (f : ProductMap X Y) (F : Presentation K E P) (G : Presentation K E' P)
    (eF : ∀ z : Window P, X z.val = F.windows.U z)
    (eG : ∀ z : Window P, Y z.val = G.windows.U z)

/-- Restrict to comparable pairs and identify equal subspaces. -/
noncomputable def restrict : LiftMap F G where
  linear z := (LinearEquiv.ofEq _ _ (eG z)).toLinearMap.comp
    ((f.linear z.val).comp (LinearEquiv.ofEq _ _ (eF z)).symm.toLinearMap)
  natural := by
    intro z w h x
    apply Subtype.ext
    exact congrArg (fun y : Y w.val => y.val)
      (f.natural (show z.val ≤ w.val from h) ((LinearEquiv.ofEq _ _ (eF z)).symm x))

theorem restrict_apply (z : Window P) (x : X z.val) :
    (f.restrict F G eF eG).linear z (LinearEquiv.ofEq _ _ (eF z) x) =
      LinearEquiv.ofEq _ _ (eG z) (f.linear z.val x) := by
  simp only [restrict, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem restrict_onto (hs : ∀ p, Function.Surjective (f.linear p)) (z : Window P) :
    Function.Surjective ((f.restrict F G eF eG).linear z) :=
  (LinearEquiv.ofEq _ _ (eG z)).surjective.comp
    ((hs z.val).comp (LinearEquiv.ofEq _ _ (eF z)).symm.surjective)

theorem restrict_exact (g : ProductMap Y Z) (H : Presentation K E'' P)
    (eH : ∀ z : Window P, Z z.val = H.windows.U z)
    (he : ∀ p, Function.Exact (f.linear p) (g.linear p)) (z : Window P) :
    Function.Exact ((f.restrict F G eF eG).linear z) ((g.restrict G H eG eH).linear z) := by
  intro y
  obtain ⟨y, rfl⟩ := (LinearEquiv.ofEq _ _ (eG z)).surjective y
  rw [g.restrict_apply, map_eq_zero_iff _ (LinearEquiv.ofEq _ _ (eH z)).injective, he]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨LinearEquiv.ofEq _ _ (eF z) x, f.restrict_apply F G eF eG z x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (LinearEquiv.ofEq _ _ (eF z)).surjective x
    rw [f.restrict_apply] at hx
    exact ⟨x, (LinearEquiv.ofEq _ _ (eG z)).injective hx⟩

end ProductMap

/-- Independent coordinates on the product for the lifted intersection. -/
def intersectionSpace (M : Presentation K E P) : P × P →o Submodule K E where
  toFun p := M.Lift p.1 p.2
  monotone' := fun _ _ h => M.lift_mono h.1 h.2

/-- A free inclusion diagram indexed by its actual pairs of birth labels. -/
def principalSpace (K : Type*) [Field K] {B : Type*} [Finite B] (u v : B → P) :
    P × P →o Submodule K (B → K) where
  toFun := active K (fun i => (u i, v i))
  monotone' := active_mono K _

theorem principal_restriction {B : Type*} [Finite B] (K : Type*) [Field K] (u v : B → P)
    (z : Window P) : principalSpace K u v z.val = (Hooks.diagram K u v).windows.U z :=
  (Hooks.principal_eq K u v z).symm

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

/-- A resolution by principal sums of the full product diagram. -/
structure ProductResolution (M : Presentation K E P) (u v : ∀ n, A n → P) where
  d : ∀ n, ProductMap (principalSpace K (u (n+1)) (v (n+1))) (principalSpace K (u n) (v n))
  aug : ProductMap (principalSpace K (u 0) (v 0)) (intersectionSpace M)
  onto : ∀ p, Function.Surjective (aug.linear p)
  exactAug : ∀ p, Function.Exact ((d 0).linear p) (aug.linear p)
  exactSucc : ∀ n p, Function.Exact ((d (n+1)).linear p) ((d n).linear p)

namespace ProductResolution

variable {M : Presentation K E P} {u v : ∀ n, A n → P} (R : ProductResolution M u v)

noncomputable def restrict (R : ProductResolution M u v) : IntersectionResolution M u v where
  d n := (R.d n).restrict _ _ (principal_restriction K _ _) (principal_restriction K _ _)
  aug := R.aug.restrict _ M (principal_restriction K _ _) (fun _ => rfl)
  onto := R.aug.restrict_onto _ M (principal_restriction K _ _) (fun _ => rfl) R.onto
  exactAug := (R.d 0).restrict_exact _ _ (principal_restriction K _ _)
    (principal_restriction K _ _) R.aug M (fun _ => rfl) R.exactAug
  exactSucc n := (R.d (n+1)).restrict_exact _ _ (principal_restriction K _ _)
    (principal_restriction K _ _) (R.d n) _ (principal_restriction K _ _) (R.exactSucc n)

variable [OrderTop P] [FiniteDimensional K E]

/-- Actual maps and rank-exact syzygies in every degree. -/
noncomputable def toHooks (R : ProductResolution M u v) (hM : M.D ⊤ = M.U ⊤) :
    HookResolution M u v :=
  R.restrict.convert hM

theorem transfer (R : ProductResolution M u v) (hM : M.D ⊤ = M.U ⊤)
    (degrees : Finset ℕ) :
    Nonempty (HookResolution M u v) ∧
      Hooks.size u v degrees ≤ ∑ n ∈ degrees, Fintype.card (A n) :=
  R.restrict.transfer hM degrees _ le_rfl

end ProductResolution

#print axioms ProductMap.restrict
#print axioms ProductMap.restrict_onto
#print axioms ProductMap.restrict_exact
#print axioms principal_restriction
#print axioms ProductResolution.restrict
#print axioms ProductResolution.toHooks
#print axioms ProductResolution.transfer

end TensorTDA.Cubic
