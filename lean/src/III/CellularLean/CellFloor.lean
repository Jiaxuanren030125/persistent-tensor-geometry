import CellGrowth

/-!
# Extending an ordinary complex along grid floors

A grade outside the grid either sees a largest grid point or sees none.
For a product grade both components must have a floor, independently.
The value with a missing floor is zero. The differential is determined
by the map at the largest pair in the small grid.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic

variable {P Q : Type*} [Lattice P] [Lattice Q] {e : P → Q}

def Cut (e : P → Q) (p : P) (x : Q) : Prop := ∀ i, e i ≤ x ↔ i ≤ p

def Floors (e : P → Q) : Prop :=
  ∀ x i, e i ≤ x → ∃ p, Cut e p x

/-- A nonempty finite set of candidates closed under joins has a maximum. -/
theorem floors_of_sup [Finite P] (h : ∀ i j, e (i ⊔ j) = e i ⊔ e j) : Floors e := by
  intro x i hi
  let S := {p | e p ≤ x}
  obtain ⟨p,hp,hm⟩ := (Set.toFinite S).exists_maximal ⟨i,hi⟩
  refine ⟨p,fun j => ⟨fun hj => ?_,fun hj => ?_⟩⟩
  · refine le_trans le_sup_right (hm (y := p ⊔ j) ?_ le_sup_left)
    exact (h p j).le.trans (sup_le hp hj)
  · have h' : e j ⊔ e p = e p := (h j p).symm.trans (congrArg e (sup_eq_right.mpr hj))
    exact (sup_eq_right.mp h').trans hp

def Represents (e : P → Q) (p : P × P) (x : Q × Q) : Prop :=
  Cut e p.1 x.1 ∧ Cut e p.2 x.2

theorem represents_of_le (he : Floors e) {x : Q × Q} {i j : P}
    (hi : e i ≤ x.1) (hj : e j ≤ x.2) : ∃ p, Represents e p x := by
  obtain ⟨a,ha⟩ := he x.1 i hi
  obtain ⟨b,hb⟩ := he x.2 j hj
  exact ⟨(a,b),ha,hb⟩

variable {K E F G : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

structure Extension (e : P → Q) (X : P × P →o Submodule K E)
    (Y : Q × Q →o Submodule K E) : Prop where
  same : ∀ {p x}, Represents e p x → X p = Y x
  missing : ∀ {x}, (¬ ∃ p, Represents e p x) → Y x = ⊥

theorem principal_extension {I : Type*} [Finite I] (K : Type*) [Field K] (u v : I → P)
    (he : Floors e) :
    Extension e (principalSpace K u v) (principalSpace K (e ∘ u) (e ∘ v)) where
  same := by
    intro p x hp
    have hh : {i | (u i, v i) ≤ p} = {i | (e (u i), e (v i)) ≤ x} :=
      Set.ext fun i => (and_congr (hp.1 (u i)) (hp.2 (v i))).symm
    exact congrArg (Pi.spanSubset K) hh
  missing := by
    intro x hx
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    funext i
    exact mem_active.mp hz i (fun hi => hx (represents_of_le he hi.1 hi.2))

namespace Extension

variable [OrderTop P] {X : P × P →o Submodule K E} {X' : Q × Q →o Submodule K E}
    {Y : P × P →o Submodule K F} {Y' : Q × Q →o Submodule K F}
    {Z : P × P →o Submodule K G} {Z' : Q × Q →o Submodule K G}
    (R : Extension e X X') (S : Extension e Y Y') (T : Extension e Z Z')
    (f : ProductMap X Y) (g : ProductMap Y Z)

theorem upper (R : Extension e X X') (x : Q × Q) : X' x ≤ X ⊤ := by
  by_cases h : ∃ p, Represents e p x
  · obtain ⟨p,hp⟩ := h
    rw [← R.same hp]
    exact X.monotone le_top
  · rw [R.missing h]
    exact bot_le

theorem preserved (S : Extension e Y Y') (x : Q × Q) (u : X' x) :
    (f.linear ⊤ (Submodule.inclusion (R.upper x) u)).val ∈ Y' x := by
  by_cases h : ∃ p, Represents e p x
  · obtain ⟨p,hp⟩ := h
    let v := (LinearEquiv.ofEq _ _ (R.same hp)).symm u
    have hv := f.natural (show p ≤ ⊤ from le_top) v
    rw [← S.same hp]
    exact (show (f.linear ⊤ (Submodule.inclusion (X.monotone le_top) v)).val ∈ Y p by
      rw [hv]
      exact (f.linear p v).property)
  · have hu : u = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp (R.missing h) _ u.property)
    rw [hu, map_zero, map_zero, Submodule.coe_zero]
    exact Submodule.zero_mem _

noncomputable def extend (R : Extension e X X') (S : Extension e Y Y')
    (f : ProductMap X Y) : ProductMap X' Y' where
  linear x := LinearMap.codRestrict _
    (((Y ⊤).subtype.comp (f.linear ⊤)).comp (Submodule.inclusion (R.upper x)))
    (preserved R f S x)
  natural := by intro p q h x; rfl

theorem extend_at {p : P × P} {x : Q × Q} (h : Represents e p x) (u : X p) :
    (extend R S f).linear x (LinearEquiv.ofEq _ _ (R.same h) u) =
      LinearEquiv.ofEq _ _ (S.same h) (f.linear p u) :=
  Subtype.ext (congrArg (fun v : Y ⊤ => v.val) (f.natural (show p ≤ ⊤ from le_top) u))

theorem surjective (hs : ∀ p, Function.Surjective (f.linear p)) (x : Q × Q) :
    Function.Surjective ((extend R S f).linear x) := by
  intro z
  by_cases h : ∃ p, Represents e p x
  · obtain ⟨p,hp⟩ := h
    obtain ⟨z,rfl⟩ := (LinearEquiv.ofEq _ _ (S.same hp)).surjective z
    obtain ⟨u,rfl⟩ := hs p z
    exact ⟨_, extend_at R S f hp u⟩
  · have hz : z = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp (S.missing h) _ z.property)
    exact ⟨0,(map_zero _).trans hz.symm⟩

theorem exact (hs : ∀ p, Function.Exact (f.linear p) (g.linear p)) (x : Q × Q) :
    Function.Exact ((extend R S f).linear x) ((extend S T g).linear x) := by
  intro z
  by_cases h : ∃ p, Represents e p x
  · obtain ⟨p,hp⟩ := h
    obtain ⟨z,rfl⟩ := (LinearEquiv.ofEq _ _ (S.same hp)).surjective z
    rw [extend_at S T g hp, map_eq_zero_iff _ (LinearEquiv.ofEq _ _ (T.same hp)).injective, hs]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_, extend_at R S f hp u⟩
    · rintro ⟨u,hu⟩
      obtain ⟨u,rfl⟩ := (LinearEquiv.ofEq _ _ (R.same hp)).surjective u
      rw [extend_at R S f hp] at hu
      exact ⟨u,(LinearEquiv.ofEq _ _ (S.same hp)).injective hu⟩
  · have hz : z = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp (S.missing h) _ z.property)
    rw [hz]
    exact ⟨fun _ => ⟨0,map_zero _⟩, fun _ => map_zero _⟩

end Extension

section Resolution

variable [OrderTop P] {M : Presentation K E P} {N : Presentation K E Q}
    {I : ℕ → Type*} [∀ n, Fintype (I n)] {u v : ∀ n, I n → P}

/-- The extension is an ordinary principal resolution with identical labels. -/
noncomputable def stretch (he : Floors e)
    (hM : Extension e (intersectionSpace M) (intersectionSpace N)) (R : ProductResolution M u v) :
    ProductResolution N (fun n => e ∘ u n) (fun n => e ∘ v n) :=
  let H := fun i => principal_extension K (u i) (v i) he
  { d := fun i => Extension.extend (H (i+1)) (H i) (R.d i)
    aug := Extension.extend (H 0) hM R.aug
    onto := Extension.surjective (H 0) hM R.aug R.onto
    exactAug := Extension.exact (H 1) (H 0) hM (R.d 0) R.aug R.exactAug
    exactSucc := fun i => Extension.exact (H (i+2)) (H (i+1)) (H i)
      (R.d (i+1)) (R.d i) (R.exactSucc i) }

end Resolution

#print axioms floors_of_sup
#print axioms represents_of_le
#print axioms principal_extension
#print axioms Extension.upper
#print axioms Extension.preserved
#print axioms Extension.extend
#print axioms Extension.surjective
#print axioms Extension.exact
#print axioms stretch

end TensorTDA.Cell
