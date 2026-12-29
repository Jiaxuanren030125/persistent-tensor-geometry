import CellFrame
import CellTop

/-!
# Transport along a common linear realization

A chart identifies each labelled fibre with the corresponding cellular
submodule. Its ambient map is independent of the grade. Conjugating
differentials by these charts preserves exactness and gives the required
naturality on the whole product.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic TensorTDA.Cubic.FiniteSource

variable {K E F G V W Z : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

section Realizations

variable {Q : Type*} [Lattice Q] {a : Q}

structure Chart (T : Q × Q →o Submodule K V) (X : Index a → Submodule K E) where
  val : V →ₗ[K] E
  inj : Function.Injective val
  into : ∀ {z : Index a} {v}, v ∈ T (point z) → val v ∈ X z
  onto : ∀ {z : Index a} {x}, x ∈ X z → ∃ v ∈ T (point z), val v = x

namespace Chart

variable {T : Q × Q →o Submodule K V} {U : Q × Q →o Submodule K W}
    {H : Q × Q →o Submodule K Z}
    {X : Index a → Submodule K E} {Y : Index a → Submodule K F} {B : Index a → Submodule K G}
    (R : Chart T X) (S : Chart U Y) (D : Chart H B)
    (f : E →ₗ[K] F) (hf : ∀ {z x}, x ∈ X z → f x ∈ Y z)
    (g : F →ₗ[K] G) (hg : ∀ {z x}, x ∈ Y z → g x ∈ B z)

noncomputable def equiv (z : Index a) : T (point z) ≃ₗ[K] X z :=
  LinearEquiv.ofBijective (R.val.restrict (fun _ => R.into (z := z))) ⟨
    fun _ _ h => Subtype.ext (R.inj (congrArg Subtype.val h)), by
      intro x
      obtain ⟨v,hv,h⟩ := R.onto x.property
      exact ⟨⟨v,hv⟩,Subtype.ext h⟩⟩

noncomputable def atPoint (z : Index a) : T (point z) →ₗ[K] U (point z) :=
  (S.equiv z).symm.toLinearMap.comp
    ((f.restrict (fun _ => hf (z := z))).comp (R.equiv z).toLinearMap)

theorem atPoint_val (z : Index a) (v : T (point z)) :
    S.val (R.atPoint S f hf z v).val = f (R.val v.val) := by
  let x : Y z := ⟨f (R.val v.val), hf (R.into (z := z) v.property)⟩
  exact congrArg Subtype.val ((S.equiv z).apply_symm_apply x)

noncomputable def map : FiniteSource.Map a T U where
  linear := R.atPoint S f hf
  natural := by
    intro p q h x
    apply Subtype.ext
    apply S.inj
    rw [atPoint_val, Submodule.coe_inclusion, Submodule.coe_inclusion, atPoint_val]

theorem map_val (z : Index a) (v : T (point z)) :
    S.val (((R.map S f hf).linear z) v).val = f (R.val v.val) :=
  R.atPoint_val S f hf z v

theorem map_injective (hin : Function.Injective f) (z : Index a) :
    Function.Injective ((R.map S f hf).linear z) := by
  intro x y h
  apply Subtype.ext
  apply R.inj
  apply hin
  rw [← R.map_val S f hf z x, ← R.map_val S f hf z y, h]

theorem map_surjective (hs : ∀ {z y}, y ∈ Y z → ∃ x ∈ X z, f x = y) (z : Index a) :
    Function.Surjective ((R.map S f hf).linear z) := by
  intro v
  obtain ⟨x,hx,h⟩ := hs (S.into (z := z) v.property)
  obtain ⟨u,hu,e⟩ := R.onto hx
  refine ⟨⟨u,hu⟩, Subtype.ext (S.inj ?_)⟩
  rw [map_val]
  exact (congrArg f e).trans h

theorem map_exact (hex : ∀ {z y}, y ∈ Y z → (g y = 0 ↔ ∃ x ∈ X z, f x = y))
    (z : Index a) :
    Function.Exact ((R.map S f hf).linear z) ((S.map D g hg).linear z) := by
  intro v
  rw [← Subtype.val_inj, ← D.inj.eq_iff, map_val, Submodule.coe_zero, map_zero,
    hex (S.into (z := z) v.property)]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨u,hu,e⟩ := R.onto hx
    refine ⟨⟨u,hu⟩, Subtype.ext (S.inj ?_)⟩
    rw [map_val]
    exact (congrArg f e).trans h
  · rintro ⟨u,rfl⟩
    exact ⟨_, R.into (z := z) u.property, (R.map_val S f hf z u).symm⟩

end Chart

end Realizations

section RealizationOnGrid

variable {m n : ℕ}

abbrev Points (m n : ℕ) := Index (lastGrid m n)

def src (z : Points m n) := clip z.1.val

theorem src_eq (z : Points m n) : (↑(src z) : Grade m n) = z.1.val := coe_clip z.1.property

def restrictGrid (X : Grid m n → Grade m n → Submodule K E) (z : Points m n) :=
  X (src z) z.2

namespace Frame

variable {X : Grid m n → Grade m n → Submodule K E} (R : Frame X)

def birth (i : R.Label) : Grade m n := ↑(R.u i)

theorem finite_birth (i : R.Label) : R.birth i ≤ lastGrid m n :=
  WithTop.coe_le_coe.mpr le_top

theorem live_iff (z : Points m n) (f : R.Label → K) :
    f ∈ principalSpace K R.birth R.v (point z) ↔ Live R.u R.v (src z) z.2 f := by
  have he (i : R.Label) :
      (R.birth i,R.v i) ≤ point z ↔ R.u i ≤ src z ∧ R.v i ≤ z.2 :=
    and_congr (coe_le_iff _ _) Iff.rfl
  change f ∈ active K (fun i => (R.birth i,R.v i)) (point z) ↔ _
  rw [mem_active]
  simp only [Live, he]

def chart : Chart (principalSpace K R.birth R.v) (restrictGrid X) where
  val := R.emit
  inj := R.injective
  into := fun {z} {v} hv => R.into ((R.live_iff z v).mp hv)
  onto := by
    intro z x hx
    obtain ⟨f,hf,h⟩ := R.onto hx
    exact ⟨f, (R.live_iff z f).mpr hf, h⟩

end Frame

def lifted (M : Presentation K E (Grade m n)) (p : Grid m n) (b : Grade m n) :=
  M.Lift (↑p) b

theorem lifted_eq (M : Presentation K E (Grade m n)) (z : Points m n) :
    restrictGrid (lifted M) z = intersectionSpace M (point z) := by
  unfold restrictGrid lifted
  rw [src_eq]
  rfl

def targetChart (M : Presentation K E (Grade m n)) :
    Chart (intersectionSpace M) (restrictGrid (lifted M)) where
  val := LinearMap.id
  inj := Function.injective_id
  into := by
    intro z x hx
    rw [lifted_eq]
    exact hx
  onto := by
    intro z x hx
    rw [lifted_eq] at hx
    exact ⟨x,hx,rfl⟩

end RealizationOnGrid

#print axioms Chart.equiv
#print axioms Chart.map
#print axioms Chart.map_injective
#print axioms Chart.map_surjective
#print axioms Chart.map_exact
#print axioms Frame.finite_birth
#print axioms Frame.live_iff
#print axioms Frame.chart
#print axioms targetChart

end TensorTDA.Cell
