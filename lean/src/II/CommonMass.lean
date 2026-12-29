import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Return-loss mass at zero and for small weights

Finite-dimensional diagrams on a finite preorder are handled directly.
For a natural pair we split a common diagram from a sufficiently high
power of its return. Cancellation of a smallest nonzero factor yields one
universal summand. A multiplicity proof identifies it with the multiset
intersection in any indecomposable decompositions.

The real-parameter statement uses all natural maps on a finite rectangular
step grid, including the exterior cells. The right-hand estimate at zero
uses a covering by thin slabs at the grid cuts. The last section also proves
attainment of minimum integrated error at each fixed nonnegative delay.
The final section strengthens the zero-delay statement to simultaneous
minimization of every transition rank of each return-error image.
-/

noncomputable section

namespace TensorTDA.R2.CommonMass

open Filter
open Module (finrank)

universe u v w
variable {K : Type u} [Field K] {I : Type v} [Preorder I]

/-- A pointwise finite-dimensional persistence module on a preordered set.
All arrows, not only a set of generators, are part of this structure. -/
structure Diagram (K : Type u) [Field K] (I : Type v) [Preorder I] where
  obj : I → Type w
  [add : ∀ i, AddCommGroup (obj i)]
  [modK : ∀ i, Module K (obj i)]
  [fd : ∀ i, FiniteDimensional K (obj i)]
  arr : ∀ {i j}, i ≤ j → (obj i →ₗ[K] obj j)
  refl : ∀ i (x : obj i), arr le_rfl x = x
  trans : ∀ {i j k} (h : i ≤ j) (l : j ≤ k) (x : obj i),
    arr l (arr h x) = arr (le_trans h l) x

attribute [instance] Diagram.add Diagram.modK Diagram.fd

variable {M N Q : Diagram.{u,v,w} K I}

/-- A comparison at delay zero, with the full naturality condition. -/
structure Arrow (M N : Diagram.{u,v,w} K I) where
  app : ∀ i, M.obj i →ₗ[K] N.obj i
  nat : ∀ {i j} (h : i ≤ j) (x : M.obj i), app j (M.arr h x) = N.arr h (app i x)

def Arrow.comp (g : Arrow N Q) (f : Arrow M N) : Arrow M Q where
  app i := (g.app i).comp (f.app i)
  nat h x := by simp only [LinearMap.comp_apply, f.nat h, g.nat h]

@[simp] theorem Arrow.comp_apply (g : Arrow N Q) (f : Arrow M N) (i : I) (x : M.obj i) :
    (g.comp f).app i x = g.app i (f.app i x) := rfl

def Arrow.id (M : Diagram.{u,v,w} K I) : Arrow M M where
  app _ := LinearMap.id
  nat _ _ := rfl

def Arrow.zero (M N : Diagram.{u,v,w} K I) : Arrow M N where
  app _ := 0
  nat _ _ := by simp

/-- A chosen splitting. The image of the inclusion and the kernel of the
retraction give an internal direct sum at every grade, compatibly with arrows. -/
structure Split (A M : Diagram.{u,v,w} K I) where
  inc : Arrow A M
  ret : Arrow M A
  retract : ∀ i x, ret.app i (inc.app i x) = x

/-- The two embeddings are allowed to differ. One shared diagram is required. -/
structure Shared (M N : Diagram.{u,v,w} K I) where
  obj : Diagram.{u,v,w} K I
  left : Split obj M
  right : Split obj N

theorem Split.inj {A : Diagram.{u,v,w} K I} (s : Split A M) (i : I) :
    Function.Injective (s.inc.app i) :=
  Function.LeftInverse.injective (s.retract i)

theorem Split.dim_le {A : Diagram.{u,v,w} K I} (s : Split A M) (i : I) :
    finrank K (A.obj i) ≤ finrank K (M.obj i) :=
  LinearMap.finrank_le_finrank_of_injective (s.inj i)

theorem Split.isCompl {A : Diagram.{u,v,w} K I} (s : Split A M) (i : I) :
    IsCompl (LinearMap.range (s.inc.app i)) (LinearMap.ker (s.ret.app i)) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hk
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    have h := LinearMap.mem_ker.mp hk
    rw [s.retract] at h
    rw [h, map_zero]
  · apply codisjoint_iff.mpr
    rw [Submodule.eq_top_iff']
    intro x
    apply Submodule.mem_sup.mpr
    refine ⟨_, LinearMap.mem_range_self (s.inc.app i) (s.ret.app i x),
      x - s.inc.app i (s.ret.app i x), ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, s.retract, sub_self]

def Arrow.pow (t : Arrow M M) (n : ℕ) : Arrow M M where
  app i := (t.app i : Module.End K (M.obj i)) ^ n
  nat {i j} h x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, t.nat h]

theorem Arrow.pow_succ (t : Arrow M M) (n : ℕ) (i : I) (x : M.obj i) :
    (t.pow (n+1)).app i x = t.app i ((t.pow n).app i x) := by
  change ((t.app i : Module.End K (M.obj i)) ^ (n+1)) x = _
  rw [pow_succ', Module.End.mul_apply]
  rfl

theorem Arrow.fixed_pow (t : Arrow M M) (i : I) (x : M.obj i) (hx : t.app i x = x)
    (n : ℕ) : (t.pow n).app i x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [t.pow_succ n i x, ih, hx]

theorem Arrow.fitting [Finite I] (t : Arrow M M) :
    ∃ n : ℕ, ∀ i : I, IsCompl
      (LinearMap.ker ((t.pow (n+1)).app i))
      (LinearMap.range ((t.pow (n+1)).app i)) := by
  have ev : ∀ᶠ n : ℕ in atTop, ∀ i, IsCompl
      (LinearMap.ker ((t.pow n).app i))
      (LinearMap.range ((t.pow n).app i)) := by
    apply Filter.eventually_all.mpr
    intro i
    exact LinearMap.eventually_isCompl_ker_pow_range_pow (t.app i : Module.End K (M.obj i))
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp ev
  exact ⟨n, hn (n+1) (Nat.le_succ _)⟩

/-! ## Splitting the image of a regularized comparison -/

/-- A subdiagram defined by pointwise images of one natural transformation. -/
def Arrow.image (f : Arrow M N) : Diagram.{u,v,w} K I where
  obj i := LinearMap.range (f.app i)
  arr {i j} h := (N.arr h).restrict (p := LinearMap.range (f.app i))
    (q := LinearMap.range (f.app j)) (by
      intro y hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      exact LinearMap.mem_range.mpr ⟨M.arr h x, f.nat h x⟩)
  refl i x := Subtype.ext (N.refl i x.1)
  trans h l x := Subtype.ext (N.trans h l x.1)

def Arrow.embed (f : Arrow M N) : Arrow f.image N where
  app i := (LinearMap.range (f.app i)).subtype
  nat _ _ := rfl

def Arrow.onto (f : Arrow M N) : Arrow M f.image where
  app i := (f.app i).rangeRestrict
  nat h x := Subtype.ext (f.nat h x)

@[simp] theorem Arrow.embed_onto (f : Arrow M N) (i : I) (x : M.obj i) :
    f.embed.app i (f.onto.app i x) = f.app i x := rfl

/-- The restriction of an endomorphism to its own image. -/
def Arrow.onImage (t : Arrow M M) : Arrow t.image t.image :=
  t.onto.comp t.embed

theorem Arrow.onImage_inj (t : Arrow M M)
    (hd : ∀ i, Disjoint (LinearMap.ker (t.app i)) (LinearMap.range (t.app i)))
    (i : I) : Function.Injective (t.onImage.app i) := by
  change Function.Injective
    (((t.app i).rangeRestrict).comp (LinearMap.range (t.app i)).subtype)
  intro x y hxy
  have he : t.app i x.val = t.app i y.val := congrArg Subtype.val hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact Submodule.disjoint_def.mp (hd i) _ (LinearMap.mem_ker.mpr
    (by rw [map_sub, he, sub_self])) ((LinearMap.range (t.app i)).sub_mem x.property y.property)

/-- A pointwise injective endomorphism on finite-dimensional fibres has a
natural inverse. No global bound on the dimensions is used in this step. -/
theorem Arrow.inverse_exists (t : Arrow M M) (hinj : ∀ i, Function.Injective (t.app i)) :
    ∃ r : Arrow M M, (∀ i x, r.app i (t.app i x) = x) ∧
      (∀ i x, t.app i (r.app i x) = x) := by
  let e (i : I) : M.obj i ≃ₗ[K] M.obj i := LinearEquiv.ofInjectiveEndo (t.app i) (hinj i)
  have hn : ∀ {i j} (h : i ≤ j) (x : M.obj i),
      (e j).symm (M.arr h x) = M.arr h ((e i).symm x) := by
    intro i j h x
    apply (e j).injective
    rw [LinearEquiv.apply_symm_apply]
    change M.arr h x = t.app j (M.arr h ((e i).symm x))
    rw [t.nat h]
    exact congrArg (M.arr h) ((e i).apply_symm_apply x).symm
  refine ⟨⟨fun i => (e i).symm.toLinearMap, fun h x => hn h x⟩, ?_, ?_⟩
  · exact fun i x => (e i).symm_apply_apply x
  · exact fun i x => (e i).apply_symm_apply x

/-- If a factored endomorphism acts injectively on its image, this image
splits off *both* diagrams through which it factors. -/
theorem Arrow.image_shared (a : Arrow M N) (b : Arrow N M) (t : Arrow M M)
    (ht : ∀ i x, b.app i (a.app i x) = t.app i x)
    (hd : ∀ i, Disjoint (LinearMap.ker (t.app i)) (LinearMap.range (t.app i))) :
    Nonempty (Split t.image M) ∧ Nonempty (Split t.image N) := by
  obtain ⟨r, hr, _⟩ := t.onImage.inverse_exists (t.onImage_inj hd)
  let p := r.comp t.onto
  have hp : ∀ i x, p.app i (t.embed.app i x) = x := hr
  refine ⟨⟨t.embed, p, hp⟩, ⟨a.comp t.embed, r.comp (p.comp b), ?_⟩⟩
  intro i x
  simp only [Arrow.comp_apply, ht]
  rw [← t.embed_onto i (t.embed.app i x), hp]
  exact hr i x

/-! ## Fixed vectors and ranks of return errors -/

def returnEnd (f : Arrow M N) (g : Arrow N M) (i : I) :
    Module.End K (M.obj i) := (g.comp f).app i

def returnError (f : Arrow M N) (g : Arrow N M) (i : I) :
    Module.End K (M.obj i) := LinearMap.id - returnEnd f g i

def matched (f : Arrow M N) (g : Arrow N M) (i : I) : ℕ :=
  finrank K (LinearMap.ker (returnError f g i))

def defect (f : Arrow M N) (g : Arrow N M) (i : I) : ℕ :=
  finrank K (LinearMap.range (returnError f g i))

def dims (A : Diagram.{u,v,w} K I) (i : I) := finrank K (A.obj i)

theorem mem_fixed (f : Arrow M N) (g : Arrow N M) (i : I) {x : M.obj i} :
    x ∈ LinearMap.ker (returnError f g i) ↔ g.app i (f.app i x) = x := by
  rw [LinearMap.mem_ker]
  change x - g.app i (f.app i x) = 0 ↔ _
  exact sub_eq_zero.trans eq_comm

theorem defect_add_matched (f : Arrow M N) (g : Arrow N M) (i : I) :
    defect f g i + matched f g i = dims M i :=
  LinearMap.finrank_range_add_finrank_ker (returnError f g i)

/-- Fixed vectors transport injectively to fixed vectors on the opposite side. -/
theorem matched_le_rev (f : Arrow M N) (g : Arrow N M) (i : I) :
    matched f g i ≤ matched g f i := by
  let L := LinearMap.ker (returnError f g i)
  let R := LinearMap.ker (returnError g f i)
  have hmap : ∀ x ∈ L, f.app i x ∈ R := by
    intro x hx
    apply (mem_fixed g f i).mpr
    rw [(mem_fixed f g i).mp hx]
  let phi : L →ₗ[K] R := (f.app i).restrict hmap
  have hinj : Function.Injective phi := by
    intro x y h
    have he : f.app i x.val = f.app i y.val := congrArg Subtype.val h
    apply Subtype.ext
    have h' := congrArg (g.app i) he
    rwa [(mem_fixed f g i).mp x.property, (mem_fixed f g i).mp y.property] at h'
  exact LinearMap.finrank_le_finrank_of_injective hinj

theorem matched_symm (f : Arrow M N) (g : Arrow N M) (i : I) :
    matched f g i = matched g f i :=
  le_antisymm (matched_le_rev f g i) (matched_le_rev g f i)

/-- One *common diagram*, simultaneously at every grade, dominates both
return nullities. A different fibrewise summand for each grade would not suffice. -/
theorem fitting_bound [Finite I] (f : Arrow M N) (g : Arrow N M) :
    ∃ s : Shared M N, ∀ i,
      matched f g i ≤ dims s.obj i ∧ matched g f i ≤ dims s.obj i := by
  let t := g.comp f
  obtain ⟨n,hn⟩ := t.fitting
  have factor : ∀ i x, g.app i ((f.comp (t.pow n)).app i x) = (t.pow (n+1)).app i x :=
    fun i x => (t.pow_succ n i x).symm
  obtain ⟨⟨a⟩,⟨b⟩⟩ := Arrow.image_shared (f.comp (t.pow n)) g _ factor
    (fun i => (hn i).disjoint)
  refine ⟨⟨(t.pow (n+1)).image, a, b⟩, fun i => ?_⟩
  rw [matched_symm g f i]
  apply and_self_iff.mpr
  have hle : LinearMap.ker (returnError f g i) ≤
      LinearMap.range ((t.pow (n+1)).app i) := by
    intro x hx
    exact LinearMap.mem_range.mpr ⟨x, t.fixed_pow i x ((mem_fixed f g i).mp hx) _⟩
  exact Submodule.finrank_mono hle

/-- The comparison factoring through a shared summand. -/
def Shared.forward (s : Shared M N) : Arrow M N := s.right.inc.comp s.left.ret

def Shared.backward (s : Shared M N) : Arrow N M := s.left.inc.comp s.right.ret

theorem Shared.return_eq (s : Shared M N) (i : I) (x : M.obj i) :
    s.backward.app i (s.forward.app i x) = s.left.inc.app i (s.left.ret.app i x) := by
  simp only [Shared.backward, Shared.forward, Arrow.comp_apply, s.right.retract]

theorem Shared.kernel_eq (s : Shared M N) (i : I) :
    LinearMap.ker (returnError s.forward s.backward i) = LinearMap.range (s.left.inc.app i) := by
  apply SetLike.ext
  intro x
  rw [mem_fixed, s.return_eq]
  constructor
  · intro hx
    exact LinearMap.mem_range.mpr ⟨s.left.ret.app i x,hx⟩
  · rintro ⟨y, rfl⟩
    rw [s.left.retract]

theorem Shared.matched_eq (s : Shared M N) (i : I) :
    matched s.forward s.backward i = dims s.obj i ∧
      matched s.backward s.forward i = dims s.obj i := by
  rw [matched_symm s.backward s.forward i]
  apply and_self_iff.mpr
  unfold matched
  rw [s.kernel_eq i]
  exact LinearMap.finrank_range_of_inj (s.left.inj i)

/-- Each comparison can be replaced by a split one, improving *both*
rank errors pointwise. -/
theorem regularization [Finite I] (f : Arrow M N) (g : Arrow N M) :
    ∃ s : Shared M N, ∀ i, defect s.forward s.backward i ≤ defect f g i ∧
      defect s.backward s.forward i ≤ defect g f i := by
  obtain ⟨s,hs⟩ := fitting_bound f g
  refine ⟨s, fun i => ?_⟩
  obtain ⟨hl,hr⟩ := hs i
  obtain ⟨h₁,h₂⟩ := s.matched_eq i
  have hu := defect_add_matched f g i
  have hv := defect_add_matched g f i
  have hu' := defect_add_matched s.forward s.backward i
  have hv' := defect_add_matched s.backward s.forward i
  omega

/-! ## Weighted rank and optimization over all natural pairs -/

section Weighted

variable [Fintype I]

/-- Grid cell weights, taken to be the volumes in the geometric application. -/
def mass (a : I → ℝ) (M : Diagram.{u,v,w} K I) : ℝ :=
  ∑ i, a i * dims M i

def cost (a : I → ℝ) (f : Arrow M N) (g : Arrow N M) : ℝ :=
  ∑ i, a i * ((defect f g i : ℝ) + defect g f i)

def costSet (a : I → ℝ) (M N : Diagram.{u,v,w} K I) : Set ℝ :=
  {r | ∃ (f : Arrow M N) (g : Arrow N M), cost a f g = r}

def massSet (a : I → ℝ) (M N : Diagram.{u,v,w} K I) : Set ℝ :=
  {r | ∃ s : Shared M N, mass a s.obj = r}

/-- The infimum is over both directions, without imposing invertibility. -/
def lossZero (a : I → ℝ) (M N : Diagram.{u,v,w} K I) : ℝ :=
  sInf (costSet a M N)

/-- Common summand mass is specified intrinsically, without choosing a
decomposition into indecomposable summands. -/
def commonMass (a : I → ℝ) (M N : Diagram.{u,v,w} K I) : ℝ :=
  sSup (massSet a M N)

/-- Finite rank profiles suffice, including for infinite coefficient fields. -/
theorem massSet_finite (a : I → ℝ) (M N : Diagram.{u,v,w} K I) :
    (massSet a M N).Finite := by
  let V := ∀ i, Fin (dims M i + 1)
  let val : V → ℝ := fun r => ∑ i, a i * (r i).val
  refine (Set.finite_range val).subset ?_
  rintro r ⟨s, rfl⟩
  exact ⟨fun i => ⟨dims s.obj i, Nat.lt_succ_of_le (s.left.dim_le i)⟩, rfl⟩

theorem largest_exists (a : I → ℝ) (M N : Diagram.{u,v,w} K I) :
    ∃ s : Shared M N, IsGreatest (massSet a M N) (mass a s.obj) := by
  obtain ⟨z,_⟩ := fitting_bound (Arrow.zero M N) (Arrow.zero N M)
  have hne : (massSet a M N).Nonempty := ⟨_, z, rfl⟩
  obtain ⟨r, ⟨s, rfl⟩, h⟩ := Set.exists_max_image _ _root_.id (massSet_finite a M N) hne
  exact ⟨s, ⟨s, rfl⟩, fun _ h' => h _ h'⟩

theorem split_cost (a : I → ℝ) (s : Shared M N) :
    cost a s.forward s.backward = mass a M + mass a N - 2 * mass a s.obj := by
  unfold cost mass
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := defect_add_matched s.forward s.backward i
  have hv := defect_add_matched s.backward s.forward i
  rw [(s.matched_eq i).1] at hu
  rw [(s.matched_eq i).2] at hv
  rw [← hu, ← hv, Nat.cast_add, Nat.cast_add]
  ring

theorem dominates_cost {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (f : Arrow M N) (g : Arrow N M) :
    ∃ s : Shared M N, cost a s.forward s.backward ≤ cost a f g := by
  obtain ⟨s,hs⟩ := regularization f g
  refine ⟨s, Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)⟩
  exact add_le_add (Nat.cast_le.mpr (hs i).1) (Nat.cast_le.mpr (hs i).2)

theorem split_optimal {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (s : Shared M N)
    (hs : IsGreatest (massSet a M N) (mass a s.obj)) :
    IsLeast (costSet a M N) (cost a s.forward s.backward) := by
  refine ⟨⟨s.forward, s.backward, rfl⟩, ?_⟩
  rintro _ ⟨f, g, rfl⟩
  obtain ⟨t, ht⟩ := dominates_cost ha f g
  refine le_trans ?_ ht
  rw [split_cost, split_cost]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hs.2 ⟨t, rfl⟩) (by norm_num)) _

/-- The common-rank formula, including relative volumes that may be zero.
The optimum is attained by the maps of a simultaneous split summand. -/
theorem attained_formula (M N : Diagram.{u,v,w} K I) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ s : Shared M N, mass a s.obj = commonMass a M N ∧
      cost a s.forward s.backward = lossZero a M N ∧
      lossZero a M N = mass a M + mass a N - 2 * commonMass a M N := by
  obtain ⟨s, hs⟩ := largest_exists a M N
  have hc := split_optimal ha s hs
  have he : mass a s.obj = commonMass a M N := hs.csSup_eq.symm
  have hl : cost a s.forward s.backward = lossZero a M N := hc.csInf_eq.symm
  exact ⟨s, he, hl, by rw [← he, ← hl, split_cost]⟩

theorem common_mass_formula (M N : Diagram.{u,v,w} K I) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    lossZero a M N = mass a M + mass a N - 2 * commonMass a M N := by
  obtain ⟨s,_,_,h⟩ := attained_formula M N ha
  exact h

end Weighted

/-! ## A weight-independent common direct summand

The rest of the file proves that a single shared diagram suffices for all
the optimizations above. We construct it by splitting off one smallest
nonzero shared summand at a time, with a cancellation argument. -/

variable {A B C D : Diagram.{u,v,w} K I}

def Arrow.sub (f g : Arrow M N) : Arrow M N where
  app i := f.app i - g.app i
  nat h x := by simp only [LinearMap.sub_apply, f.nat h, g.nat h, map_sub]

@[simp] theorem Arrow.sub_apply (f g : Arrow M N) (i : I) (x : M.obj i) :
    (f.sub g).app i x = f.app i x - g.app i x := rfl

@[simp] theorem Arrow.id_apply (M : Diagram.{u,v,w} K I) (i : I) (x : M.obj i) :
    (Arrow.id M).app i x = x := rfl

def Split.refl (M : Diagram.{u,v,w} K I) : Split M M :=
  ⟨Arrow.id M, Arrow.id M, fun _ _ => rfl⟩

def Split.trans (s : Split A M) (t : Split M N) : Split A N where
  inc := t.inc.comp s.inc
  ret := s.ret.comp t.ret
  retract i x := by simp only [Arrow.comp_apply,t.retract,s.retract]

def Split.complement (s : Split A M) : Diagram.{u,v,w} K I where
  obj i := LinearMap.ker (s.ret.app i)
  arr {i j} h := (M.arr h).restrict (p := LinearMap.ker (s.ret.app i))
    (q := LinearMap.ker (s.ret.app j)) (by
      intro y hy
      exact LinearMap.mem_ker.mpr (by rw [s.ret.nat h, LinearMap.mem_ker.mp hy, map_zero]))
  refl i x := Subtype.ext (M.refl i x.1)
  trans h l x := Subtype.ext (M.trans h l x.1)

def Split.incl (s : Split A M) : Arrow s.complement M where
  app i := (LinearMap.ker (s.ret.app i)).subtype
  nat _ _ := rfl

def Split.proj (s : Split A M) : Arrow M s.complement where
  app i := LinearMap.codRestrict (LinearMap.ker (s.ret.app i))
      ((LinearMap.id : M.obj i →ₗ[K] M.obj i) - (s.inc.app i).comp (s.ret.app i)) (by
      intro x
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        map_sub, s.retract, sub_self])
  nat {i j} h x := by
    apply Subtype.ext
    change M.arr h x - s.inc.app j (s.ret.app j (M.arr h x)) =
      M.arr h (x - s.inc.app i (s.ret.app i x))
    rw [map_sub, s.ret.nat h, s.inc.nat h]

theorem Split.incl_proj (s : Split A M) (i : I) (x : M.obj i) :
    s.incl.app i (s.proj.app i x) = x - s.inc.app i (s.ret.app i x) := rfl

@[simp] theorem Split.ret_incl (s : Split A M) (i : I) (x : s.complement.obj i) :
    s.ret.app i (s.incl.app i x) = 0 := LinearMap.mem_ker.mp x.property

@[simp] theorem Split.proj_inc (s : Split A M) (i : I) (x : A.obj i) :
    s.proj.app i (s.inc.app i x) = 0 := by
  apply Subtype.ext
  change s.inc.app i x - s.inc.app i (s.ret.app i (s.inc.app i x)) = 0
  rw [s.retract, sub_self]

@[simp] theorem Split.proj_incl (s : Split A M) (i : I) (x : s.complement.obj i) :
    s.proj.app i (s.incl.app i x) = x := by
  apply Subtype.ext
  change s.incl.app i x - s.inc.app i (s.ret.app i (s.incl.app i x)) = s.incl.app i x
  rw [s.ret_incl, map_zero, sub_zero]

def Split.remaining (s : Split A M) : Split s.complement M :=
  ⟨s.incl,s.proj,s.proj_incl⟩

theorem Split.dim_add (s : Split A M) (i : I) :
    dims A i + dims s.complement i = dims M i := by
  have h := Submodule.finrank_add_eq_of_isCompl (s.isCompl i)
  rw [LinearMap.finrank_range_of_inj (s.inj i)] at h
  exact h

def Diagram.prod (M N : Diagram.{u,v,w} K I) : Diagram.{u,v,w} K I where
  obj i := M.obj i × N.obj i
  arr h := (M.arr h).prodMap (N.arr h)
  refl i x := Prod.ext (M.refl i x.1) (N.refl i x.2)
  trans h l x := Prod.ext (M.trans h l x.1) (N.trans h l x.2)

theorem Diagram.dim_prod (A B : Diagram.{u,v,w} K I) (i : I) :
    dims (A.prod B) i = dims A i + dims B i := Module.finrank_prod

def Arrow.pair (f : Arrow M A) (g : Arrow M B) : Arrow M (A.prod B) where
  app i := (f.app i).prod (g.app i)
  nat h x := Prod.ext (f.nat h x) (g.nat h x)

def Arrow.sumFrom (f : Arrow A M) (g : Arrow B M) : Arrow (A.prod B) M where
  app i := (f.app i).coprod (g.app i)
  nat {i j} h x := by
    change f.app j (A.arr h x.1) + g.app j (B.arr h x.2) =
      M.arr h (f.app i x.1 + g.app i x.2)
    rw [f.nat h,g.nat h,map_add]

def Split.intoRight (A B : Diagram.{u,v,w} K I) : Split B (A.prod B) where
  inc := ⟨fun i => LinearMap.inr K (A.obj i) (B.obj i),
    fun h _ => Prod.ext (map_zero (A.arr h)).symm rfl⟩
  ret := ⟨fun i => LinearMap.snd K (A.obj i) (B.obj i), fun _ _ => rfl⟩
  retract _ _ := rfl

/-- Reassemble a split inclusion and another summand in its complement. -/
def Split.assemble (s : Split A M) (t : Split B s.complement) : Split (A.prod B) M where
  inc := s.inc.sumFrom (s.incl.comp t.inc)
  ret := s.ret.pair (t.ret.comp s.proj)
  retract i x := by
    change (s.ret.app i (s.inc.app i x.1 + s.incl.app i (t.inc.app i x.2)),
      t.ret.app i (s.proj.app i (s.inc.app i x.1 + s.incl.app i (t.inc.app i x.2)))) = x
    rw [map_add, s.retract, s.ret_incl, add_zero, map_add, s.proj_inc, zero_add, s.proj_incl,
      t.retract]
    rfl

/-- An embedding of the complement gives an embedding of the whole
diagram after adjoining the first factor. -/
def Split.reassemble (s : Split A M) (t : Split s.complement B) : Split M (A.prod B) where
  inc := s.ret.pair (t.inc.comp s.proj)
  ret := s.inc.sumFrom (s.incl.comp t.ret)
  retract i x := by
    change s.inc.app i (s.ret.app i x) + s.incl.app i (t.ret.app i
      (t.inc.app i (s.proj.app i x))) = x
    rw [t.retract,s.incl_proj]
    abel

section Finite

variable [Fintype I]

def size (M : Diagram.{u,v,w} K I) : ℕ := ∑ i, dims M i

theorem Split.size_add (s : Split A M) : size A + size s.complement = size M := by
  unfold size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => s.dim_add i

theorem Split.size_le (s : Split A M) : size A ≤ size M := by
  rw [← s.size_add]
  exact Nat.le_add_right _ _

theorem dim_le_size (A : Diagram.{u,v,w} K I) (i : I) : dims A i ≤ size A :=
  Finset.single_le_sum (f := dims A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem zero_fibres (A : Diagram.{u,v,w} K I) (h : size A = 0) (i : I) :
    Subsingleton (A.obj i) :=
  (Module.finrank_eq_zero_iff_of_free K (A.obj i)).mp
    (Nat.eq_zero_of_le_zero ((dim_le_size A i).trans h.le))

def Split.fromZero (M : Diagram.{u,v,w} K I) (h : size A = 0) : Split A M :=
  ⟨Arrow.zero A M, Arrow.zero M A, fun i _ => (zero_fibres A h i).elim _ _⟩

theorem Split.onto_eq_size (s : Split A M) (h : size M ≤ size A) (i : I) (x : M.obj i) :
    s.inc.app i (s.ret.app i x) = x := by
  have hs : size s.complement = 0 := by have := s.size_add; omega
  have hy : s.proj.app i x = 0 := (zero_fibres s.complement hs i).elim _ _
  have hv := s.incl_proj i x
  rw [hy,map_zero] at hv
  exact (sub_eq_zero.mp hv.symm).symm

theorem size_pos_of_ne {i : I} {x : A.obj i} (hx : x ≠ 0) : 0 < size A := by
  by_contra! h
  exact hx ((zero_fibres A (Nat.eq_zero_of_le_zero h) i).elim _ _)

/-- All nonzero summands are the whole module. -/
def Atom (A : Diagram.{u,v,w} K I) : Prop :=
  0 < size A ∧ ∀ (C : Diagram.{u,v,w} K I), Split C A → 0 < size C → size A ≤ size C

theorem smallest_atom (h : ∃ s : Shared M N, 0 < size s.obj) :
    ∃ s : Shared M N, Atom s.obj := by
  classical
  let p := fun n => ∃ s : Shared M N, 0 < size s.obj ∧ size s.obj = n
  have hex : ∃ n, p n := by obtain ⟨s,hs⟩ := h; exact ⟨_,s,hs,rfl⟩
  obtain ⟨s,hs,hsize⟩ := Nat.find_spec hex
  refine ⟨s,hs,?_⟩
  intro C q hc
  rw [hsize]
  exact Nat.find_min' hex ⟨⟨C,q.trans s.left,q.trans s.right⟩,hc,rfl⟩

theorem Split.dims_eq_size (s : Split A M) (h : size M ≤ size A) (i : I) :
    dims A i = dims M i := by
  have hs : size s.complement = 0 := by have := s.size_add; omega
  have hu := dim_le_size s.complement i
  have hv := s.dim_add i
  omega

/-- A single nonzero fixed vector on any fibre of a smallest summand
forces the whole endomorphism to be invertible. -/
theorem Atom.detect (ha : Atom A) (t : Arrow A A)
    {i : I} {x : A.obj i} (hx : x ≠ 0) (he : t.app i x = x) :
    ∀ j, Function.Injective (t.app j) := by
  obtain ⟨n,hn⟩ := t.fitting
  let r := t.pow (n+1)
  obtain ⟨⟨s⟩,_⟩ := Arrow.image_shared (t.pow n) t r (fun i x => (t.pow_succ n i x).symm)
    (fun j => (hn j).disjoint)
  have pos : 0 < size r.image := by
    have mem : x ∈ LinearMap.range (r.app i) :=
      LinearMap.mem_range.mpr ⟨x,t.fixed_pow i x he _⟩
    apply size_pos_of_ne (A := r.image) (i := i) (x := ⟨x,mem⟩)
    intro eq
    exact hx (congrArg Subtype.val eq)
  intro j
  have hd : finrank K (LinearMap.range (r.app j)) = finrank K (A.obj j) :=
    s.dims_eq_size (ha.2 _ s pos) j
  have hr : Function.Injective (r.app j) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hn' := LinearMap.finrank_range_add_finrank_ker (r.app j)
    omega
  intro y z h
  apply hr
  change ((t.app j : Module.End K (A.obj j)) ^ (n+1)) y =
    ((t.app j : Module.End K (A.obj j)) ^ (n+1)) z
  rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, h]

theorem Atom.dichotomy (ha : Atom A) (t : Arrow A A) :
    (∀ i, Function.Injective (t.app i)) ∨
      (∀ i, Function.Injective (((Arrow.id A).sub t).app i)) := by
  by_cases h : ∃ (i : I) (x : A.obj i), x ≠ 0 ∧ t.app i x = x
  · obtain ⟨i,x,hx,he⟩ := h
    exact Or.inl (ha.detect t hx he)
  · right
    intro i
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra h'
    exact h ⟨i,x,h',(sub_eq_zero.mp (show x - t.app i x = 0 from hx)).symm⟩

omit [Fintype I] in
/-- Promote a pointwise injective map with equal dimensions to a split
inclusion, choosing the natural inverse as its retraction. -/
theorem Arrow.split_of_dim_eq (f : Arrow M N)
    (hinj : ∀ i, Function.Injective (f.app i))
    (he : ∀ i, dims M i = dims N i) : Nonempty (Split M N) := by
  let e (i : I) : M.obj i ≃ₗ[K] N.obj i := LinearEquiv.ofBijective (f.app i)
    ⟨hinj i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (he i)).mp (hinj i)⟩
  have hn : ∀ {i j} (h : i ≤ j) (x : N.obj i),
      (e j).symm (N.arr h x) = M.arr h ((e i).symm x) := by
    intro i j h x
    apply (e j).injective
    rw [LinearEquiv.apply_symm_apply]
    change N.arr h x = f.app j (M.arr h ((e i).symm x))
    rw [f.nat h]
    exact congrArg (N.arr h) ((e i).apply_symm_apply x).symm
  exact ⟨⟨f,⟨fun i => (e i).symm.toLinearMap, fun h x => hn h x⟩,
    fun i x => (e i).symm_apply_apply x⟩⟩

omit [Fintype I] in
/-- Splitting criterion through an endomorphism invertible on the source. -/
theorem Arrow.split_of_comp (f : Arrow A D) (g : Arrow D A)
    (h : ∀ i, Function.Injective ((g.comp f).app i)) : Nonempty (Split A D) := by
  obtain ⟨r,hr,_⟩ := (g.comp f).inverse_exists h
  exact ⟨⟨f, r.comp g, hr⟩⟩

/-- Find a retraction onto one given copy of an atom which is injective
on a second copy as well. This avoids assuming cancellation of summands. -/
theorem Atom.common_ret (ha : Atom A) (s t : Split A M) :
    ∃ r : Arrow M A, (∀ i x, r.app i (t.inc.app i x) = x) ∧
      (∀ i, Function.Injective ((r.comp s.inc).app i)) := by
  by_cases hf : ∀ i, Function.Injective ((t.ret.comp s.inc).app i)
  · exact ⟨t.ret,t.retract,hf⟩
  let c := (s.ret.comp t.inc).sub (Arrow.id A)
  let z := c.comp (t.ret.comp s.inc)
  have hz : ∀ i, Function.Injective (((Arrow.id A).sub z).app i) := by
    rcases ha.dichotomy z with h|h
    · apply False.elim
      apply hf
      intro i x y hxy
      exact h i (congrArg (c.app i) hxy)
    · exact h
  let r := s.ret.sub (c.comp t.ret)
  refine ⟨r, ?_, ?_⟩
  · intro i x
    change s.ret.app i (t.inc.app i x) -
      (s.ret.app i (t.inc.app i (t.ret.app i (t.inc.app i x))) -
         t.ret.app i (t.inc.app i x)) = x
    rw [t.retract,sub_sub_cancel]
  · intro i x y hxy
    apply hz i
    change x - c.app i (t.ret.app i (s.inc.app i x)) =
      y - c.app i (t.ret.app i (s.inc.app i y))
    change s.ret.app i (s.inc.app i x) - c.app i (t.ret.app i (s.inc.app i x)) =
      s.ret.app i (s.inc.app i y) - c.app i (t.ret.app i (s.inc.app i y)) at hxy
    rwa [s.retract,s.retract] at hxy

/-- Cancellation of one indecomposable summand with two embeddings. -/
theorem Atom.cancel (ha : Atom A) (s t : Split A M) :
    Nonempty (Split t.complement s.complement) := by
  obtain ⟨r,hrt,hrs⟩ := ha.common_ret s t
  let j := t.incl.sub (t.inc.comp (r.comp t.incl))
  have hj : ∀ i x, r.app i (j.app i x) = 0 := by
    intro i x
    simp only [j, Arrow.sub_apply, Arrow.comp_apply, map_sub, hrt, sub_self]
  apply (s.proj.comp j).split_of_dim_eq
  · intro i
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    have h' := s.incl_proj i (j.app i x)
    change s.proj.app i (j.app i x) = 0 at h
    rw [h, map_zero] at h'
    have he := sub_eq_zero.mp h'.symm
    have hc : s.ret.app i (j.app i x) = 0 := by
      apply hrs i
      rw [map_zero, Arrow.comp_apply, ← he, hj]
    have hv : j.app i x = 0 := by rw [he, hc, map_zero]
    have hy := congrArg (t.proj.app i) hv
    simpa only [j,Arrow.sub_apply,Arrow.comp_apply,map_sub,map_zero,
      Split.proj_incl,Split.proj_inc,sub_zero] using hy
  · intro i
    have hs := s.dim_add i
    have ht := t.dim_add i
    omega

/-- If the distinguished atom is absent from another summand, that
summand can be split off the complement of the atom. -/
theorem Atom.avoid (ha : Atom A) (s : Split A M) (t : Split D M)
    (hab : ¬ Nonempty (Split A D)) : Nonempty (Split D s.complement) := by
  let f := t.ret.comp s.inc
  let g := s.ret.comp t.inc
  apply Arrow.split_of_comp (s.proj.comp t.inc) (t.ret.comp s.incl)
  intro i
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have hu : f.app i (g.app i x) = x := by
    simp only [Arrow.comp_apply,s.incl_proj,map_sub,t.retract] at h
    exact (sub_eq_zero.mp h).symm
  by_contra hx
  have hy : g.app i x ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    exact hx hu.symm
  have hfixed : (g.comp f).app i (g.app i x) = g.app i x := by
    rw [Arrow.comp_apply,hu]
  exact hab (f.split_of_comp g (ha.detect _ hy hfixed))

omit [Fintype I] in
theorem Split.rest (u : Split A D) (t : Split D M) :
    Nonempty (Split u.complement (u.trans t).complement) := by
  let v := (u.trans t).proj.comp (t.inc.comp u.incl)
  let w := u.proj.comp (t.ret.comp (u.trans t).incl)
  refine ⟨⟨v,w,?_⟩⟩
  intro i x
  simp only [v,w,Arrow.comp_apply, Split.incl_proj]
  simp only [Split.trans,Arrow.comp_apply,t.retract,Split.ret_incl,
    map_zero,sub_zero,Split.proj_incl]

theorem Atom.remove (ha : Atom A) (s : Split A M) (t : Split D M)
    (u : Split A D) : Nonempty (Split u.complement s.complement) := by
  obtain ⟨z⟩ := u.rest t
  obtain ⟨b⟩ := ha.cancel s (u.trans t)
  exact ⟨z.trans b⟩

/-- Universality in the summand order. Choices of the splitting maps
are not required to be canonical. -/
def Universal (s : Shared M N) : Prop :=
  ∀ b : Shared M N, Nonempty (Split b.obj s.obj)

/-- Existence of a common summand containing *every* common summand
as an abstract direct factor. This proof uses neither a chosen list
of indecomposables nor a Krull--Schmidt hypothesis. -/
theorem universal_exists (M N : Diagram.{u,v,w} K I) :
    ∃ s : Shared M N, Universal s := by
  classical
  by_cases hex : ∃ s : Shared M N, 0 < size s.obj
  · obtain ⟨a,ha⟩ := smallest_atom hex
    obtain ⟨b,hb⟩ := universal_exists a.left.complement a.right.complement
    let s : Shared M N := ⟨a.obj.prod b.obj, a.left.assemble b.left, a.right.assemble b.right⟩
    refine ⟨s, ?_⟩
    intro d
    by_cases h : Nonempty (Split a.obj d.obj)
    · obtain ⟨u⟩ := h
      obtain ⟨l⟩ := ha.remove a.left d.left u
      obtain ⟨r⟩ := ha.remove a.right d.right u
      obtain ⟨e⟩ := hb ⟨u.complement,l,r⟩
      exact ⟨u.reassemble e⟩
    · obtain ⟨l⟩ := ha.avoid a.left d.left h
      obtain ⟨r⟩ := ha.avoid a.right d.right h
      obtain ⟨e⟩ := hb ⟨d.obj,l,r⟩
      exact ⟨e.trans (Split.intoRight _ _)⟩
  · obtain ⟨z,_⟩ := fitting_bound (Arrow.zero M N) (Arrow.zero N M)
    refine ⟨z, fun d => ⟨Split.fromZero _ ?_⟩⟩
    exact Nat.eq_zero_of_not_pos (fun h => hex ⟨d,h⟩)
termination_by size M
decreasing_by
  have hsize := a.left.size_add
  have hpos := ha.1
  omega

omit [Fintype I] in
theorem Universal.dim_le {s : Shared M N} (h : Universal s) (b : Shared M N) (i : I) :
    dims b.obj i ≤ dims s.obj i := by
  obtain ⟨t⟩ := h b
  exact t.dim_le i

theorem Universal.isGreatest {s : Shared M N} (hs : Universal s)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) : IsGreatest (massSet a M N) (mass a s.obj) := by
  refine ⟨⟨s,rfl⟩,?_⟩
  rintro _ ⟨b,rfl⟩
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hs.dim_le b i)) (ha i)

/-- A single partial isomorphism minimizes each return error at each
grade simultaneously, among all natural linear comparisons. -/
theorem Universal.minimal {s : Shared M N} (hs : Universal s)
    (f : Arrow M N) (g : Arrow N M) (i : I) :
    defect s.forward s.backward i ≤ defect f g i ∧
    defect s.backward s.forward i ≤ defect g f i := by
  obtain ⟨b,hb⟩ := fitting_bound f g
  obtain ⟨hl,hr⟩ := hb i
  have hv := hs.dim_le b i
  obtain ⟨hu,hw⟩ := s.matched_eq i
  have h₁ := defect_add_matched f g i
  have h₂ := defect_add_matched g f i
  have h₃ := defect_add_matched s.forward s.backward i
  have h₄ := defect_add_matched s.backward s.forward i
  omega

/-- Any two universal summands are isomorphic as diagrams. -/
theorem Universal.unique {s t : Shared M N} (h : Universal s) (k : Universal t) :
    ∃ (e : Arrow s.obj t.obj) (d : Arrow t.obj s.obj),
      (∀ i x, d.app i (e.app i x) = x) ∧
      (∀ i x, e.app i (d.app i x) = x) := by
  obtain ⟨e⟩ := k s
  obtain ⟨r⟩ := h t
  exact ⟨e.inc,e.ret,e.retract,e.onto_eq_size r.size_le⟩

/-- A weight-independent version of the common-summand formula. -/
theorem simultaneous_formula (M N : Diagram.{u,v,w} K I) :
    ∃ s : Shared M N, Universal s ∧
      (∀ f : Arrow M N, ∀ g : Arrow N M, ∀ i,
        defect s.forward s.backward i ≤ defect f g i ∧
        defect s.backward s.forward i ≤ defect g f i) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
        mass a s.obj = commonMass a M N ∧
        cost a s.forward s.backward = lossZero a M N ∧
        lossZero a M N = mass a M + mass a N - 2 * mass a s.obj := by
  obtain ⟨s,hs⟩ := universal_exists M N
  refine ⟨s,hs,hs.minimal,?_⟩
  intro a ha
  have hmass := hs.isGreatest ha
  have hcost := split_optimal ha s hmass
  have hl : cost a s.forward s.backward = lossZero a M N := hcost.csInf_eq.symm
  exact ⟨hmass.csSup_eq.symm,hl, by rw [← hl,split_cost]⟩

end Finite

/-! ## Arbitrary pullbacks from a finite grid

The parameter preorder itself need not be finite. All natural maps between
the pullbacks are included, not just ones marked as cellwise constant. -/

universe z
variable {P : Type z} [Preorder P]

/-- A grid indexed by a preorder, with a chosen ordered representative in
each cell and a common upper bound inside that cell for any point and its
representative. Includes ordinary rectangular half-open cells with tails. -/
structure Grid (P : Type z) (I : Type v) [Preorder P] [Preorder I] where
  cell : P → I
  mono : Monotone cell
  rep : I → P
  ordered : Monotone rep
  retract : ∀ i, cell (rep i) = i
  together : ∀ p, ∃ q, p ≤ q ∧ rep (cell p) ≤ q ∧ cell q = cell p

def Grid.pull (G : Grid P I) (M : Diagram.{u,v,w} K I) : Diagram.{u,z,w} K P where
  obj p := M.obj (G.cell p)
  arr h := M.arr (G.mono h)
  refl p x := M.refl (G.cell p) x
  trans h l x := M.trans (G.mono h) (G.mono l) x

def Grid.lift (G : Grid P I) (f : Arrow M N) : Arrow (G.pull M) (G.pull N) where
  app p := f.app (G.cell p)
  nat h x := f.nat (G.mono h) x

def Grid.cellMap (G : Grid P I) (f : Arrow (G.pull M) (G.pull N))
    (p : P) (i : I) (h : G.cell p = i) : M.obj i →ₗ[K] N.obj i :=
  h ▸ (show M.obj (G.cell p) →ₗ[K] N.obj (G.cell p) from f.app p)

theorem Grid.cellNat (G : Grid P I) (f : Arrow (G.pull M) (G.pull N))
    {p q : P} {i j : I} (hi : G.cell p = i) (hj : G.cell q = j) (h : p ≤ q) (l : i ≤ j)
    (x : M.obj i) :
    G.cellMap f q j hj (M.arr l x) = N.arr l (G.cellMap f p i hi x) := by
  subst i j
  exact f.nat h x

theorem Grid.cellMap_eq (G : Grid P I) (f : Arrow (G.pull M) (G.pull N))
    {p q : P} {i : I} (hi : G.cell p = i) (hj : G.cell q = i) (h : p ≤ q) :
    G.cellMap f p i hi = G.cellMap f q i hj := by
  apply LinearMap.ext
  intro x
  have he := G.cellNat f hi hj h le_rfl x
  rw [M.refl,N.refl] at he
  exact he.symm

def Grid.descend (G : Grid P I) (f : Arrow (G.pull M) (G.pull N)) : Arrow M N where
  app i := G.cellMap f (G.rep i) i (G.retract i)
  nat {i j} h x := G.cellNat f (G.retract i) (G.retract j) (G.ordered h) h x

theorem Grid.lift_descend (G : Grid P I) (f : Arrow (G.pull M) (G.pull N)) :
    G.lift (G.descend f) = f := by
  have hu : ∀ p, (G.lift (G.descend f)).app p = f.app p := by
    intro p
    obtain ⟨q,hp,hr,hq⟩ := G.together p
    exact (G.cellMap_eq f (G.retract _) hq hr).trans
      (G.cellMap_eq f rfl hq hp).symm
  have ext : ∀ a b : Arrow (G.pull M) (G.pull N), a.app = b.app → a = b := by
    rintro ⟨fa, na⟩ ⟨fb, nb⟩ eq
    change fa = fb at eq
    subst fb
    rfl
  exact ext _ _ (funext hu)

def Grid.shared (G : Grid P I) (s : Shared M N) : Shared (G.pull M) (G.pull N) where
  obj := G.pull s.obj
  left := ⟨G.lift s.left.inc,G.lift s.left.ret,fun _ x => s.left.retract _ x⟩
  right := ⟨G.lift s.right.inc,G.lift s.right.ret,fun _ x => s.right.retract _ x⟩

/-- The common summand from the finite grid dominates even comparisons
chosen directly over the full (possibly uncountable) parameter set. -/
theorem Grid.minimal [Fintype I] (G : Grid P I)
    {s : Shared M N} (hs : Universal s) (f : Arrow (G.pull M) (G.pull N))
    (g : Arrow (G.pull N) (G.pull M)) (p : P) :
    defect (G.shared s).forward (G.shared s).backward p ≤ defect f g p ∧
    defect (G.shared s).backward (G.shared s).forward p ≤ defect g f p := by
  have hf := G.lift_descend f
  have hg := G.lift_descend g
  rw [← hf, ← hg]
  exact hs.minimal (G.descend f) (G.descend g) (G.cell p)

/-- An arbitrary shared retract over the large preorder cannot have a
larger dimension at even one point. It need not be supplied in grid form. -/
theorem Grid.largest_dims [Fintype I] (G : Grid P I)
    {s : Shared M N} (hs : Universal s) (t : Shared (G.pull M) (G.pull N)) (p : P) :
    dims t.obj p ≤ dims (G.pull s.obj) p := by
  have hu := (G.minimal hs t.forward t.backward p).1
  have ha := defect_add_matched (G.shared s).forward (G.shared s).backward p
  have hb := defect_add_matched t.forward t.backward p
  rw [((G.shared s).matched_eq p).1] at ha
  rw [(t.matched_eq p).1] at hb
  change dims t.obj p ≤ dims (G.shared s).obj p
  omega

/-! ## The integrated zero-delay statement

The measure need not be discrete. In the continuous application take
Lebesgue volume on the whole product of real lines. Infinite cell measures
are allowed when the corresponding fibres vanish. -/

open MeasureTheory
open scoped ENNReal

variable [MeasurableSpace P]

def Grid.region (G : Grid P I) (i : I) : Set P := {p | G.cell p = i}

/-- Measurability is required of the cells, not the chosen coordinates
or the maps of the input representation. -/
def Grid.meas (G : Grid P I) : Prop := ∀ i, MeasurableSet (G.region i)

def intMass (μ : Measure P) (U : Diagram.{u,z,w} K P) : ℝ≥0∞ :=
  ∫⁻ p, (dims U p : ℝ≥0∞) ∂μ

def intCost (μ : Measure P) {U V : Diagram.{u,z,w} K P}
    (f : Arrow U V) (g : Arrow V U) : ℝ≥0∞ :=
  ∫⁻ p, ((defect f g p : ℝ≥0∞) + defect g f p) ∂μ

def intLoss (μ : Measure P) (U V : Diagram.{u,z,w} K P) : ℝ≥0∞ :=
  ⨅ (f : Arrow U V) (g : Arrow V U), intCost μ f g

def intCommon (μ : Measure P) (U V : Diagram.{u,z,w} K P) : ℝ≥0∞ :=
  ⨆ t : Shared U V, intMass μ t.obj

theorem Grid.int_min [Fintype I] (G : Grid P I) (μ : Measure P)
    {s : Shared M N} (hs : Universal s) :
    intLoss μ (G.pull M) (G.pull N) = intCost μ (G.shared s).forward (G.shared s).backward := by
  apply le_antisymm
  · exact iInf_le_of_le (G.shared s).forward (iInf_le_of_le (G.shared s).backward le_rfl)
  · apply le_iInf
    intro f
    apply le_iInf
    intro g
    refine lintegral_mono fun p => ?_
    obtain ⟨h,k⟩ := G.minimal hs f g p
    exact add_le_add (Nat.cast_le.mpr h) (Nat.cast_le.mpr k)

theorem Grid.int_max [Fintype I] (G : Grid P I) (μ : Measure P)
    {s : Shared M N} (hs : Universal s) :
    intCommon μ (G.pull M) (G.pull N) = intMass μ (G.pull s.obj) := by
  apply le_antisymm
  · refine iSup_le fun t => lintegral_mono fun p => ?_
    exact Nat.cast_le.mpr (G.largest_dims hs t p)
  · exact le_iSup_of_le (G.shared s) le_rfl

theorem Grid.gridSum [Fintype I] (G : Grid P I) (h : G.meas)
    (μ : Measure P) (a : I → ℝ≥0∞) :
    (∫⁻ p, a (G.cell p) ∂μ) = ∑ i, a i * μ (G.region i) := by
  classical
  let F (i : I) := (G.region i).indicator (fun _ => a i)
  have hF (i : I) : Measurable (F i) := measurable_const.indicator (h i)
  have he : (fun p => a (G.cell p)) = (fun p => ∑ i, F i p) := by
    funext p
    rw [Finset.sum_eq_single (G.cell p)]
    · exact (Set.indicator_of_mem (show p ∈ G.region (G.cell p) from rfl) (fun _ => a (G.cell p))).symm
    · intro i _ hne
      exact Set.indicator_of_notMem (show p ∉ G.region i from Ne.symm hne) (fun _ => a i)
    · simp
  rw [he, lintegral_finsetSum _ (fun i _ => hF i)]
  exact Finset.sum_congr rfl fun i _ => lintegral_indicator_const (h i) _

theorem Grid.mass_sum [Fintype I] (G : Grid P I) (h : G.meas)
    (μ : Measure P) (M : Diagram.{u,v,w} K I) :
    intMass μ (G.pull M) = ∑ i, (dims M i : ℝ≥0∞) * μ (G.region i) :=
  G.gridSum h μ (fun i => (dims M i : ℝ≥0∞))

theorem Grid.cost_sum [Fintype I] (G : Grid P I) (h : G.meas)
    (μ : Measure P) (f : Arrow M N) (g : Arrow N M) :
    intCost μ (G.lift f) (G.lift g) =
      ∑ i, ((defect f g i : ℝ≥0∞) + defect g f i) * μ (G.region i) :=
  G.gridSum h μ (fun i => ((defect f g i : ℝ≥0∞) + defect g f i))

theorem split_count (s : Shared M N) (i : I) :
    defect s.forward s.backward i + defect s.backward s.forward i + 2 * dims s.obj i =
    dims M i + dims N i := by
  have hl := defect_add_matched s.forward s.backward i
  have hr := defect_add_matched s.backward s.forward i
  rw [(s.matched_eq i).1] at hl
  rw [(s.matched_eq i).2] at hr
  omega

/-- Integrated identity with no finiteness condition on cell measures.
This additive form avoids subtraction of infinite quantities. -/
theorem Grid.additive [Fintype I] (G : Grid P I) (h : G.meas)
    (μ : Measure P) (M N : Diagram.{u,v,w} K I) :
    intLoss μ (G.pull M) (G.pull N) + 2 * intCommon μ (G.pull M) (G.pull N) =
      intMass μ (G.pull M) + intMass μ (G.pull N) := by
  obtain ⟨s,hs⟩ := universal_exists M N
  rw [G.int_min μ hs, G.int_max μ hs]
  change intCost μ (G.lift s.forward) (G.lift s.backward) + 2 * _ = _
  rw [G.cost_sum h, G.mass_sum h, G.mass_sum h, G.mass_sum h, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← add_mul, ← add_mul]
  exact congrArg (fun r : ℝ≥0∞ => r * μ (G.region i))
    (by exact_mod_cast split_count s i)

/-- As a direct difference when the mass of either endpoint is finite. -/
theorem Grid.integrated_formula [Fintype I] (G : Grid P I) (h : G.meas)
    (μ : Measure P) (M N : Diagram.{u,v,w} K I)
    (hm : intMass μ (G.pull M) ≠ ∞ ∨ intMass μ (G.pull N) ≠ ∞) :
    intLoss μ (G.pull M) (G.pull N) =
      intMass μ (G.pull M) + intMass μ (G.pull N) -
        2 * intCommon μ (G.pull M) (G.pull N) := by
  have hs : intCommon μ (G.pull M) (G.pull N) ≠ ∞ := by
    obtain ⟨s,hs⟩ := universal_exists M N
    rw [G.int_max μ hs]
    rcases hm with hm | hm
    · apply ne_top_of_le_ne_top hm
      exact lintegral_mono fun p => Nat.cast_le.mpr (s.left.dim_le (G.cell p))
    · apply ne_top_of_le_ne_top hm
      exact lintegral_mono fun p => Nat.cast_le.mpr (s.right.dim_le (G.cell p))
  rw [← G.additive h]
  exact (ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top (by simp) hs)).symm

/-! ## Rectangular step diagrams on the real parameter space -/

namespace Rect

abbrev Point (d : ℕ) := Fin d → ℝ

/-- An interval on one axis is encoded by the set of cuts
already passed, counting equality at a cut as having passed it. -/
def seen (S : Finset ℝ) (x : ℝ) : Set (↥S) := {a | a.val ≤ x}

abbrev Slot (S : Finset ℝ) := ↥(Set.range (seen S))

def slot (S : Finset ℝ) := Set.rangeFactorization (seen S)

def sample (S : Finset ℝ) : Slot S → ℝ :=
  Function.surjInv (Set.rangeFactorization_surjective (f := seen S))

theorem slot_sample (S : Finset ℝ) (i : Slot S) : slot S (sample S i) = i :=
  Function.rightInverse_surjInv (Set.rangeFactorization_surjective (f := seen S)) i

theorem slot_mono (S : Finset ℝ) : Monotone (slot S) := by
  intro x y h
  change seen S x ⊆ seen S y
  intro t ht
  exact le_trans (show t.val ≤ x from ht) h

theorem sample_mono (S : Finset ℝ) : Monotone (sample S) := by
  intro i j h
  by_contra! bad
  have h' := slot_mono S bad.le
  rw [slot_sample,slot_sample] at h'
  exact bad.ne (congrArg (sample S) (le_antisymm h' h))

variable {d : ℕ}

/-- All nonempty rectangular cells, including all unbounded tails. -/
abbrev Cells (cuts : Fin d → Finset ℝ) := ∀ j, Slot (cuts j)

theorem cells_finite (cuts : Fin d → Finset ℝ) : Finite (Cells cuts) := by
  classical
  unfold Cells
  apply Pi.finite

def grid (cuts : Fin d → Finset ℝ) : Grid (Point d) (Cells cuts) where
  cell p := fun j => slot (cuts j) (p j)
  mono _ _ h j := slot_mono (cuts j) (h j)
  rep i := fun j => sample (cuts j) (i j)
  ordered _ _ h j := sample_mono (cuts j) (h j)
  retract i := funext fun j => slot_sample (cuts j) (i j)
  together p := by
    let r := fun j => sample (cuts j) (slot (cuts j) (p j))
    refine ⟨p ⊔ r,le_sup_left,le_sup_right,?_⟩
    funext j
    change slot (cuts j) (max (p j) (r j)) = slot (cuts j) (p j)
    rcases le_total (r j) (p j) with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      exact slot_sample _ _

theorem measurable_cell (cuts : Fin d → Finset ℝ) : (grid cuts).meas := by
  intro i
  let T (j : Fin d) (a : ↥(cuts j)) : Set (Point d) :=
    {p | a.val ≤ p j ↔ a ∈ (i j).val}
  have ht (j : Fin d) (a : ↥(cuts j)) : MeasurableSet (T j a) := by
    have hu : MeasurableSet {p : Point d | a.val ≤ p j} :=
      measurableSet_le measurable_const (measurable_pi_apply j)
    by_cases h : a ∈ (i j).val
    · simpa [T,h] using hu
    · have he : T j a = {p : Point d | a.val ≤ p j}ᶜ := by
        ext p
        simp only [T,Set.mem_setOf_eq,Set.mem_compl_iff,h,iff_false]
      rw [he]
      exact hu.compl
  have he : (grid cuts).region i = ⋂ j, ⋂ a, T j a := by
    ext p
    simp only [Grid.region,Set.mem_setOf_eq, Set.mem_iInter, T]
    constructor
    · intro hx j a
      have hz := congrFun hx j
      exact Set.ext_iff.mp (congrArg Subtype.val hz) a
    · intro hx
      funext j
      exact Subtype.ext (Set.ext (hx j))
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter (ht j)

def extend (cuts : Fin d → Finset ℝ) (M : Diagram.{u,0,w} K (Cells cuts)) :=
  (grid cuts).pull M

/-- The module vanishes off a closed bounded box. -/
def Supported (X : Diagram.{u,0,w} K (Point d)) : Prop :=
  ∃ a b : Point d, ∀ p, p ∉ Set.Icc a b → dims X p = 0

theorem finite_mass (cuts : Fin d → Finset ℝ) {M : Diagram.{u,0,w} K (Cells cuts)}
    (hM : Supported (extend cuts M)) : intMass volume (extend cuts M) ≠ ∞ := by
  letI : Finite (Cells cuts) := cells_finite cuts
  letI : Fintype (Cells cuts) := Fintype.ofFinite _
  obtain ⟨a,b,h⟩ := hM
  unfold extend
  rw [(grid cuts).mass_sum (measurable_cell cuts), ENNReal.sum_ne_top]
  intro i _
  by_cases hi : dims M i = 0
  · simp [hi]
  have hsub : (grid cuts).region i ⊆ Set.Icc a b := by
    intro p hp
    by_contra hpc
    have hx : dims M ((grid cuts).cell p) = 0 := h p hpc
    exact hi (by rwa [show (grid cuts).cell p = i from hp] at hx)
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ne_of_lt ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top))

/-- The integral formula at zero over the real plane or higher-dimensional
real parameter spaces, using actual natural maps at *all* real grades.
Only one endpoint needs bounded support. -/
theorem real_grid_formula (cuts : Fin d → Finset ℝ) (M N : Diagram.{u,0,w} K (Cells cuts))
    (h : Supported (extend cuts M) ∨ Supported (extend cuts N)) :
    intLoss volume (extend cuts M) (extend cuts N) =
       intMass volume (extend cuts M) + intMass volume (extend cuts N) -
       2 * intCommon volume (extend cuts M) (extend cuts N) := by
  letI : Finite (Cells cuts) := cells_finite cuts
  letI : Fintype (Cells cuts) := Fintype.ofFinite _
  exact (grid cuts).integrated_formula (measurable_cell cuts) volume M N
    (h.imp (finite_mass cuts) (finite_mass cuts))

/-- A single summand realizes both extrema on the entire real parameter space. -/
theorem real_grid_attainment (cuts : Fin d → Finset ℝ) (M N : Diagram.{u,0,w} K (Cells cuts)) :
    ∃ s : Shared M N, Universal s ∧
      intLoss volume (extend cuts M) (extend cuts N) =
        intCost volume ((grid cuts).lift s.forward) ((grid cuts).lift s.backward) ∧
      intCommon volume (extend cuts M) (extend cuts N) = intMass volume (extend cuts s.obj) := by
  letI : Finite (Cells cuts) := cells_finite cuts
  letI : Fintype (Cells cuts) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := universal_exists M N
  exact ⟨s,hs,(grid cuts).int_min volume hs,(grid cuts).int_max volume hs⟩

end Rect

/-! ## Reading the universal object from any indecomposable decompositions -/

section Multiplicity

variable [Fintype I]

/-- Isomorphism as an honest pair of natural arrows. -/
def Iso (A B : Diagram.{u,v,w} K I) : Prop :=
  ∃ (e : Arrow A B) (r : Arrow B A), (∀ i x, r.app i (e.app i x) = x) ∧
    (∀ i y, e.app i (r.app i y) = y)

theorem Atom.split_iff_iso (a : Atom A) (b : Atom B) :
    Nonempty (Split A B) ↔ Iso A B := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.inc, s.ret, s.retract, s.onto_eq_size (b.2 _ s a.1)⟩
  · rintro ⟨e,r,h,_⟩
    exact ⟨⟨e,r,h⟩⟩

omit [Fintype I] in
theorem Iso.symm (h : Iso A B) : Iso B A := by
  obtain ⟨e,r,u,v⟩ := h
  exact ⟨r,e,v,u⟩

def Split.leftProd (A B : Diagram.{u,v,w} K I) : Split A (A.prod B) where
  inc := ⟨fun i => LinearMap.inl K (A.obj i) (B.obj i),
    fun h _ => Prod.ext rfl (map_zero (B.arr h)).symm⟩
  ret := ⟨fun i => LinearMap.fst K (A.obj i) (B.obj i), fun _ _ => rfl⟩
  retract _ _ := rfl

omit [Fintype I] in
theorem Split.complement_left (A B : Diagram.{u,v,w} K I) :
    Nonempty (Split (Split.leftProd A B).complement B) ∧
    Nonempty (Split B (Split.leftProd A B).complement) := by
  let l := Split.leftProd A B
  let r := Split.intoRight A B
  let j := r.ret.comp l.incl
  let k := l.proj.comp r.inc
  have hv : ∀ i (x : B.obj i), j.app i (k.app i x) = x := by
    intro i x
    change r.ret.app i (l.incl.app i (l.proj.app i (r.inc.app i x))) = x
    rw [l.incl_proj]
    have hz : l.ret.app i (r.inc.app i x) = 0 := rfl
    rw [hz,map_zero,sub_zero,r.retract]
  have hu : ∀ i (x : l.complement.obj i), k.app i (j.app i x) = x := by
    intro i x
    change l.proj.app i (r.inc.app i (r.ret.app i (l.incl.app i x))) = x
    have he : r.inc.app i (r.ret.app i (l.incl.app i x)) = l.incl.app i x := by
      apply Prod.ext
      · exact (l.ret_incl i x).symm
      · rfl
    rw [he,l.proj_incl]
  exact ⟨⟨⟨j,k,hu⟩⟩,⟨⟨k,j,hv⟩⟩⟩

def Split.prod (s : Split A B) (t : Split C D) : Split (A.prod C) (B.prod D) where
  inc := ⟨fun i => (s.inc.app i).prodMap (t.inc.app i),
    fun h x => Prod.ext (s.inc.nat h x.1) (t.inc.nat h x.2)⟩
  ret := ⟨fun i => (s.ret.app i).prodMap (t.ret.app i),
    fun h x => Prod.ext (s.ret.nat h x.1) (t.ret.nat h x.2)⟩
  retract i x := Prod.ext (s.retract i x.1) (t.retract i x.2)

/-- The n-fold product, equivalently finite direct sum. -/
def copies (A : Diagram.{u,v,w} K I) : ℕ → Diagram.{u,v,w} K I
  | 0 => (Split.refl A).complement
  | n+1 => A.prod (copies A n)

theorem copies_zero_size (A : Diagram.{u,v,w} K I) : size (copies A 0) = 0 := by
  change size (Split.refl A).complement = 0
  have := (Split.refl A).size_add
  omega

theorem copies_mono (s : Split A B) (n : ℕ) :
    Nonempty (Split (copies A n) (copies B n)) := by
  induction n with
  | zero => exact ⟨Split.fromZero _ (copies_zero_size A)⟩
  | succ n ih =>
    obtain ⟨t⟩ := ih
    exact ⟨s.prod t⟩

/-- The remaining multiplicity drops by exactly one on splitting off
one copy of an indecomposable summand. -/
theorem copies_step (a : Atom A) (s : Split A M) (n : ℕ) :
    Nonempty (Split (copies A (n+1)) M) ↔
      Nonempty (Split (copies A n) s.complement) := by
  constructor
  · rintro ⟨t⟩
    obtain ⟨u⟩ := a.remove s t (Split.leftProd A (copies A n))
    obtain ⟨v⟩ := (Split.complement_left A (copies A n)).2
    exact ⟨v.trans u⟩
  · rintro ⟨t⟩
    exact ⟨s.assemble t⟩

theorem copies_no_other (a : Atom A) (b : Atom B) (hne : ¬ Iso A B) (n : ℕ) :
    ¬ Nonempty (Split B (copies A n)) := by
  induction n with
  | zero =>
    rintro ⟨s⟩
    have hs := s.size_le
    rw [copies_zero_size] at hs
    exact (not_lt_of_ge hs) b.1
  | succ n ih =>
    rintro ⟨s⟩
    obtain ⟨u⟩ := a.avoid (Split.leftProd A (copies A n)) s
      (fun h => hne ((a.split_iff_iso b).mp h))
    obtain ⟨v⟩ := (Split.complement_left A (copies A n)).1
    exact ih ⟨u.trans v⟩

theorem copies_other (a : Atom A) (b : Atom B) (s : Split B M) (hne : ¬ Iso A B) (n : ℕ) :
    Nonempty (Split (copies A n) M) ↔
      Nonempty (Split (copies A n) s.complement) := by
  constructor
  · rintro ⟨t⟩
    exact b.avoid s t (copies_no_other a b hne n)
  · rintro ⟨t⟩
    exact ⟨t.trans s.remaining⟩

/-- A finite list of indecomposable summands, each split off
from what remains after all preceding choices. -/
inductive Decomp : Diagram.{u,v,w} K I → List (Diagram.{u,v,w} K I) → Prop
  | nil {M : Diagram.{u,v,w} K I} (h : size M = 0) : Decomp M []
  | cons {M A : Diagram.{u,v,w} K I} {l : List (Diagram.{u,v,w} K I)}
      (a : Atom A) (s : Split A M) (t : Decomp s.complement l) : Decomp M (A :: l)

theorem decomp_exists (M : Diagram.{u,v,w} K I) :
    ∃ l, Decomp M l := by
  by_cases h : size M = 0
  · exact ⟨[], Decomp.nil h⟩
  have he : ∃ s : Shared M M, 0 < size s.obj :=
    ⟨⟨M, Split.refl M,Split.refl M⟩,Nat.pos_of_ne_zero h⟩
  obtain ⟨a,ha⟩ := smallest_atom he
  obtain ⟨l,hl⟩ := decomp_exists a.left.complement
  exact ⟨a.obj :: l, Decomp.cons ha a.left hl⟩
termination_by size M
decreasing_by
  have hsize := a.left.size_add
  have hpos := ha.1
  omega

open scoped Classical

/-- Count occurrences up to diagram isomorphism, not literal equality
of the chosen representatives. -/
def multiplicity (A : Diagram.{u,v,w} K I) : List (Diagram.{u,v,w} K I) → ℕ
  | [] => 0
  | B :: l => if Iso A B then multiplicity A l + 1 else multiplicity A l

theorem copies_iso (h : Iso A B) (n : ℕ) (M : Diagram.{u,v,w} K I) :
    Nonempty (Split (copies A n) M) ↔ Nonempty (Split (copies B n) M) := by
  obtain ⟨f,g,hfg,hgf⟩ := h
  obtain ⟨s⟩ := copies_mono (show Split A B from ⟨f,g,hfg⟩) n
  obtain ⟨t⟩ := copies_mono (show Split B A from ⟨g,f,hgf⟩) n
  constructor
  · rintro ⟨u⟩
    exact ⟨t.trans u⟩
  · rintro ⟨u⟩
    exact ⟨s.trans u⟩

/-- Intrinsic multiplicity theorem for any chosen decomposition. -/
theorem Decomp.count_spec {l : List (Diagram.{u,v,w} K I)} (h : Decomp M l) (a : Atom A)
    (n : ℕ) : Nonempty (Split (copies A n) M) ↔ n ≤ multiplicity A l := by
  induction h generalizing n with
  | @nil M h =>
    cases n with
    | zero =>
      exact iff_of_true ⟨Split.fromZero _ (copies_zero_size A)⟩ (Nat.zero_le _)
    | succ n =>
      apply iff_of_false
      · rintro ⟨s⟩
        have hu := ((Split.leftProd A (copies A n)).trans s).size_le
        rw [h] at hu
        exact (not_lt_of_ge hu) a.1
      · exact Nat.not_succ_le_zero _
  | @cons M B l b s _ ih =>
    rw [multiplicity]
    by_cases hi : Iso A B
    · rw [if_pos hi]
      cases n with
      | zero =>
        exact iff_of_true ⟨Split.fromZero _ (copies_zero_size A)⟩ (Nat.zero_le _)
      | succ n =>
        rw [copies_iso hi (n+1) M, copies_step b s n, ← copies_iso hi n s.complement,
          ih n, Nat.succ_le_succ_iff]
    · rw [if_neg hi,copies_other a b s hi n,ih n]

/-- Every indecomposable type has the same multiplicity in all decompositions. -/
theorem Decomp.count_unique {l k : List (Diagram.{u,v,w} K I)} (h : Decomp M l)
    (g : Decomp M k) (a : Atom A) : multiplicity A l = multiplicity A k := by
  exact le_antisymm
    ((g.count_spec a _).mp ((h.count_spec a _).mpr le_rfl))
    ((h.count_spec a _).mp ((g.count_spec a _).mpr le_rfl))

/-- The universal summand contains exactly the smaller of the two
multiplicities for each isomorphism type. -/
theorem Universal.count_min {s : Shared M N} (hs : Universal s)
    {l k b : List (Diagram.{u,v,w} K I)} (hm : Decomp M l)
    (hn : Decomp N k) (hb : Decomp s.obj b) (a : Atom A) :
    multiplicity A b = min (multiplicity A l) (multiplicity A k) := by
  apply le_antisymm
  · obtain ⟨t⟩ := (hb.count_spec a (multiplicity A b)).mpr le_rfl
    exact le_min ((hm.count_spec a _).mp ⟨t.trans s.left⟩)
      ((hn.count_spec a _).mp ⟨t.trans s.right⟩)
  · refine (hb.count_spec a _).mp ?_
    obtain ⟨x⟩ := (hm.count_spec a _).mpr (min_le_left _ (multiplicity A k))
    obtain ⟨y⟩ := (hn.count_spec a _).mpr (min_le_right (multiplicity A l) _)
    exact hs ⟨_,x,y⟩

theorem Decomp.dims {l : List (Diagram.{u,v,w} K I)} (h : Decomp M l) (i : I) :
    TensorTDA.R2.CommonMass.dims M i =
      (l.map (fun X => TensorTDA.R2.CommonMass.dims X i)).sum := by
  induction h with
  | @nil M h =>
    have hu := dim_le_size M i
    simp only [List.map_nil,List.sum_nil]
    omega
  | cons _ s _ ih =>
    rw [List.map_cons,List.sum_cons,← ih,s.dim_add]

/-- A decomposition-level statement of the integrated formula on a finite
grid. The *same* list of common pieces works for every choice of weights. -/
theorem intersection_formula (M N : Diagram.{u,v,w} K I)
    {l k : List (Diagram.{u,v,w} K I)} (hm : Decomp M l) (hn : Decomp N k) :
    ∃ (s : Shared M N) (b : List (Diagram.{u,v,w} K I)),
      Decomp s.obj b ∧ (∀ A, Atom A →
        multiplicity A b = min (multiplicity A l) (multiplicity A k)) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
        cost a s.forward s.backward = lossZero a M N ∧
        lossZero a M N = mass a M + mass a N - 2 * mass a s.obj := by
  obtain ⟨s,hs,_,h⟩ := simultaneous_formula M N
  obtain ⟨b,hb⟩ := decomp_exists s.obj
  exact ⟨s,b,hb,fun _ hx => hs.count_min hm hn hb hx,fun a ha => (h a ha).2⟩

end Multiplicity

/-- The mass formula on all of real parameter space with bounded-support
step inputs, including the complete multiplicity interpretation. -/
theorem Rect.intersection_formula {d : ℕ} (cuts : Fin d → Finset ℝ)
    [Fintype (Rect.Cells cuts)] (M N : Diagram.{u,0,w} K (Rect.Cells cuts))
    (h : Rect.Supported (Rect.extend cuts M) ∨ Rect.Supported (Rect.extend cuts N)) :
    ∃ (s : Shared M N) (l k b : List (Diagram.{u,0,w} K (Rect.Cells cuts))),
      Decomp M l ∧ Decomp N k ∧ Decomp s.obj b ∧
      (∀ A, Atom A → multiplicity A b = min (multiplicity A l) (multiplicity A k)) ∧
      intLoss volume (Rect.extend cuts M) (Rect.extend cuts N) =
        intCost volume ((Rect.grid cuts).lift s.forward) ((Rect.grid cuts).lift s.backward) ∧
      intLoss volume (Rect.extend cuts M) (Rect.extend cuts N) =
        intMass volume (Rect.extend cuts M) + intMass volume (Rect.extend cuts N) -
        2 * intMass volume (Rect.extend cuts s.obj) := by
  obtain ⟨l,hl⟩ := decomp_exists M
  obtain ⟨k,hk⟩ := decomp_exists N
  obtain ⟨s,hs⟩ := universal_exists M N
  obtain ⟨b,hb⟩ := decomp_exists s.obj
  have hmax := (Rect.grid cuts).int_max volume hs
  refine ⟨s,l,k,b,hl,hk,hb,fun _ a => hs.count_min hl hk hb a,
    (Rect.grid cuts).int_min volume hs,?_⟩
  exact (Rect.real_grid_formula cuts M N h).trans
    (congrArg (fun m => intMass volume (Rect.extend cuts M) +
      intMass volume (Rect.extend cuts N) - 2 * m) hmax)

/-! ## Stability of the zero-delay expression for small positive costs -/

namespace Rect

variable {d : ℕ} {cuts : Fin d → Finset ℝ}
  {M N : Diagram.{u,0,w} K (Cells cuts)} {a : ℝ}

def idx (cuts : Fin d → Finset ℝ) (p : Point d) : Cells cuts := (grid cuts).cell p

def move (p : Point d) (a : ℝ) : Point d := fun j => p j + a

theorem move_le (p : Point d) {a : ℝ} (ha : 0 ≤ a) : p ≤ move p a :=
  fun _ => le_add_of_nonneg_right ha

theorem move_mono {p q : Point d} (h : p ≤ q) (a : ℝ) : move p a ≤ move q a :=
  fun j => add_le_add_left (h j) _

theorem idx_mono (cuts : Fin d → Finset ℝ) : Monotone (idx cuts) := (grid cuts).mono

structure Shifted (X Y : Diagram.{u,0,w} K (Cells cuts)) (a : ℝ) where
  app : ∀ p : Point d, X.obj (idx cuts p) →ₗ[K] Y.obj (idx cuts (move p a))
  nat : ∀ {p q : Point d} (h : p ≤ q) (x : X.obj (idx cuts p)),
    app q (X.arr (idx_mono cuts h) x) =
      Y.arr (idx_mono cuts (move_mono h a)) (app p x)

def Shifted.cast (f : Shifted M N a) (p : Point d) (i : Cells cuts)
    (u : idx cuts p = i) (v : idx cuts (move p a) = i) : M.obj i →ₗ[K] N.obj i :=
  ((N.arr v.le).comp (f.app p)).comp (M.arr u.ge)

theorem Shifted.cast_nat (f : Shifted M N a) {p q : Point d} {i j : Cells cuts}
    (u : idx cuts p = i) (v : idx cuts (move p a) = i)
    (z : idx cuts q = j) (r : idx cuts (move q a) = j)
    (h : p ≤ q) (l : i ≤ j) (x : M.obj i) :
    f.cast q j z r (M.arr l x) = N.arr l (f.cast p i u v x) := by
  simp only [Shifted.cast,LinearMap.comp_apply]
  rw [show M.arr z.ge (M.arr l x) =
      M.arr (idx_mono cuts h) (M.arr u.ge x) from
      (M.trans _ _ _).trans (M.trans _ _ _).symm, f.nat h]
  exact (N.trans _ _ _).trans (N.trans _ _ _).symm

theorem Shifted.cast_eq (f : Shifted M N a) {p q : Point d} {i : Cells cuts}
    (u : idx cuts p = i) (v : idx cuts (move p a) = i)
    (z : idx cuts q = i) (r : idx cuts (move q a) = i) :
    f.cast p i u v = f.cast q i z r := by
  have hl : idx cuts (p ⊔ q) = i := by
    funext j
    rcases le_total (p j) (q j) with e|e
    · change slot _ (max _ _) = _
      rw [max_eq_right e]
      exact congrFun z j
    · change slot _ (max _ _) = _
      rw [max_eq_left e]
      exact congrFun u j
  have hr : idx cuts (move (p ⊔ q) a) = i := by
    funext j
    rcases le_total (p j) (q j) with e|e
    · change slot _ (max _ _ + a) = _
      rw [max_eq_right e]
      exact congrFun r j
    · change slot _ (max _ _ + a) = _
      rw [max_eq_left e]
      exact congrFun v j
  apply LinearMap.ext
  intro x
  have h₁ := f.cast_nat u v hl hr le_sup_left le_rfl x
  have h₂ := f.cast_nat z r hl hr le_sup_right le_rfl x
  rw [M.refl, N.refl] at h₁ h₂
  exact h₁.symm.trans h₂

def Short (cuts : Fin d → Finset ℝ) (a : ℝ) : Prop :=
  ∀ i, idx cuts (move ((grid cuts).rep i) a) = i

theorem short_exists (cuts : Fin d → Finset ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ a : ℝ, 0 ≤ a → a ≤ e → Short cuts a := by
  letI : Finite (Cells cuts) := cells_finite cuts
  have hev : ∀ᶠ t : ℝ in nhds 0, ∀ i : Cells cuts, ∀ j : Fin d, ∀ b : ↥(cuts j),
      (grid cuts).rep i j < b.val → (grid cuts).rep i j + t < b.val := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      Filter.eventually_all.mpr fun b => ?_
    by_cases h : (grid cuts).rep i j < b.val
    · filter_upwards [eventually_lt_nhds (sub_pos.mpr h)] with t ht
      intro _
      linarith
    · exact Filter.Eventually.of_forall fun _ e => (h e).elim
  obtain ⟨e,h0,he⟩ := hev.exists_gt
  refine ⟨e,h0,?_⟩
  intro a ha hle i
  have hind : idx cuts (move ((grid cuts).rep i) a) = idx cuts ((grid cuts).rep i) := by
    apply le_antisymm
    · intro j b hb
      change b.val ≤ (grid cuts).rep i j + a at hb
      change b.val ≤ (grid cuts).rep i j
      by_contra! h
      exact (not_lt_of_ge (hb.trans (by gcongr))) (he i j b h)
    · exact idx_mono cuts (move_le _ ha)
  exact hind.trans ((grid cuts).retract i)

def Shifted.read (f : Shifted M N a) (h : Short cuts a) : Arrow M N where
  app i := f.cast ((grid cuts).rep i) i ((grid cuts).retract i) (h i)
  nat l x := f.cast_nat _ _ _ _ ((grid cuts).ordered l) l x

theorem Shifted.read_at (f : Shifted M N a) (h : Short cuts a)
    (p : Point d) (i : Cells cuts) (u : idx cuts p = i) (v : idx cuts (move p a) = i) :
    (f.read h).app i = f.cast p i u v :=
  f.cast_eq ((grid cuts).retract i) (h i) u v

def err (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a) (p : Point d) :
    M.obj (idx cuts p) →ₗ[K] M.obj (idx cuts (move (move p a) a)) :=
  M.arr (idx_mono cuts ((move_le p ha).trans (move_le _ ha))) -
    (g.app (move p a)).comp (f.app p)

def rankErr (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a) (p : Point d) : ℕ :=
  finrank K (LinearMap.range (err ha f g p))

theorem rank_read_le (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a)
    (h : Short cuts a) (p : Point d)
    (hc : idx cuts (move (move p a) a) = idx cuts p) :
    defect (f.read h) (g.read h) (idx cuts p) ≤ rankErr ha f g p := by
  have hm : idx cuts (move p a) = idx cuts p :=
    le_antisymm ((idx_mono cuts (move_le _ ha)).trans hc.le) (idx_mono cuts (move_le _ ha))
  have he : returnError (f.read h) (g.read h) (idx cuts p) =
      (M.arr hc.le).comp (err ha f g p) := by
    apply LinearMap.ext
    intro x
    change x - (g.read h).app _ ((f.read h).app _ x) = M.arr hc.le (err ha f g p x)
    rw [g.read_at h (move p a) _ hm hc, f.read_at h p _ rfl hm]
    simp only [Shifted.cast, LinearMap.comp_apply,err,LinearMap.sub_apply,map_sub]
    rw [M.refl,N.trans,N.refl,M.trans,M.refl]
  unfold defect
  rw [he, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

def charge (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a) (p : Point d) : ℝ≥0∞ :=
  (rankErr ha f g p : ℝ≥0∞) + rankErr ha g f p

def errorVolume (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a) : ℝ≥0∞ :=
  ∫⁻ p, charge ha f g p

def zeroCharge (f : Arrow M N) (g : Arrow N M) (p : Point d) : ℝ≥0∞ :=
  (defect f g (idx cuts p) : ℝ≥0∞) + defect g f (idx cuts p)

theorem unshifted_cost (f : Arrow M N) (g : Arrow N M) :
    intCost volume ((grid cuts).lift f) ((grid cuts).lift g) =
      ∫⁻ p, zeroCharge f g p := rfl

/-- A possible crossing is indexed by an axis and one of its breakpoints. -/
abbrev Face (cuts : Fin d → Finset ℝ) := Σ j, ↥(cuts j)

def slab (a : ℝ) (l u : Point d) (b : Face cuts) : Set (Point d) :=
  Set.Icc (fun j => if j = b.1 then b.2.val - 2*a else l j)
          (fun j => if j = b.1 then b.2.val else u j)

def area (l u : Point d) (b : Face cuts) : ℝ≥0∞ :=
  ∏ j ∈ Finset.univ.erase b.1, ENNReal.ofReal (u j - l j)

theorem slab_volume (a : ℝ) (l u : Point d) (b : Face cuts) :
    volume (slab a l u b) = area l u b * 2 * ENNReal.ofReal a := by
  unfold slab area
  rw [Real.volume_Icc_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b.1)]
  simp only [if_true,sub_sub_cancel]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
  apply congrArg (· * (2 * ENNReal.ofReal a))
  apply Finset.prod_congr rfl
  intro j hj
  simp only [(Finset.mem_erase.mp hj).1,if_false]

theorem slab_exists {l u p : Point d} (hp : p ∈ Set.Icc l u)
    (ha : 0 ≤ a) (h : idx cuts (move (move p a) a) ≠ idx cuts p) :
    ∃ b : Face cuts, p ∈ slab a l u b := by
  classical
  by_contra! hnone
  apply h
  refine le_antisymm ?_ (idx_mono cuts ((move_le p ha).trans (move_le _ ha)))
  intro i t ht
  change t.val ≤ p i + a + a at ht
  change t.val ≤ p i
  by_contra! hb
  apply hnone ⟨i,t⟩
  constructor
  · intro j
    change (if j = i then t.val - 2*a else l j) ≤ p j
    split
    · subst j; linarith
    · exact hp.1 j
  · intro j
    change p j ≤ (if j = i then t.val else u j)
    split
    · subst j; exact hb.le
    · exact hp.2 j

def slabs (cuts : Fin d → Finset ℝ) (a : ℝ) (l u : Point d) (r : ℕ) (p : Point d) : ℝ≥0∞ :=
  ∑ b : Face cuts, (slab a l u b).indicator (fun _ => (r : ℝ≥0∞)) p

theorem slab_meas (a : ℝ) (l u : Point d) (r : ℕ) (b : Face cuts) :
    Measurable ((slab a l u b).indicator (fun _ => (r : ℝ≥0∞))) :=
  measurable_const.indicator measurableSet_Icc

theorem slabs_meas (cuts : Fin d → Finset ℝ) (a : ℝ) (l u : Point d) (r : ℕ) :
    Measurable (slabs cuts a l u r) := by
  unfold slabs
  exact Finset.measurable_fun_sum _ fun b _ => slab_meas a l u r b

def bound (cuts : Fin d → Finset ℝ) (l u : Point d) (r : ℕ) : ℝ≥0∞ :=
  ∑ b : Face cuts, (r : ℝ≥0∞) * (area l u b * 2)

theorem bound_finite (cuts : Fin d → Finset ℝ) (l u : Point d) (r : ℕ) :
    bound cuts l u r ≠ ∞ := by
  apply ENNReal.sum_ne_top.mpr
  intro i _
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top) (by simp))

theorem integral_slabs (cuts : Fin d → Finset ℝ) (a : ℝ) (l u : Point d) (r : ℕ) :
    (∫⁻ p, slabs cuts a l u r p) = bound cuts l u r * ENNReal.ofReal a := by
  unfold slabs bound
  rw [lintegral_finsetSum _ (fun i _ => slab_meas a l u r i),Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_indicator_const (show MeasurableSet (slab a l u b) from measurableSet_Icc),
    slab_volume]
  simp only [mul_assoc]

theorem slabs_cover {l u p : Point d} (hp : p ∈ Set.Icc l u)
    (ha : 0 ≤ a) (h : idx cuts (move (move p a) a) ≠ idx cuts p) (r : ℕ) :
    (r : ℝ≥0∞) ≤ slabs cuts a l u r p := by
  obtain ⟨i,hi⟩ := slab_exists hp ha h
  unfold slabs
  have hl := Finset.single_le_sum
    (f := fun b : Face cuts => (slab a l u b).indicator (fun _ => (r : ℝ≥0∞)) p)
    (fun _ _ => zero_le) (Finset.mem_univ i)
  rw [Set.indicator_of_mem hi] at hl
  exact hl

def raise (f : Arrow M N) (ha : 0 ≤ a) : Shifted M N a where
  app p := (N.arr (idx_mono cuts (move_le p ha))).comp (f.app (idx cuts p))
  nat {p q} h x := by
    simp only [LinearMap.comp_apply, f.nat]
    exact (N.trans _ _ _).trans (N.trans _ _ _).symm

theorem raise_rank (f : Arrow M N) (g : Arrow N M) (ha : 0 ≤ a) (p : Point d) :
    rankErr ha (raise f ha) (raise g ha) p ≤ defect f g (idx cuts p) := by
  let w := idx_mono cuts ((move_le p ha).trans (move_le _ ha))
  have he : err ha (raise f ha) (raise g ha) p =
      (M.arr w).comp (returnError f g (idx cuts p)) := by
    apply LinearMap.ext
    intro x
    simp only [err,raise,LinearMap.comp_apply,LinearMap.sub_apply,returnError,returnEnd,
      LinearMap.id_apply,Arrow.comp_apply,map_sub,g.nat,M.trans]
  unfold rankErr defect
  rw [he,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem raise_volume (f : Arrow M N) (g : Arrow N M) (ha : 0 ≤ a) :
    errorVolume ha (raise f ha) (raise g ha) ≤
      intCost volume ((grid cuts).lift f) ((grid cuts).lift g) := by
  refine lintegral_mono fun p => ?_
  exact add_le_add (Nat.cast_le.mpr (raise_rank f g ha p))
    (Nat.cast_le.mpr (raise_rank g f ha p))

theorem zeroCharge_le (f : Arrow M N) (g : Arrow N M) (p : Point d) :
    zeroCharge f g p ≤ (↑(dims M (idx cuts p) + dims N (idx cuts p)) : ℝ≥0∞) := by
  unfold zeroCharge
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr ((returnError f g _).finrank_range_le))
    (Nat.cast_le.mpr ((returnError g f _).finrank_range_le))

theorem unshifted_bound {l u : Point d} {r : ℕ}
    (hs : ∀ p, p ∉ Set.Icc l u → dims M (idx cuts p) + dims N (idx cuts p) = 0)
    (hr : ∀ i, dims M i + dims N i ≤ r)
    (ha : 0 ≤ a) (h : Short cuts a) (f : Shifted M N a) (g : Shifted N M a)
    (p : Point d) :
    zeroCharge (f.read h) (g.read h) p ≤ charge ha f g p + slabs cuts a l u r p := by
  by_cases hc : idx cuts (move (move p a) a) = idx cuts p
  · apply le_add_right
    exact add_le_add (Nat.cast_le.mpr (rank_read_le ha f g h p hc))
      (Nat.cast_le.mpr (rank_read_le ha g f h p hc))
  · refine (zeroCharge_le _ _ _).trans ?_
    by_cases inside : p ∈ Set.Icc l u
    · exact le_add_left ((Nat.cast_le.mpr (hr _)).trans (slabs_cover inside ha hc r))
    · rw [hs p inside,Nat.cast_zero]
      exact zero_le

/-- Explicit bound by the total area of all boundary slabs, without
requiring measurability of the given shifted families. -/
theorem strip_estimate {l u : Point d} {r : ℕ}
    (hs : ∀ p, p ∉ Set.Icc l u → dims M (idx cuts p) + dims N (idx cuts p) = 0)
    (hr : ∀ i, dims M i + dims N i ≤ r)
    (ha : 0 ≤ a) (h : Short cuts a) (f : Shifted M N a) (g : Shifted N M a) :
    intLoss volume (extend cuts M) (extend cuts N) ≤
      errorVolume ha f g + bound cuts l u r * ENNReal.ofReal a := by
  unfold extend
  refine iInf_le_of_le ((grid cuts).lift (f.read h)) <|
    iInf_le_of_le ((grid cuts).lift (g.read h)) ?_
  rw [unshifted_cost, ← integral_slabs]
  unfold errorVolume
  rw [← lintegral_add_right _ (slabs_meas cuts a l u r)]
  exact lintegral_mono fun p => unshifted_bound hs hr ha h f g p

/-- The linear penalty at one weight. This is the infimum over all
nonnegative real delays and all natural pairs at these delays. -/
def penalty (w : ℝ≥0∞) (M N : Diagram.{u,0,w} K (Cells cuts)) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a),
    ENNReal.ofReal a + w * errorVolume ha f g

theorem penalty_le_zero (w' : ℝ≥0∞) (M N : Diagram.{u,0,w} K (Cells cuts)) :
    penalty w' M N ≤ w' * intLoss volume (extend cuts M) (extend cuts N) := by
  obtain ⟨s,_,hl,_⟩ := real_grid_attainment cuts M N
  refine iInf_le_of_le (0 : ℝ) <| iInf_le_of_le (le_refl (0 : ℝ)) <|
    iInf_le_of_le (raise s.forward (le_refl (0 : ℝ))) <|
    iInf_le_of_le (raise s.backward (le_refl (0 : ℝ))) ?_
  rw [hl,ENNReal.ofReal_zero,zero_add]
  exact mul_le_mul_right (raise_volume _ _ _) _

theorem loss_finite (hM : Supported (extend cuts M)) (hN : Supported (extend cuts N)) :
    intLoss volume (extend cuts M) (extend cuts N) ≠ ∞ := by
  rw [real_grid_formula cuts M N (Or.inl hM)]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨finite_mass cuts hM,finite_mass cuts hN⟩) tsub_le_self

/-- A single positive threshold works for all smaller weights. At these
weights the optimal delay is zero and the common summand comparison
attains the infimum. -/
theorem small_weight (M N : Diagram.{u,0,w} K (Cells cuts))
    (hM : Supported (extend cuts M)) (hN : Supported (extend cuts N)) :
    ∃ t : ℝ≥0∞, 0 < t ∧ t ≤ 1 ∧
      ∀ w' : ℝ≥0∞, w' ≤ t →
        penalty w' M N = w' * intLoss volume (extend cuts M) (extend cuts N) := by
  letI : Finite (Cells cuts) := cells_finite cuts
  obtain ⟨l₁,u₁,h₁⟩ := hM
  obtain ⟨l₂,u₂,h₂⟩ := hN
  let l := l₁ ⊓ l₂
  let u := u₁ ⊔ u₂
  have hs : ∀ p, p ∉ Set.Icc l u → dims M (idx cuts p) + dims N (idx cuts p) = 0 := by
    intro p hp
    have hx : p ∉ Set.Icc l₁ u₁ := fun hm =>
      hp ⟨inf_le_left.trans hm.1,hm.2.trans le_sup_left⟩
    have hy : p ∉ Set.Icc l₂ u₂ := fun hn =>
      hp ⟨inf_le_right.trans hn.1,hn.2.trans le_sup_right⟩
    exact Nat.add_eq_zero_iff.mpr ⟨h₁ p hx,h₂ p hy⟩
  obtain ⟨r,hr⟩ := Finite.exists_le (fun i => dims M i + dims N i)
  obtain ⟨e,he,he'⟩ := short_exists cuts
  obtain ⟨b,hb,hb'⟩ := ENNReal.exists_pos_mul_lt (bound_finite cuts l u r) one_ne_zero
  obtain ⟨c,hc,hc'⟩ := ENNReal.exists_pos_mul_lt
    (loss_finite (M := M) (N := N) ⟨l₁,u₁,h₁⟩ ⟨l₂,u₂,h₂⟩)
    (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨min 1 (min b c), lt_min zero_lt_one (lt_min hb hc), min_le_left _ _, ?_⟩
  intro w' hw
  have hwc := hw.trans ((min_le_right _ _).trans (min_le_right b c))
  have hwb := hw.trans ((min_le_right _ _).trans (min_le_left b c))
  apply le_antisymm (penalty_le_zero _ _ _)
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun f => le_iInf fun g => ?_
  by_cases hsmall : a ≤ e
  · have hbound : w' * bound cuts l u r ≤ 1 :=
      (mul_le_mul_of_nonneg_right hwb zero_le).trans hb'.le
    calc
      _ ≤ w' * (errorVolume ha f g + bound cuts l u r * ENNReal.ofReal a) :=
        mul_le_mul_of_nonneg_left (strip_estimate hs hr ha (he' a ha hsmall) f g) zero_le
      _ = w' * errorVolume ha f g + (w' * bound cuts l u r) * ENNReal.ofReal a := by
        rw [mul_add,mul_assoc]
      _ ≤ w' * errorVolume ha f g + 1 * ENNReal.ofReal a :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hbound zero_le)
      _ = _ := by rw [one_mul,add_comm]
  · exact le_add_right (((mul_le_mul_of_nonneg_right hwc zero_le).trans hc'.le).trans
      (ENNReal.ofReal_le_ofReal (le_of_not_ge hsmall)))


/-! ## Fixed-delay optimization, allowing arbitrary fields -/

/-- Naturality of the error map over the original, unrounded real grades. -/
theorem err_natural (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a)
    {p q : Point d} (h : p ≤ q) (x : M.obj (idx cuts p)) :
    err ha f g q (M.arr (idx_mono cuts h) x) =
      M.arr (idx_mono cuts (move_mono (move_mono h a) a)) (err ha f g p x) := by
  simp only [err, LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
    f.nat h,g.nat (move_mono h a),M.trans]

theorem rank_comp_bound {U V X Y : Type w} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K V]
    (u : U →ₗ[K] V) (v : V →ₗ[K] X) (z : X →ₗ[K] Y) :
    finrank K (LinearMap.range ((z.comp v).comp u)) ≤
      finrank K (LinearMap.range v) := by
  have h : LinearMap.range ((z.comp v).comp u) ≤ LinearMap.range (z.comp v) := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_range.mpr ⟨u x,rfl⟩
  refine (Submodule.finrank_mono h).trans ?_
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem rankErr_on_cell (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a)
    {p q : Point d} (h : p ≤ q)
    (hl : idx cuts p = idx cuts q)
    (hr : idx cuts (move (move p a) a) = idx cuts (move (move q a) a)) :
    rankErr ha f g p = rankErr ha f g q := by
  apply le_antisymm
  · have he : err ha f g p =
        ((M.arr hr.ge).comp (err ha f g q)).comp (M.arr hl.le) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply]
      rw [err_natural ha f g h,M.trans,M.refl]
    unfold rankErr
    rw [he]
    exact rank_comp_bound _ _ _
  · have he : err ha f g q =
        ((M.arr hr.le).comp (err ha f g p)).comp (M.arr hl.ge) := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply]
      have hx := err_natural ha f g h (M.arr hl.ge x)
      rw [M.trans,M.refl] at hx
      exact hx
    unfold rankErr
    rw [he]
    exact rank_comp_bound _ _ _

def stamp (cuts : Fin d → Finset ℝ) (a : ℝ) (p : Point d) : Cells cuts × Cells cuts :=
  (idx cuts p,idx cuts (move (move p a) a))

theorem stamp_sup {p q : Point d} (h : stamp cuts a p = stamp cuts a q) :
    stamp cuts a (p ⊔ q) = stamp cuts a q := by
  apply Prod.ext
  · funext j
    change slot _ (max _ _) = _
    rcases le_total (p j) (q j) with h'|h'
    · rw [max_eq_right h']; rfl
    · rw [max_eq_left h']; exact congrFun (congrArg Prod.fst h) j
  · funext j
    change slot _ (max _ _ + a + a) = _
    rcases le_total (p j) (q j) with h'|h'
    · rw [max_eq_right h']; rfl
    · rw [max_eq_left h']; exact congrFun (congrArg Prod.snd h) j

theorem rankErr_stamp (ha : 0 ≤ a) (f : Shifted M N a) (g : Shifted N M a)
    {p q : Point d} (h : stamp cuts a p = stamp cuts a q) :
    rankErr ha f g p = rankErr ha f g q := by
  have hq := (stamp_sup h).symm
  have hp := h.trans hq
  exact (rankErr_on_cell ha f g le_sup_left (congrArg Prod.fst hp)
    (congrArg Prod.snd hp)).trans
    (rankErr_on_cell ha f g le_sup_right (congrArg Prod.fst hq)
      (congrArg Prod.snd hq)).symm

/-- Even over infinite fields only finitely many integrated errors occur at
a given nonnegative delay. All the opposed natural pairs are included. -/
theorem fixed_finite (M N : Diagram.{u,0,w} K (Cells cuts)) (ha : 0 ≤ a) :
    {z | ∃ (f : Shifted M N a) (g : Shifted N M a), errorVolume ha f g = z}.Finite := by
  classical
  letI : Finite (Cells cuts) := cells_finite cuts
  obtain ⟨r, hr⟩ := Finite.exists_le (fun i => dims M i + dims N i)
  let T := ↥(Set.range (stamp cuts a))
  let π : Point d → T := Set.rangeFactorization (stamp cuts a)
  let rep : T → Point d :=
    Function.surjInv (Set.rangeFactorization_surjective (f := stamp cuts a))
  let val (x : T → Fin (r+1)) := ∫⁻ p, ((x (π p)).val : ℝ≥0∞)
  apply (Set.finite_range val).subset
  rintro _ ⟨f,g,rfl⟩
  have hdim (p : Point d) : rankErr ha f g p + rankErr ha g f p ≤ r :=
    (Nat.add_le_add (err ha f g p).finrank_range_le
      (err ha g f p).finrank_range_le).trans (hr _)
  let x : T → Fin (r+1) := fun u => ⟨rankErr ha f g (rep u) + rankErr ha g f (rep u),
    Nat.lt_succ_of_le (hdim _)⟩
  refine ⟨x,?_⟩
  have he : (fun p => ((x (π p)).val : ℝ≥0∞)) = charge ha f g := by
    funext p
    have hx : stamp cuts a (rep (π p)) = stamp cuts a p :=
      congrArg Subtype.val (Function.rightInverse_surjInv
        (Set.rangeFactorization_surjective (f := stamp cuts a)) (π p))
    change ((↑(rankErr ha f g (rep (π p)) + rankErr ha g f (rep (π p)))) : ℝ≥0∞) = _
    rw [rankErr_stamp ha f g hx, rankErr_stamp ha g f hx, Nat.cast_add]
    rfl
  unfold val errorVolume
  rw [he]

/-- Minima are achieved at every prescribed delay. -/
theorem fixed_minimum (M N : Diagram.{u,0,w} K (Cells cuts)) (ha : 0 ≤ a) :
    ∃ (f : Shifted M N a) (g : Shifted N M a),
      ∀ (u : Shifted M N a) (v : Shifted N M a),
        errorVolume ha f g ≤ errorVolume ha u v := by
  let z := raise (Arrow.zero M N) ha
  let t := raise (Arrow.zero N M) ha
  obtain ⟨b,⟨f,g,rfl⟩,h⟩ := Set.exists_min_image _ _root_.id (fixed_finite M N ha)
    ⟨_, z,t,rfl⟩
  exact ⟨f,g,fun u v => h _ ⟨u,v,rfl⟩⟩

end Rect

namespace Rect

variable {d : ℕ} {cuts : Fin d → Finset ℝ}

/-- For bounded-support step inputs the same universal common diagram
gives an explicit minimizing comparison throughout the small-weight range. -/
theorem same_optimum (M N : Diagram.{u,0,w} K (Cells cuts))
    (hM : Supported (extend cuts M)) (hN : Supported (extend cuts N)) :
    ∃ (s : Shared M N) (t : ℝ≥0∞), Universal s ∧ 0 < t ∧ t ≤ 1 ∧
      ∀ w' : ℝ≥0∞, w' ≤ t →
        penalty w' M N =
          w' * (intMass volume (extend cuts M) + intMass volume (extend cuts N) -
            2 * intMass volume (extend cuts s.obj)) ∧
        penalty w' M N = ENNReal.ofReal 0 +
          w' * errorVolume le_rfl (raise s.forward le_rfl) (raise s.backward le_rfl) := by
  obtain ⟨s,hs,hl,hc⟩ := real_grid_attainment cuts M N
  obtain ⟨t,ht,htu,hw⟩ := small_weight M N hM hN
  refine ⟨s,t,hs,ht,htu,?_⟩
  intro w' hwt
  constructor
  · rw [hw w' hwt, real_grid_formula cuts M N (Or.inl hM), hc]
  · apply le_antisymm
    · exact iInf_le_of_le 0 (iInf_le_of_le le_rfl
        (iInf_le_of_le (raise s.forward le_rfl) (iInf_le_of_le (raise s.backward le_rfl) le_rfl)))
    · rw [hw w' hwt, hl, ENNReal.ofReal_zero, zero_add]
      exact mul_le_mul_right (raise_volume s.forward s.backward le_rfl) w'

end Rect

/-! ## Simultaneous optimality for ranks on every transition

The argument here strengthens the rank statement from individual
fibres to every comparable pair of grades. -/

variable {i j : I}

def edgeRank (M : Diagram.{u,v,w} K I) (h : i ≤ j) : ℕ :=
  finrank K (LinearMap.range (M.arr h))

def edgeError (f : Arrow M N) (g : Arrow N M) (h : i ≤ j) : ℕ :=
  finrank K (LinearMap.range ((returnError f g j).comp (M.arr h)))

theorem Split.edge_le (s : Split A M) (h : i ≤ j) :
    edgeRank A h ≤ edgeRank M h := by
  have hu : A.arr h = ((s.ret.app j).comp (M.arr h)).comp (s.inc.app i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← s.inc.nat, s.retract]
  unfold edgeRank
  rw [hu]
  exact Rect.rank_comp_bound _ _ _

/-- Telescoping a return gives a bound by its error and the image of
any power. The latter can be chosen to be a split summand. -/
theorem edge_power_estimate (f : Arrow M N) (g : Arrow N M) (h : i ≤ j) (n : ℕ) :
    edgeRank M h ≤ edgeError f g h + edgeRank ((g.comp f).pow n).image h := by
  let t := g.comp f
  let r := t.pow n
  let U := LinearMap.range ((returnError f g j).comp (M.arr h))
  let V := LinearMap.range ((M.arr h).comp (r.app i))
  have hsub : LinearMap.range (M.arr h) ≤ U ⊔ V := by
    rintro _ ⟨x,rfl⟩
    have tel : ∀ m : ℕ, M.arr h x - M.arr h ((t.pow m).app i x) ∈ U := by
      intro m
      induction m with
      | zero =>
        change M.arr h x - M.arr h x ∈ U
        rw [sub_self]
        exact U.zero_mem
      | succ m ih =>
        let y := (t.pow m).app i x
        have hstep : M.arr h y - M.arr h ((t.pow (m+1)).app i x) ∈ U := by
          apply LinearMap.mem_range.mpr
          refine ⟨y,?_⟩
          change M.arr h y - t.app j (M.arr h y) =
            M.arr h y - M.arr h ((t.pow (m+1)).app i x)
          rw [t.nat h, t.pow_succ]
        have H := U.add_mem ih hstep
        change M.arr h x - M.arr h y + (M.arr h y - M.arr h ((t.pow (m+1)).app i x)) ∈ U at H
        rwa [sub_add_sub_cancel] at H
    exact Submodule.mem_sup.mpr ⟨_,tel n,_,LinearMap.mem_range_self ((M.arr h).comp (r.app i)) x,
      sub_add_cancel _ _⟩
  have hr : (M.arr h).comp (r.app i) =
      ((r.embed.app j).comp (r.image.arr h)).comp (r.onto.app i) := rfl
  have hv : finrank K V ≤ edgeRank r.image h := by
    unfold V
    rw [hr]
    exact Rect.rank_comp_bound _ _ _
  exact (Submodule.finrank_mono hsub).trans ((Submodule.finrank_add_le_finrank_add_finrank U V).trans
    (Nat.add_le_add_left hv _))

theorem Universal.edge_lower [Fintype I] {s : Shared M N} (hs : Universal s)
    (f : Arrow M N) (g : Arrow N M) (h : i ≤ j) :
    edgeRank M h ≤ edgeError f g h + edgeRank s.obj h := by
  let t := g.comp f
  obtain ⟨n,hn⟩ := t.fitting
  have factor : ∀ i x, g.app i ((f.comp (t.pow n)).app i x) = (t.pow (n+1)).app i x :=
    fun i x => (t.pow_succ n i x).symm
  obtain ⟨⟨a⟩,⟨b⟩⟩ := Arrow.image_shared (f.comp (t.pow n)) g _ factor
    (fun i => (hn i).disjoint)
  obtain ⟨u⟩ := hs ⟨_,a,b⟩
  exact (edge_power_estimate f g h (n+1)).trans (Nat.add_le_add_left (u.edge_le h) _)

theorem Shared.edge_upper (s : Shared M N) (h : i ≤ j) :
    edgeError s.forward s.backward h + edgeRank s.obj h ≤ edgeRank M h := by
  let U := LinearMap.range ((returnError s.forward s.backward j).comp (M.arr h))
  let V := LinearMap.range ((s.left.inc.app j).comp (s.obj.arr h))
  have hu : U ≤ LinearMap.range (M.arr h) := by
    rintro _ ⟨x,rfl⟩
    refine LinearMap.mem_range.mpr ⟨x - s.left.inc.app i (s.left.ret.app i x), ?_⟩
    change M.arr h (x - s.left.inc.app i (s.left.ret.app i x)) =
      M.arr h x - s.backward.app j (s.forward.app j (M.arr h x))
    rw [s.return_eq, map_sub,s.left.ret.nat h,s.left.inc.nat h]
  have hv : V ≤ LinearMap.range (M.arr h) := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_range.mpr ⟨s.left.inc.app i x,(s.left.inc.nat h x).symm⟩
  have hd : Disjoint U V := by
    have hker : U ≤ LinearMap.ker (s.left.ret.app j) := by
      rintro _ ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      change s.left.ret.app j (M.arr h x - s.backward.app j (s.forward.app j (M.arr h x))) = 0
      rw [s.return_eq,map_sub,s.left.retract,sub_self]
    have him : V ≤ LinearMap.range (s.left.inc.app j) := by
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_range_self (s.left.inc.app j) (s.obj.arr h x)
    exact (s.left.isCompl j).disjoint.symm.mono hker him
  have hbound : edgeRank s.obj h ≤ finrank K V := by
    have he : s.obj.arr h = ((s.left.ret.app j).comp
        ((s.left.inc.app j).comp (s.obj.arr h))).comp LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact (s.left.retract _ _).symm
    unfold edgeRank
    rw [he]
    exact Rect.rank_comp_bound _ _ _
  have hl : finrank K U + finrank K V ≤ edgeRank M h := by
    rw [← U.finrank_sup_add_finrank_inf_eq V,hd.eq_bot,finrank_bot,add_zero]
    exact Submodule.finrank_mono (sup_le hu hv)
  exact (Nat.add_le_add_left hbound _).trans hl

theorem Universal.edge_exact [Fintype I] {s : Shared M N} (hs : Universal s)
    (h : i ≤ j) :
    edgeError s.forward s.backward h + edgeRank s.obj h = edgeRank M h :=
  le_antisymm (s.edge_upper h) (hs.edge_lower _ _ h)

/-- The two directed error-image rank invariants are minimized on all
arrows by the same pair of maps. -/
theorem Universal.all_edges [Fintype I] {s : Shared M N} (hs : Universal s)
    (f : Arrow M N) (g : Arrow N M) (h : i ≤ j) :
    edgeError s.forward s.backward h ≤ edgeError f g h ∧
    edgeError s.backward s.forward h ≤ edgeError g f h := by
  let t : Shared N M := ⟨s.obj,s.right,s.left⟩
  have ht : Universal t := fun b => hs ⟨b.obj,b.right,b.left⟩
  constructor
  · exact Nat.le_of_add_le_add_right ((hs.edge_exact h).le.trans (hs.edge_lower f g h))
  · exact Nat.le_of_add_le_add_right ((ht.edge_exact h).le.trans (ht.edge_lower g f h))

end TensorTDA.R2.CommonMass

#print axioms TensorTDA.R2.CommonMass.Split.isCompl
#print axioms TensorTDA.R2.CommonMass.Arrow.fitting
#print axioms TensorTDA.R2.CommonMass.Arrow.inverse_exists
#print axioms TensorTDA.R2.CommonMass.Arrow.onImage_inj
#print axioms TensorTDA.R2.CommonMass.Arrow.image_shared
#print axioms TensorTDA.R2.CommonMass.matched_symm
#print axioms TensorTDA.R2.CommonMass.fitting_bound
#print axioms TensorTDA.R2.CommonMass.Shared.kernel_eq
#print axioms TensorTDA.R2.CommonMass.Shared.matched_eq
#print axioms TensorTDA.R2.CommonMass.regularization
#print axioms TensorTDA.R2.CommonMass.massSet_finite
#print axioms TensorTDA.R2.CommonMass.largest_exists
#print axioms TensorTDA.R2.CommonMass.split_cost
#print axioms TensorTDA.R2.CommonMass.dominates_cost
#print axioms TensorTDA.R2.CommonMass.split_optimal
#print axioms TensorTDA.R2.CommonMass.attained_formula
#print axioms TensorTDA.R2.CommonMass.common_mass_formula
#print axioms TensorTDA.R2.CommonMass.Split.dim_add
#print axioms TensorTDA.R2.CommonMass.Atom.detect
#print axioms TensorTDA.R2.CommonMass.Atom.dichotomy
#print axioms TensorTDA.R2.CommonMass.Atom.common_ret
#print axioms TensorTDA.R2.CommonMass.Atom.cancel
#print axioms TensorTDA.R2.CommonMass.Atom.avoid
#print axioms TensorTDA.R2.CommonMass.Atom.remove
#print axioms TensorTDA.R2.CommonMass.universal_exists
#print axioms TensorTDA.R2.CommonMass.Universal.minimal
#print axioms TensorTDA.R2.CommonMass.Universal.unique
#print axioms TensorTDA.R2.CommonMass.simultaneous_formula
#print axioms TensorTDA.R2.CommonMass.Grid.lift_descend
#print axioms TensorTDA.R2.CommonMass.Grid.minimal
#print axioms TensorTDA.R2.CommonMass.Grid.largest_dims
#print axioms TensorTDA.R2.CommonMass.Grid.int_min
#print axioms TensorTDA.R2.CommonMass.Grid.int_max
#print axioms TensorTDA.R2.CommonMass.Grid.gridSum
#print axioms TensorTDA.R2.CommonMass.Grid.additive
#print axioms TensorTDA.R2.CommonMass.Grid.integrated_formula
#print axioms TensorTDA.R2.CommonMass.Rect.measurable_cell
#print axioms TensorTDA.R2.CommonMass.Rect.finite_mass
#print axioms TensorTDA.R2.CommonMass.Rect.real_grid_formula
#print axioms TensorTDA.R2.CommonMass.Rect.real_grid_attainment
#print axioms TensorTDA.R2.CommonMass.Atom.split_iff_iso
#print axioms TensorTDA.R2.CommonMass.copies_step
#print axioms TensorTDA.R2.CommonMass.copies_no_other
#print axioms TensorTDA.R2.CommonMass.copies_other
#print axioms TensorTDA.R2.CommonMass.decomp_exists
#print axioms TensorTDA.R2.CommonMass.Decomp.count_spec
#print axioms TensorTDA.R2.CommonMass.Decomp.count_unique
#print axioms TensorTDA.R2.CommonMass.Universal.count_min
#print axioms TensorTDA.R2.CommonMass.Decomp.dims
#print axioms TensorTDA.R2.CommonMass.intersection_formula
#print axioms TensorTDA.R2.CommonMass.Rect.intersection_formula
#print axioms TensorTDA.R2.CommonMass.Rect.Shifted.cast_eq
#print axioms TensorTDA.R2.CommonMass.Rect.short_exists
#print axioms TensorTDA.R2.CommonMass.Rect.rank_read_le
#print axioms TensorTDA.R2.CommonMass.Rect.slab_volume
#print axioms TensorTDA.R2.CommonMass.Rect.slab_exists
#print axioms TensorTDA.R2.CommonMass.Rect.integral_slabs
#print axioms TensorTDA.R2.CommonMass.Rect.strip_estimate
#print axioms TensorTDA.R2.CommonMass.Rect.penalty_le_zero
#print axioms TensorTDA.R2.CommonMass.Rect.small_weight
#print axioms TensorTDA.R2.CommonMass.Rect.err_natural
#print axioms TensorTDA.R2.CommonMass.Rect.rankErr_stamp
#print axioms TensorTDA.R2.CommonMass.Rect.fixed_finite
#print axioms TensorTDA.R2.CommonMass.Rect.fixed_minimum
#print axioms TensorTDA.R2.CommonMass.Rect.same_optimum
#print axioms TensorTDA.R2.CommonMass.Split.edge_le
#print axioms TensorTDA.R2.CommonMass.edge_power_estimate
#print axioms TensorTDA.R2.CommonMass.Universal.edge_lower
#print axioms TensorTDA.R2.CommonMass.Shared.edge_upper
#print axioms TensorTDA.R2.CommonMass.Universal.edge_exact
#print axioms TensorTDA.R2.CommonMass.Universal.all_edges
