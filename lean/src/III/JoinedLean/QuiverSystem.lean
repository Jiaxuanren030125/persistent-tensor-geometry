import OneStep
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Algebra.Algebra.Pi

/-!
# Finite quivers as input arrays

A family of arrow maps extends freely to paths. Naturality needs to be
tested only on the original arrows, even when loops yield infinitely many
paths. The equation operator is linear in the two arrays of arrow maps.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory PTG08

namespace PTG.Joined.Quivers

universe v w
variable {K J : Type*} [Field K] [Quiver.{w} J]

/-- Ambient endomorphisms need not commute with the arrows. -/
abbrev Ambient (V : J → ModuleCat.{v} K) := ∀ i : J, Module.End K (V i)

/-- One linear map for each original labelled edge. -/
abbrev Arrows (V : J → ModuleCat.{v} K) :=
  ∀ (i j : J), (i ⟶ j) → (V i →ₗ[K] V j)

/-- The ordinary intertwining equations, linear in the supplied edge maps. -/
def equations (V : J → ModuleCat.{v} K) :
    Arrows V →ₗ[K] Ambient V →ₗ[K] Arrows V where
  toFun a :=
    { toFun := fun x i j t ↦ (a i j t).comp (x i) - (x j).comp (a i j t)
      map_add' := by
        intro x y
        funext i j t
        simp only [Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, add_sub_add_comm]
      map_smul' := by
        intro c x
        funext i j t
        simp only [Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp,
          RingHom.id_apply, smul_sub] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro x
    funext i j t
    simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_add, LinearMap.add_comp, add_sub_add_comm]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro x
    funext i j t
    simp only [LinearMap.smul_apply, Pi.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sub]

def fibres (W : Paths J ⥤ ModuleCat.{v} K) (i : J) : ModuleCat.{v} K :=
  W.obj ((Paths.of J).obj i)

def edges (W : Paths J ⥤ ModuleCat.{v} K) : Arrows (fibres W) :=
  fun _ _ t ↦ (W.map ((Paths.of J).map t)).hom

def read (W : Paths J ⥤ ModuleCat.{v} K) : CategoryTheory.End W →ₐ[K] Ambient (fibres W) :=
  AlgHom.pi (fun i : J ↦ vertex W ((Paths.of J).obj i))

theorem read_injective (W : Paths J ⥤ ModuleCat.{v} K) :
    Function.Injective (read W) := vertices_injective W

/-- Naturality on generators extends along all paths. -/
theorem natural_on_paths (W : Paths J ⥤ ModuleCat.{v} K)
    (x : ∀ i : Paths J, W.obj i ⟶ W.obj i)
    (h : ∀ (i j : J) (t : i ⟶ j),
      W.map ((Paths.of J).map t) ≫ x ((Paths.of J).obj j) =
        x ((Paths.of J).obj i) ≫ W.map ((Paths.of J).map t)) :
    ∀ {i j : Paths J} (u : i ⟶ j), W.map u ≫ x j = x i ≫ W.map u := by
  apply Paths.induction (V := J) (P := fun {i j} u ↦ W.map u ≫ x j = x i ≫ W.map u)
  · simp
  · intro i j k p t hp
    rw [W.map_comp, Category.assoc, h j k t, ← Category.assoc, hp, Category.assoc]

/-- The natural endomorphism algebra embeds onto the precise kernel of
the equations on the supplied edges, without any path columns. -/
theorem read_range (W : Paths J ⥤ ModuleCat.{v} K) :
    LinearMap.range (read W).toLinearMap = LinearMap.ker (equations _ (edges W)) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    rw [LinearMap.mem_ker]
    funext i j t
    apply sub_eq_zero.mpr
    exact congrArg ModuleCat.Hom.hom (a.naturality ((Paths.of J).map t)).symm
  · intro hx
    rw [LinearMap.mem_ker] at hx
    let y : ∀ i : Paths J, W.obj i ⟶ W.obj i := fun i ↦ ModuleCat.ofHom (x i)
    have hy : ∀ (i j : J) (t : i ⟶ j),
        W.map ((Paths.of J).map t) ≫ y ((Paths.of J).obj j) =
          y ((Paths.of J).obj i) ≫ W.map ((Paths.of J).map t) := by
      intro i j t
      apply ModuleCat.hom_ext
      exact (sub_eq_zero.mp (congrFun (congrFun (congrFun hx i) j) t)).symm
    let a : CategoryTheory.End W :=
      { app := y
        naturality := fun _ _ u ↦ natural_on_paths W y hy u }
    exact ⟨a,rfl⟩

variable {V W : J → ModuleCat.{v} K}

/-- Extend edge data to a quiver representation on its path category. -/
def rep (a : Arrows V) : Paths J ⥤ ModuleCat.{v} K :=
  Paths.lift (V := J) { obj := V, map := fun {i j} t ↦ ModuleCat.ofHom (a i j t) }

theorem rep_edge (a : Arrows V) (i j : J) (t : i ⟶ j) :
    (rep a).map ((Paths.of J).map t) = ModuleCat.ofHom (a i j t) := by
  unfold rep
  exact Paths.lift_toPath _ _

/-- Fixed joint vertex spaces, independent of the input arrows. -/
def sumSpace (V W : J → ModuleCat.{v} K) (i : J) : ModuleCat.{v} K :=
  ModuleCat.of K (V i × W i)

/-- Block diagonal sum of both inputs, linear in their entries. -/
def sumEdges (V W : J → ModuleCat.{v} K) :
    (Arrows V × Arrows W) →ₗ[K] Arrows (sumSpace V W) where
  toFun z := fun i j t ↦ (z.1 i j t).prodMap (z.2 i j t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Simultaneous arrow operator for the joint representation. -/
def jointL (V W : J → ModuleCat.{v} K) :
    (Arrows V × Arrows W) →ₗ[K] Ambient (sumSpace V W) →ₗ[K] Arrows (sumSpace V W) :=
  (equations _).comp (sumEdges V W)

theorem joint_edges (a : Arrows V) (b : Arrows W) :
    edges (joint (rep a) (rep b)) = sumEdges V W (a,b) := by
  funext i j t
  change ((rep a).map ((Paths.of J).map t)).hom.prodMap
    ((rep b).map ((Paths.of J).map t)).hom = _
  rw [rep_edge, rep_edge]
  rfl

abbrev jointRead (a : Arrows V) (b : Arrows W) :
    CategoryTheory.End (joint (rep a) (rep b)) →ₐ[K] Ambient (sumSpace V W) :=
  read (joint (rep a) (rep b))

theorem joint_range (a : Arrows V) (b : Arrows W) :
    LinearMap.range (jointRead a b).toLinearMap = LinearMap.ker (jointL V W (a,b)) := by
  have h := read_range (joint (rep a) (rep b))
  rw [joint_edges] at h
  exact h

/-- The two markings need only the vertex spaces. -/
def first (V W : J → ModuleCat.{v} K) : Ambient (sumSpace V W) :=
  fun i ↦ (LinearMap.inl K (V i) (W i)).comp (LinearMap.fst K (V i) (W i))

def second (V W : J → ModuleCat.{v} K) : Ambient (sumSpace V W) :=
  fun i ↦ (LinearMap.inr K (V i) (W i)).comp (LinearMap.snd K (V i) (W i))

def leftIdem (a : Arrows V) (b : Arrows W) : CategoryTheory.End (joint (rep a) (rep b)) :=
  CategoryTheory.End.of (projL (rep a) (rep b) ≫ incL (rep a) (rep b))

def rightIdem (a : Arrows V) (b : Arrows W) : CategoryTheory.End (joint (rep a) (rep b)) :=
  CategoryTheory.End.of (projR (rep a) (rep b) ≫ incR (rep a) (rep b))

theorem read_left (a : Arrows V) (b : Arrows W) :
    jointRead a b (leftIdem a b) = first V W := rfl

theorem read_right (a : Arrows V) (b : Arrows W) :
    jointRead a b (rightIdem a b) = second V W := rfl

theorem left_idem (a : Arrows V) (b : Arrows W) : IsIdempotentElem (leftIdem a b) :=
  split_idem _ _ (joint_splits (rep a) (rep b)).1

theorem right_idem (a : Arrows V) (b : Arrows W) : IsIdempotentElem (rightIdem a b) :=
  split_idem _ _ (joint_splits (rep a) (rep b)).2

theorem matched_iff (a : Arrows V) (b : Arrows W) :
    Matched (leftIdem a b) (rightIdem a b) ↔ Nonempty (rep a ≅ rep b) :=
  matched_splittings _ _ _ _ (joint_splits (rep a) (rep b)).1
    (joint_splits (rep a) (rep b)).2

#print axioms natural_on_paths
#print axioms read_range
#print axioms joint_range
#print axioms matched_iff

end PTG.Joined.Quivers
