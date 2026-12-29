import FieldReflection
import FieldGap

/-!
# Applying field reflection to the locked R2 examples

The plane indexed by real pairs is reindexed by Bool → ℝ, with both directions
of interleaving feasibility proved. All imported statements from R2 are used
through their compiled declarations.
-/

noncomputable section
namespace TensorTDA.R3.FieldReflection.Application
open TensorTDA.R2.FieldGap
open scoped ENNReal
universe u v w

def pair (p : Paths.Grade Bool) : Point := (p false,p true)
def coords (p : Point) : Paths.Grade Bool := fun b => if b then p.2 else p.1

theorem pair_mono : Monotone pair := fun _ _ h => ⟨h false,h true⟩
theorem coords_mono : Monotone coords := by
  intro p q h i
  cases i
  · exact h.1
  · exact h.2

theorem coords_shift (p : Point) (d : ℝ) :
    coords (shift d p) = Paths.shift d (coords p) := by
  funext i
  cases i <;> rfl

section Translation

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {M N : Bifiltration k A} {d : ℝ}

def diagram (M : Bifiltration k A) (hm : Monotone M) : Paths.Object.{u,v,0} k Bool where
  V p := M (pair p)
  map _ _ a := Submodule.inclusion (hm (pair_mono a))
  refl _ _ := rfl
  comp _ _ _ _ _ _ := rfl

def forward (hm : Monotone M) (hn : Monotone N) (f : Comparison M N d) :
    Paths.Comparison (diagram M hm) (diagram N hn) d where
  app p := f.app (pair p)
  natural p q a x := Subtype.ext
    (f.natural (pair_mono a) x ((diagram M hm).map p q a x) rfl).symm

def forwardInter (hm : Monotone M) (hn : Monotone N) (hd : 0 ≤ d) (w : Interleaving M N d) :
    Paths.Interleaving (diagram M hm) (diagram N hn) d where
  nonneg := hd
  f := forward hm hn w.f
  g := forward hn hm w.g
  gf p x := Subtype.ext (w.gf (pair p) x)
  fg p y := Subtype.ext (w.fg (pair p) y)


variable {hm : Monotone M} {hn : Monotone N}

theorem same_vector (f : Paths.Comparison (diagram M hm) (diagram N hn) d)
    {p q : Paths.Grade Bool} (a : p ≤ q) (x : M (pair p)) (y : M (pair q)) (h : x.val = y.val) :
    (f.app p x : N (shift d (pair p))).val = (f.app q y : N (shift d (pair q))).val := by
  have he : (diagram M hm).map p q a x = y := Subtype.ext h
  rw [← he, f.natural]
  rfl

def backward (f : Paths.Comparison (diagram M hm) (diagram N hn) d) : Comparison M N d where
  app p := f.app (coords p)
  natural a x y h := same_vector f (coords_mono a) x y h

def backwardInter (w : Paths.Interleaving (diagram M hm) (diagram N hn) d) :
    Interleaving M N d where
  f := backward w.f
  g := backward w.g
  gf p x := by
    refine Eq.trans (same_vector w.g (coords_shift p d).le
      (w.f.app (coords p) x) (w.f.app (coords p) x) rfl) ?_
    exact congrArg Subtype.val (w.gf (coords p) x)
  fg p y := by
    refine Eq.trans (same_vector w.f (coords_shift p d).le
      (w.g.app (coords p) y) (w.g.app (coords p) y) rfl) ?_
    exact congrArg Subtype.val (w.fg (coords p) y)

theorem feasible_iff_diagram (hm : Monotone M) (hn : Monotone N) :
    d ∈ shifts M N ↔ Nonempty (Paths.Interleaving (diagram M hm) (diagram N hn) d) := by
  constructor
  · rintro ⟨hd,⟨w⟩⟩
    exact ⟨forwardInter hm hn hd w⟩
  · rintro ⟨w⟩
    exact ⟨w.nonneg,⟨backwardInter w⟩⟩

theorem least_distance (hm : Monotone M) (hn : Monotone N) (h : IsLeast (shifts M N) d) :
    Paths.distance (diagram M hm) (diagram N hn) = ENNReal.ofReal d := by
  obtain ⟨w⟩ := (feasible_iff_diagram hm hn).mp h.1
  exact le_antisymm w.bound (le_iInf₂ fun _ i =>
    ENNReal.ofReal_le_ofReal (h.2 ((feasible_iff_diagram hm hn).mpr ⟨i⟩)))

end Translation

section Extension
variable {k : Type} [Field k] {K : Type w} [Field K] [Algebra k K] {I : Type}
    {M : Bifiltration k (Space k I)} {N : Bifiltration K (Space K I)}

theorem natural_label (hm : Monotone M) (hn : Monotone N) (e : ScalarExtension M N) :
    Paths.label K (diagram M hm) = Paths.classOfDiagram (diagram N hn) :=
  Quotient.sound (show Paths.Isomorphic (Paths.extend K (diagram M hm)) (diagram N hn) from
    ⟨fun p => e.tensorIso (pair p),fun _ _ a => e.tensorIso_natural (pair_mono a)⟩)

end Extension


abbrev KClasses (K : Type w) [Field K] := Quotient (Paths.isoSetoid.{w,w,0} K Bool)

def tests (k : Type) [Field k] (K : Type w) [Field K] [Algebra k K] :
    Paths.Tests (KClasses K) :=
  Paths.algebraicTests (Paths.label K : Paths.Object.{0,0,0} k Bool → _)

def Gap (K : Type w) [Field K] (T : Paths.Tests (KClasses K))
    (X Y : Paths.Object.{w,w,0} K Bool) : Prop :=
  Paths.envelope T (Paths.classOfDiagram X) (Paths.classOfDiagram Y) = 3 ∧
    Paths.distance X Y = 1

section Pair
variable {k : Type} [Field k] {K : Type w} [Field K] [Algebra k K]
    {I : Type} {M : Bool → Bifiltration k (Space k I)}
    {N : Bool → Bifiltration K (Space K I)}

theorem gap_of_extension (hm : ∀ b, Monotone (M b)) (hn : ∀ b, Monotone (N b))
    (hfd : ∀ b p, FiniteDimensional k (M b p))
    (e : ∀ b, ScalarExtension (M b) (N b))
    (h3 : IsLeast (shifts (M false) (M true)) 3)
    (h1 : IsLeast (shifts (N false) (N true)) 1) :
    Gap K (tests k K) (diagram (N false) (hn false)) (diagram (N true) (hn true)) := by
  have hq (b : Bool) : Paths.QTame (diagram (M b) (hm b)) :=
    Paths.Pfd.qtame (fun p => hfd b (pair p))
  constructor
  · rw [← natural_label (hm false) (hn false) (e false),← natural_label (hm true) (hn true) (e true)]
    unfold tests
    rw [Paths.algebraic_envelope K (hq false) (hq true),least_distance _ _ h3]
    norm_num
  · rw [least_distance _ _ h1]
    norm_num

end Pair

def binary (K : Type w) [Field K] (b : Bool) : Paths.Object.{w,w,0} K Bool :=
  diagram (model (finLayout 3) (three K) b) (model_mono _ _ _)

theorem binary_gap (K : Type w) [Field K] [Algebra (ZMod 2) K] (hk : Wide K) :
    Gap K (tests (ZMod 2) K) (binary K false) (binary K true) := by
  have h1 : IsLeast (feasible (finLayout 3) (three K)) 1 := by
    refine ⟨(seven_feasible K 1).mpr (.inr ⟨le_rfl,hk⟩),?_⟩
    intro d hd
    rcases (seven_feasible K d).mp hd with h|h
    · exact le_trans (by norm_num : (1:ℝ) ≤ 3) h
    · exact h.1
  exact gap_of_extension (M := model (finLayout 3) (three (ZMod 2)))
    (N := model (finLayout 3) (three K))
    (model_mono _ _) (model_mono _ _) (model_pfd _ _) (seven_extension_tensor _ _)
    binary_separation.three h1

def primitive (K : Type w) [Field K] (b : Bool) : Paths.Object.{w,w,0} K Bool :=
  diagram (localModel array (directions K) b) (local_mono _ _ _)

section Primitive
variable {k : Type} [Field k] {K : Type w} [Field K] [Algebra k K]

theorem primitive_three (hk : HasIntegerSlopes k) :
    IsLeast (localFeasible array (directions k)) 3 := by
  classical
  have h := primitive_least hk (RingHom.id k)
  rw [if_pos (show Function.Surjective (RingHom.id k) from fun x => ⟨x,rfl⟩)] at h
  exact h

theorem primitive_one (hk : HasIntegerSlopes k) (hn : ¬ Function.Surjective (algebraMap k K)) :
    IsLeast (localFeasible array (directions K)) 1 := by
  classical
  have h := primitive_least hk (algebraMap k K)
  rw [if_neg hn] at h
  exact h

/-- The very same tensor-extended R2 examples, with the quotient envelope computed. -/
theorem primitive_gap (hk : HasIntegerSlopes k) (hn : ¬ Function.Surjective (algebraMap k K)) :
    Gap K (tests k K) (primitive K false) (primitive K true) :=
  gap_of_extension (M := localModel array (directions k)) (N := localModel array (directions K))
    (local_mono _ _) (local_mono _ _) (local_pfd _ _) (universal_tensor_gap hk hn).1
    (primitive_three hk) (primitive_one hk hn)

theorem rational_gap [Algebra ℚ K] (hn : ¬ Function.Surjective (algebraMap ℚ K)) :
    Gap K (tests ℚ K) (primitive K false) (primitive K true) :=
  primitive_gap rational_slopes hn

end Primitive


section Geometric
universe s
variable {k : Type} [Field k] {K : Type w} [Field K] [Algebra k K]
    {J : Type*} {space : J → Type s}
    (S : ∀ j, Paths.Sample.{0,0,w,0,s} k K Bool (space j))

/-- Transfer a verified algebraic gap to a specified family of sublevel tests.
The only extra existence hypothesis here is the geometric lift for that family.
The sample data include natural base change. -/
theorem geometric_gap (lift : Paths.GeometricLift S) {U V : Paths.Object.{0,0,0} k Bool}
    {X Y : Paths.Object.{w,w,0} K Bool}
    (hx : Paths.label K U = Paths.classOfDiagram X) (hy : Paths.label K V = Paths.classOfDiagram Y)
    (hu : Paths.QTame U) (hv : Paths.QTame V) (h : Gap K (tests k K) X Y) :
    Gap K (Paths.sublevelTests S) X Y := by
  have h3 := h.1
  unfold tests at h3
  rw [← hx,← hy,Paths.algebraic_envelope K hu hv] at h3
  refine ⟨?_,h.2⟩
  rw [← hx,← hy,Paths.sublevel_envelope S lift hu hv,h3]

theorem primitive_geometric_gap (lift : Paths.GeometricLift S)
    (hk : HasIntegerSlopes k) (hn : ¬ Function.Surjective (algebraMap k K)) :
    Gap K (Paths.sublevelTests S) (primitive K false) (primitive K true) := by
  have e := (universal_tensor_gap hk hn).1
  have h (b : Bool) : Paths.label K (primitive k b) = Paths.classOfDiagram (primitive K b) :=
    natural_label (local_mono _ _ _) (local_mono _ _ _) (e b)
  have hq (b : Bool) : Paths.QTame (primitive k b) :=
    Paths.Pfd.qtame (fun p => local_pfd _ _ _ (pair p))
  exact geometric_gap S lift (h false) (h true) (hq false) (hq true) (primitive_gap hk hn)

end Geometric

end TensorTDA.R3.FieldReflection.Application
end

#print axioms TensorTDA.R3.FieldReflection.Application.feasible_iff_diagram
#print axioms TensorTDA.R3.FieldReflection.Application.least_distance
#print axioms TensorTDA.R3.FieldReflection.Application.natural_label
#print axioms TensorTDA.R3.FieldReflection.Application.gap_of_extension
#print axioms TensorTDA.R3.FieldReflection.Application.binary_gap
#print axioms TensorTDA.R3.FieldReflection.Application.primitive_gap
#print axioms TensorTDA.R3.FieldReflection.Application.rational_gap
#print axioms TensorTDA.R3.FieldReflection.Application.geometric_gap
#print axioms TensorTDA.R3.FieldReflection.Application.primitive_geometric_gap

