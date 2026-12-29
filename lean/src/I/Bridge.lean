import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.Fintype.Lattice

/-!
# Mixed multilinear operations under interleavings

Each of the n inputs and the output can be a different diagram. The input
grades need not be comparable. All diagrams are covariant. For cohomology
of a filtration, reverse the index order and transport the shifts as well.

A test of the resulting tensor need only be monotone under restriction.
No arithmetic or tensor-spectrum existence theorem is used here.
-/

open scoped NNReal ENNReal
namespace TensorTDA
noncomputable section

universe u v w z
variable {K : Type u} [Field K] {I : Type w} [Preorder I]
variable {D : Type z} [PartialOrder D] {n : ℕ}

/-- A bundled finite-dimensional vector space. -/
structure Space (K : Type u) [Field K] where
  carrier : Type v
  [add : AddCommGroup carrier]
  [mod : Module K carrier]
  [finite : FiniteDimensional K carrier]

attribute [instance] Space.add Space.mod Space.finite

/-- A tensor in multilinear map form, with n ordered input legs. -/
structure Tensor (K : Type u) [Field K] (n : ℕ) where
  U : Fin n → Space.{u,v} K
  W : Space.{u,v} K
  mul : MultilinearMap K (fun i => (U i).carrier) W.carrier

/-- Input maps into the larger tensor and one output map back. -/
def Restricts (S T : Tensor.{u,v} K n) : Prop :=
  ∃ (f : ∀ i, (S.U i).carrier →ₗ[K] (T.U i).carrier)
    (g : T.W.carrier →ₗ[K] S.W.carrier),
    ∀ x, S.mul x = g (T.mul fun i => f i (x i))

theorem Restricts.refl (T : Tensor.{u,v} K n) : Restricts T T :=
  ⟨fun _ => LinearMap.id, LinearMap.id, fun _ => rfl⟩

theorem Restricts.trans {S T R : Tensor.{u,v} K n}
    (hST : Restricts S T) (hTR : Restricts T R) : Restricts S R := by
  obtain ⟨f, g, e⟩ := hST
  obtain ⟨f', g', e'⟩ := hTR
  refine ⟨fun i => (f' i).comp (f i), g.comp g', ?_⟩
  intro x
  rw [e, e']
  rfl

/-- Any restriction-monotone quantity on finite-dimensional multilinear maps. -/
structure Probe (K : Type u) [Field K] (n : ℕ) (D : Type z) [PartialOrder D] where
  val : Tensor.{u,v} K n → D
  mono : ∀ {S T}, Restricts S T → val S ≤ val T

/-- A covariant pointwise finite-dimensional persistence module. -/
structure Diagram (K : Type u) [Field K] (I : Type w) [Preorder I] where
  obj : I → Space.{u,v} K
  map : ∀ {p q}, p ≤ q → (obj p).carrier →ₗ[K] (obj q).carrier
  map_id : ∀ p x, map (le_refl p) x = x
  map_comp : ∀ {p q r} (h : p ≤ q) (k : q ≤ r) x, map k (map h x) = map (h.trans k) x

/-- A natural operation, e.g. one multidegree of an iterated product. -/
structure Operation (K : Type u) [Field K] (I : Type w) [Preorder I] (n : ℕ) where
  U : Fin n → Diagram.{u,v,w} K I
  W : Diagram.{u,v,w} K I
  mul : ∀ p, MultilinearMap K (fun i => ((U i).obj p).carrier) (W.obj p).carrier
  natural : ∀ {p q} (h : p ≤ q) x,
    W.map h (mul p x) = mul q (fun i => (U i).map h (x i))

/-- One grade per input, together with a common output grade. -/
structure Window (I : Type w) [Preorder I] (n : ℕ) where
  a : Fin n → I
  c : I
  ac : ∀ i, a i ≤ c

/-- Transport all inputs to the output grade and multiply there. -/
def Operation.mixed (M : Operation.{u,v,w} K I n) (X : Window I n) : Tensor.{u,v} K n where
  U i := (M.U i).obj (X.a i)
  W := M.W.obj X.c
  mul := (M.mul X.c).compLinearMap fun i => (M.U i).map (X.ac i)

theorem Operation.mixed_apply (M : Operation.{u,v,w} K I n) (X : Window I n)
    (x : ∀ i, ((M.U i).obj (X.a i)).carrier) :
    (M.mixed X).mul x = M.mul X.c (fun i => (M.U i).map (X.ac i) (x i)) := rfl

variable {M N : Operation.{u,v,w} K I n} {X Y : Window I n}
section Maps
variable {s : I → I}

/-- A natural linear map with a fixed monotone shift. -/
structure ShiftMap (A B : Diagram.{u,v,w} K I) {s : I → I} (hs : Monotone s) where
  app : ∀ p, (A.obj p).carrier →ₗ[K] (B.obj (s p)).carrier
  comm : ∀ {p q} (h : p ≤ q) x, app q (A.map h x) = B.map (hs h) (app p x)

/-- A shifted morphism preserves the given operation. -/
structure Morphism (M N : Operation.{u,v,w} K I n) {s : I → I} (hs : Monotone s) where
  U : ∀ i, ShiftMap (M.U i) (N.U i) hs
  W : ShiftMap M.W N.W hs
  mul : ∀ p x, W.app p (M.mul p x) = N.mul (s p) (fun i => (U i).app p (x i))

/-- One composite of a pair of shifted maps equals the transition by two shifts. -/
def Returns {A B : Diagram.{u,v,w} K I} {hs : Monotone s}
    (le_s : ∀ p, p ≤ s p) (f : ShiftMap A B hs) (g : ShiftMap B A hs) : Prop :=
  ∀ p x, g.app (s p) (f.app p x) = A.map ((le_s p).trans (le_s (s p))) x

/-- Require both interleaving equations, on all input and output legs. -/
structure Interleaving (M N : Operation.{u,v,w} K I n) {s : I → I}
    (hs : Monotone s) (le_s : ∀ p, p ≤ s p) where
  f : Morphism M N hs
  g : Morphism N M hs
  fgU : ∀ i, Returns le_s (f.U i) (g.U i)
  fgW : Returns le_s f.W g.W
  gfU : ∀ i, Returns le_s (g.U i) (f.U i)
  gfW : Returns le_s g.W f.W

variable {hs : Monotone s} {le_s : ∀ p, p ≤ s p}

def Interleaving.symm (e : Interleaving M N hs le_s) : Interleaving N M hs le_s :=
  ⟨e.g, e.f, e.gfU, e.gfW, e.fgU, e.fgW⟩

/-- The inputs move forward and the output moves backward, with optional slack. -/
structure Inside (s : I → I) (X Y : Window I n) : Prop where
  a : ∀ i, s (X.a i) ≤ Y.a i
  c : s Y.c ≤ X.c

/-- The single-leg diagram chase. -/
theorem Returns.transport {A B : Diagram.{u,v,w} K I} {f : ShiftMap A B hs}
    {g : ShiftMap B A hs} (r : Returns le_s f g)
    {a u d : I} (ha : s a ≤ u) (hu : u ≤ d) (x : (A.obj a).carrier) :
    g.app d (B.map hu (B.map ha (f.app a x))) =
      A.map (((le_s a).trans (le_s (s a))).trans (hs (ha.trans hu))) x := by
  rw [B.map_comp, g.comm, r, A.map_comp]

/-- The mixed tensor on the outer window is a restriction of the mixed tensor
on the inner window. Only the input composites are needed in this direction. -/
theorem factor (f : Morphism M N hs) (g : Morphism N M hs)
    (ru : ∀ i, Returns le_s (f.U i) (g.U i))
    (h : Inside s X Y) : Restricts (M.mixed X) (N.mixed Y) := by
  refine ⟨fun i => ((N.U i).map (h.a i)).comp ((f.U i).app (X.a i)),
    (M.W.map h.c).comp (g.W.app Y.c), ?_⟩
  intro x
  change M.mul X.c (fun i => (M.U i).map (X.ac i) (x i)) =
    M.W.map h.c (g.W.app Y.c (N.mul Y.c fun i => (N.U i).map (Y.ac i)
      ((N.U i).map (h.a i) ((f.U i).app (X.a i) (x i)))))
  rw [g.mul, M.natural]
  apply congrArg (M.mul X.c)
  funext i
  rw [(ru i).transport, (M.U i).map_comp]

/-- Both tensor restrictions at the same pair of windows. -/
theorem Interleaving.restrictions (e : Interleaving M N hs le_s)
    (h : Inside s X Y) :
    Restricts (M.mixed X) (N.mixed Y) ∧ Restricts (N.mixed X) (M.mixed Y) :=
  ⟨factor e.f e.g e.fgU h, factor e.g e.f e.gfU h⟩

/-- Unshifted morphisms in both directions, inverse on every leg. -/
def Isomorphic (M N : Operation.{u,v,w} K I n) : Prop :=
  Nonempty (Interleaving M N (monotone_id : Monotone (@id I)) (fun p => le_refl p))

def ShiftMap.identity (A : Diagram.{u,v,w} K I) :
    ShiftMap A A (monotone_id : Monotone (@id I)) where
  app _ := LinearMap.id
  comm _ _ := rfl

def Morphism.identity (M : Operation.{u,v,w} K I n) :
    Morphism M M (monotone_id : Monotone (@id I)) where
  U i := ShiftMap.identity (M.U i)
  W := ShiftMap.identity M.W
  mul _ _ := rfl

def Interleaving.identity (M : Operation.{u,v,w} K I n) :
    Interleaving M M (monotone_id : Monotone (@id I)) (fun p => le_refl p) where
  f := Morphism.identity M
  g := Morphism.identity M
  fgU i p x := ((M.U i).map_id p x).symm
  fgW p x := (M.W.map_id p x).symm
  gfU i p x := ((M.U i).map_id p x).symm
  gfW p x := (M.W.map_id p x).symm

variable {q d : I → I} {hq : Monotone q} {hd : Monotone d}
  {le_q : ∀ p, p ≤ q p} {L : Operation.{u,v,w} K I n}
  {B C E : Diagram.{u,v,w} K I}

/-- Compose two shifted maps and continue to any chosen upper shift. -/
def ShiftMap.thenMap (f : ShiftMap B C hs) (k : ShiftMap C E hq)
    (hd : Monotone d) (h : ∀ p, q (s p) ≤ d p) : ShiftMap B E hd where
  app p := (E.map (h p)).comp ((k.app (s p)).comp (f.app p))
  comm := by
    intro i j hij x
    simp only [LinearMap.comp_apply, f.comm, k.comm, E.map_comp]

def Morphism.thenMap (f : Morphism M N hs) (k : Morphism N L hq)
    (hd : Monotone d) (h : ∀ p, q (s p) ≤ d p) : Morphism M L hd where
  U i := (f.U i).thenMap (k.U i) hd h
  W := f.W.thenMap k.W hd h
  mul := by
    intro p x
    simp only [ShiftMap.thenMap, LinearMap.comp_apply, f.mul, k.mul, L.natural]

/-- The return equations persist after composition, even when both composites
of shifts are only bounded above by the chosen shift. -/
theorem Returns.thenMap {f : ShiftMap B C hs} {g : ShiftMap C B hs}
    {k : ShiftMap C E hq} {l : ShiftMap E C hq}
    (hfg : Returns le_s f g) (hkl : Returns le_q k l) (hd : Monotone d)
    (le_d : ∀ p, p ≤ d p) (h : ∀ p, q (s p) ≤ d p) (h' : ∀ p, s (q p) ≤ d p) :
    Returns le_d (f.thenMap k hd h) (l.thenMap g hd h') := by
  intro p x
  unfold Returns at hfg hkl
  simp only [ShiftMap.thenMap, LinearMap.comp_apply, l.comm, hkl, g.comm, hfg, B.map_comp]

def Interleaving.thenMap (e : Interleaving M N hs le_s) (z : Interleaving N L hq le_q)
    (hd : Monotone d) (le_d : ∀ p, p ≤ d p)
    (h : ∀ p, q (s p) ≤ d p) (h' : ∀ p, s (q p) ≤ d p) :
    Interleaving M L hd le_d where
  f := e.f.thenMap z.f hd h
  g := z.g.thenMap e.g hd h'
  fgU i := (e.fgU i).thenMap (z.fgU i) hd le_d h h'
  fgW := e.fgW.thenMap z.fgW hd le_d h h'
  gfU i := (z.gfU i).thenMap (e.gfU i) hd le_d h' h
  gfW := z.gfW.thenMap e.gfW hd le_d h' h

end Maps

/-- The observable evaluated at every mixed window. -/
def profile (F : Probe.{u,v,z} K n D) (M : Operation.{u,v,w} K I n) (X : Window I n) : D :=
  F.val (M.mixed X)

theorem profile_iso (F : Probe.{u,v,z} K n D) (e : Isomorphic M N) :
    profile F M = profile F N := by
  obtain ⟨e⟩ := e
  funext X
  have h : Inside id X X := ⟨fun _ => le_rfl, le_rfl⟩
  obtain ⟨p, q⟩ := e.restrictions h
  exact le_antisymm (F.mono p) (F.mono q)

/-- Moving inputs forward and the common output backward can only increase the value. -/
theorem profile_mono (F : Probe.{u,v,z} K n D) (h : Inside id X Y) :
    profile F M X ≤ profile F M Y :=
  F.mono ((Interleaving.identity M).restrictions h).1

/-- An example of a probe, the rank of the output flattening. -/
def Tensor.outputs (T : Tensor.{u,v} K n) : Submodule K T.W.carrier :=
  Submodule.span K (Set.range T.mul)

def outputRank (K : Type u) [Field K] (n : ℕ) : Probe.{u,v,0} K n ℕ where
  val T := Module.finrank K T.outputs
  mono := by
    intro S T h
    obtain ⟨f, g, e⟩ := h
    have incl : S.outputs ≤ T.outputs.map g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact ⟨T.mul (fun i => f i (x i)), Submodule.subset_span ⟨_, rfl⟩, (e x).symm⟩
    exact (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le g T.outputs)

/-- A set-valued probe retaining exactly the preorder of restrictions. -/
def principal (K : Type u) [Field K] (n : ℕ) :
    Probe.{u,v,_} K n (Set (Tensor.{u,v} K n)) where
  val T := {R | Restricts R T}
  mono h := fun _ r => Restricts.trans r h

theorem principal_le_iff {S T : Tensor.{u,v} K n} :
    (principal K n).val S ≤ (principal K n).val T ↔ Restricts S T :=
  ⟨fun h => h (Restricts.refl S), fun h => (principal K n).mono h⟩

/-- Positive-time action with an explicit zero and addition law. -/
structure Flow (I : Type w) [Preorder I] where
  shift : ℝ≥0 → I → I
  mono : ∀ t, Monotone (shift t)
  time : ∀ p, Monotone (fun t => shift t p)
  zero : ∀ p, shift 0 p = p
  add : ∀ t r p, shift (t + r) p = shift r (shift t p)

theorem Flow.le_shift (A : Flow I) (t : ℝ≥0) (p : I) : p ≤ A.shift t p := by
  calc
    p = A.shift 0 p := (A.zero p).symm
    _ ≤ A.shift t p := A.time p zero_le

/-- The diagonal shift on a real product with the coordinatewise order. -/
def diagonal (ι : Type w) : Flow (ι → ℝ) where
  shift t p j := p j + (t : ℝ)
  mono _ _ _ h j := add_le_add_left (h j) _
  time _ _ _ h _ := add_le_add_right (NNReal.coe_mono h) _
  zero p := funext fun j => by simp
  add t r p := funext fun j => by simp [add_assoc]

variable {A : Flow I} {t r : ℝ≥0}

theorem Inside.weaken (h : Inside (A.shift t) X Y) (hr : r ≤ t) :
    Inside (A.shift r) X Y :=
  ⟨fun i => (A.time (X.a i) hr).trans (h.a i), (A.time Y.c hr).trans h.c⟩

/-- A window at the sum of the scales factors through a valid intermediate window. -/
theorem Inside.split (h : Inside (A.shift (t + r)) X Y) :
    ∃ Z, Inside (A.shift t) X Z ∧ Inside (A.shift r) Z Y := by
  have hi (i : Fin n) : A.shift r (A.shift t (X.a i)) ≤ Y.a i := by
    rw [← A.add]
    exact h.a i
  have ho : A.shift t (A.shift r Y.c) ≤ X.c := by
    rw [← A.add, add_comm]
    exact h.c
  have hz (i : Fin n) : A.shift t (X.a i) ≤ A.shift r Y.c :=
    (A.le_shift r _).trans ((hi i).trans ((Y.ac i).trans (A.le_shift r Y.c)))
  exact ⟨⟨fun i => A.shift t (X.a i), A.shift r Y.c, hz⟩,
    ⟨fun _ => le_rfl, ho⟩, ⟨hi, le_rfl⟩⟩

/-- Two-sided erosion of entire profiles at one fixed scale. -/
def Erodes (A : Flow I) (t : ℝ≥0) (P Q : Window I n → D) : Prop :=
  ∀ ⦃X Y⦄, Inside (A.shift t) X Y → P X ≤ Q Y ∧ Q X ≤ P Y

variable {P Q R : Window I n → D}

theorem Erodes.symm (h : Erodes A t P Q) : Erodes A t Q P :=
  fun _ _ k => (h k).symm

theorem Erodes.weaken (h : Erodes A t P Q) (ht : t ≤ r) : Erodes A r P Q :=
  fun _ _ k => h (k.weaken ht)

theorem Erodes.trans (h : Erodes A t P Q) (k : Erodes A r Q R) :
    Erodes A (t + r) P R := by
  intro X Y hXY
  constructor
  · obtain ⟨Z, hx, hy⟩ := hXY.split
    exact (h hx).1.trans (k hy).1
  · rw [add_comm] at hXY
    obtain ⟨Z, hx, hy⟩ := hXY.split
    exact (k hx).2.trans (h hy).2

/-- The zero-scale comparison along all nested windows requires a monotone profile. -/
def WindowMonotone (P : Window I n → D) : Prop := ∀ ⦃X Y⦄, Inside id X Y → P X ≤ P Y

theorem WindowMonotone.zero (h : WindowMonotone P) (A : Flow I) : Erodes A 0 P P := by
  intro X Y k
  rw [show A.shift 0 = id from funext A.zero] at k
  exact ⟨h k, h k⟩

/-- Attainment is not built into either distance. The infimum of an empty
set of scales is infinity. -/
def cost (S : ℝ≥0 → Prop) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : S t, (t : ℝ≥0∞)

theorem cost_le {S : ℝ≥0 → Prop} (h : S t) : cost S ≤ (t : ℝ≥0∞) :=
  iInf_le_of_le t (iInf_le_of_le h le_rfl)

theorem cost_mono {S T : ℝ≥0 → Prop} (h : ∀ t, T t → S t) : cost S ≤ cost T :=
  le_iInf fun t => le_iInf fun k => cost_le (h t k)

theorem cost_triangle {S T U : ℝ≥0 → Prop}
    (h : ∀ t r, S t → T r → U (t + r)) : cost U ≤ cost S + cost T := by
  unfold cost
  rw [ENNReal.iInf_add]
  refine le_iInf fun t => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun ht => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun r => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hr => ?_
  rw [← ENNReal.coe_add]
  exact cost_le (h t r ht hr)

/-- Extended erosion distance. It is a pseudometric on monotone profiles. -/
def dE (A : Flow I) (P Q : Window I n → D) : ℝ≥0∞ := cost (fun t => Erodes A t P Q)

theorem dE_symm (A : Flow I) (P Q : Window I n → D) : dE A P Q = dE A Q P :=
  le_antisymm (cost_mono (fun _ h => Erodes.symm h)) (cost_mono (fun _ h => Erodes.symm h))

theorem dE_triangle (A : Flow I) (P Q R : Window I n → D) :
    dE A P R ≤ dE A P Q + dE A Q R :=
  cost_triangle fun _ _ h k => Erodes.trans h k

theorem dE_self (A : Flow I) (h : WindowMonotone P) : dE A P P = 0 :=
  le_antisymm ((cost_le (S := fun t => Erodes A t P P) (h.zero A)).trans_eq ENNReal.coe_zero)
    zero_le

/-- Interleaving distance in the category of operations and operation-preserving maps. -/
def dI (A : Flow I) (M N : Operation.{u,v,w} K I n) : ℝ≥0∞ :=
  cost (fun t => Nonempty (Interleaving M N (A.mono t) (A.le_shift t)))

theorem dI_symm (A : Flow I) (M N : Operation.{u,v,w} K I n) :
    dI A M N = dI A N M :=
  le_antisymm (cost_mono (fun _ h => h.map Interleaving.symm))
    (cost_mono (fun _ h => h.map Interleaving.symm))

theorem dI_iso (A : Flow I) (h : Isomorphic M N) : dI A M N = 0 := by
  obtain ⟨e⟩ := h
  apply le_antisymm _ zero_le
  rw [← ENNReal.coe_zero]
  apply cost_le
  exact ⟨e.thenMap (Interleaving.identity N) (A.mono 0) (A.le_shift 0)
    (A.le_shift 0) (A.le_shift 0)⟩

theorem dI_self (A : Flow I) (M : Operation.{u,v,w} K I n) : dI A M M = 0 :=
  dI_iso A ⟨Interleaving.identity M⟩

theorem dI_triangle (A : Flow I) (M N L : Operation.{u,v,w} K I n) :
    dI A M L ≤ dI A M N + dI A N L := by
  apply cost_triangle
  rintro t r ⟨e⟩ ⟨z⟩
  refine ⟨e.thenMap z (A.mono (t + r)) (A.le_shift (t + r))
    (fun p => (A.add t r p).symm.le) ?_⟩
  intro p
  rw [← A.add, add_comm]

theorem interleaving_erosion (F : Probe.{u,v,z} K n D)
    (e : Interleaving M N (A.mono t) (A.le_shift t)) :
    Erodes A t (profile F M) (profile F N) := by
  intro X Y h
  obtain ⟨p, q⟩ := e.restrictions h
  exact ⟨F.mono p, F.mono q⟩

/-- Stability in extended distances, including nonattainment and infinite distance. -/
theorem stability (A : Flow I) (F : Probe.{u,v,z} K n D)
    (M N : Operation.{u,v,w} K I n) :
    dE A (profile F M) (profile F N) ≤ dI A M N := by
  apply cost_mono
  rintro t ⟨e⟩
  exact interleaving_erosion F e

section Diagonal
variable {ι : Type w} {X Y : Window (ι → ℝ) n}

/-- Every input has enough room for the outward and return shifts. -/
def Fits (t : ℝ≥0) (X : Window (ι → ℝ) n) : Prop :=
  ∀ i j, X.a i j + (t : ℝ) + (t : ℝ) ≤ X.c j

/-- The exact inner window, with inputs shifted by t and output shifted by -t. -/
def inner (X : Window (ι → ℝ) n) (t : ℝ≥0) (h : Fits t X) : Window (ι → ℝ) n where
  a i j := X.a i j + (t : ℝ)
  c j := X.c j - (t : ℝ)
  ac i j := le_sub_iff_add_le.mpr (h i j)

theorem inside_inner (h : Fits t X) : Inside ((diagonal ι).shift t) X (inner X t h) :=
  ⟨fun _ => le_rfl, fun j => (sub_add_cancel (X.c j) (t : ℝ)).le⟩

theorem Inside.fits (h : Inside ((diagonal ι).shift t) X Y) : Fits t X :=
  fun i j => (add_le_add_left ((h.a i j).trans (Y.ac i j)) (t : ℝ)).trans (h.c j)

theorem Inside.inner (h : Inside ((diagonal ι).shift t) X Y) :
    Inside id (TensorTDA.inner X t h.fits) Y :=
  ⟨h.a, fun j => le_sub_iff_add_le.mpr (h.c j)⟩

/-- For monotone profiles the version allowing slack agrees with the usual
test on just the exact inner windows. -/
theorem erodes_iff_inner {P Q : Window (ι → ℝ) n → D}
    (hp : WindowMonotone P) (hq : WindowMonotone Q) :
    Erodes (diagonal ι) t P Q ↔
      ∀ X (h : Fits t X), P X ≤ Q (inner X t h) ∧ Q X ≤ P (inner X t h) := by
  constructor
  · exact fun e _ h => e (inside_inner h)
  · intro e X Y h
    obtain ⟨p, q⟩ := e X h.fits
    exact ⟨p.trans (hq h.inner), q.trans (hp h.inner)⟩

theorem diagonal_restrictions {M N : Operation.{u,v,w} K (ι → ℝ) n}
    (e : Interleaving M N ((diagonal ι).mono t) ((diagonal ι).le_shift t))
    (h : Fits t X) :
    Restricts (M.mixed X) (N.mixed (inner X t h)) ∧
    Restricts (N.mixed X) (M.mixed (inner X t h)) :=
  e.restrictions (inside_inner h)

/-- Two inputs and one output, allowing incomparable input grades. -/
theorem binary_erosion {M N : Operation.{u,v,w} K (ι → ℝ) 2}
    (F : Probe.{u,v,z} K 2 D)
    (e : Interleaving M N ((diagonal ι).mono t) ((diagonal ι).le_shift t))
    (X : Window (ι → ℝ) 2) (h : Fits t X) :
    profile F M X ≤ profile F N (inner X t h) ∧
    profile F N X ≤ profile F M (inner X t h) :=
  interleaving_erosion F e (inside_inner h)

/-- Three independent input grades, one common output grade. -/
theorem ternary_erosion {M N : Operation.{u,v,w} K (ι → ℝ) 3}
    (F : Probe.{u,v,z} K 3 D)
    (e : Interleaving M N ((diagonal ι).mono t) ((diagonal ι).le_shift t))
    (X : Window (ι → ℝ) 3) (h : Fits t X) :
    profile F M X ≤ profile F N (inner X t h) ∧
    profile F N X ≤ profile F M (inner X t h) :=
  interleaving_erosion F e (inside_inner h)
end Diagonal

section Universality

/-- For any upward-closed family of acceptable scales, a strict bound on
the infimum guarantees a witness at that scale. -/
theorem cost_lt_accept {S : ℝ≥0 → Prop} (mono : ∀ {s t}, s ≤ t → S s → S t)
    (h : cost S < (t : ℝ≥0∞)) : S t := by
  by_contra k
  exact (not_le_of_gt h) (le_iInf fun r => le_iInf fun hr =>
    ENNReal.coe_le_coe.mpr (le_of_not_gt fun hrt => k (mono hrt.le hr)))

/-- Supremum and simultaneous testing agree, even for infinitely many tests
whose individual infima may not be attained. -/
theorem cost_forall {J : Type*} (S : J → ℝ≥0 → Prop)
    (mono : ∀ i, ∀ {s t}, s ≤ t → S i s → S i t) :
    cost (fun r => ∀ i, S i r) = ⨆ i, cost (S i) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨r, lo, hi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have ok : ∀ i, S i r := fun i => cost_lt_accept (mono i)
      ((le_iSup (fun j => cost (S j)) i).trans_lt lo)
    exact (not_le_of_gt hi) (cost_le (S := fun t => ∀ i, S i t) ok)
  · exact iSup_le fun i => cost_mono fun _ h => h i

/-- A failure at scale t yields a non-strict lower bound, since an
acceptable infimum need not be attained. -/
theorem obstruction (h : Inside (A.shift t) X Y) (bad : ¬ P X ≤ Q Y) :
    (t : ℝ≥0∞) ≤ dE A P Q := by
  apply le_of_not_gt
  intro k
  have e : Erodes A t P Q :=
    cost_lt_accept (S := fun s => Erodes A s P Q) (fun h e => e.weaken h) k
  exact bad (e h).1

theorem probe_obstruction (F : Probe.{u,v,z} K n D) (h : Inside (A.shift t) X Y)
    (bad : ¬ profile F M X ≤ profile F N Y) : (t : ℝ≥0∞) ≤ dI A M N :=
  (obstruction h bad).trans (stability A F M N)

/-- The strongest distance obtained by pointwise restriction-monotone tests. -/
def dR (A : Flow I) (M N : Operation.{u,v,w} K I n) : ℝ≥0∞ :=
  dE A (profile (principal K n) M) (profile (principal K n) N)

theorem dR_stability (A : Flow I) (M N : Operation.{u,v,w} K I n) :
    dR A M N ≤ dI A M N := stability A (principal K n) M N

theorem probe_bound (A : Flow I) (F : Probe.{u,v,z} K n D)
    (M N : Operation.{u,v,w} K I n) :
    dE A (profile F M) (profile F N) ≤ dR A M N := by
  apply cost_mono
  intro t h X Y k
  obtain ⟨p, q⟩ := h k
  exact ⟨F.mono (principal_le_iff.mp p), F.mono (principal_le_iff.mp q)⟩

/-- One yes/no query, asking whether a specified tensor can be obtained. -/
def asks (T : Tensor.{u,v} K n) : Probe.{u,v,0} K n Prop where
  val S := Restricts T S
  mono h := fun r => Restricts.trans r h

/-- A test family need only contain representatives of the observed tensors
up to mutual restriction. No requirement is imposed on unobserved tensors. -/
def Covers {J : Type*} (B : J → Tensor.{u,v} K n) (M : Operation.{u,v,w} K I n) : Prop :=
  ∀ X, ∃ j, Restricts (B j) (M.mixed X) ∧ Restricts (M.mixed X) (B j)

theorem principal_erosion_iff {J : Type*} {B : J → Tensor.{u,v} K n}
    (hm : Covers B M) (hn : Covers B N) :
    Erodes A t (profile (principal K n) M) (profile (principal K n) N) ↔
    ∀ j, Erodes A t (profile (asks (B j)) M) (profile (asks (B j)) N) := by
  constructor
  · intro h j X Y k
    obtain ⟨p, q⟩ := h k
    exact ⟨fun r => p r, fun r => q r⟩
  · intro h X Y k
    obtain ⟨i, hi, hi'⟩ := hm X
    obtain ⟨j, hj, hj'⟩ := hn X
    exact ⟨principal_le_iff.mpr (hi'.trans ((h i k).1 hi)),
      principal_le_iff.mpr (hj'.trans ((h j k).2 hj))⟩

theorem dR_eq_sup_cover (A : Flow I) {J : Type*} {B : J → Tensor.{u,v} K n}
    (hm : Covers B M) (hn : Covers B N) :
    dR A M N = ⨆ j, dE A (profile (asks (B j)) M) (profile (asks (B j)) N) := by
  unfold dR dE
  simp only [principal_erosion_iff hm hn]
  exact cost_forall _ fun _ _ _ h k => Erodes.weaken k h

/-- Boolean queries alone realize the universal bound as a supremum. -/
theorem dR_eq_sup (A : Flow I) (M N : Operation.{u,v,w} K I n) :
    dR A M N = ⨆ T, dE A (profile (asks T) M) (profile (asks T) N) := by
  exact dR_eq_sup_cover A (B := id)
    (fun X => ⟨M.mixed X, Restricts.refl _, Restricts.refl _⟩)
    (fun X => ⟨N.mixed X, Restricts.refl _, Restricts.refl _⟩)

/-- With a finite nonempty cover, one Boolean query realizes the full value.
The maximizing query may depend on the pair of diagrams. -/
theorem dR_single_query (A : Flow I) {J : Type*} [Finite J] [Nonempty J]
    {B : J → Tensor.{u,v} K n} (hm : Covers B M) (hn : Covers B N) :
    ∃ j, dR A M N = dE A (profile (asks (B j)) M) (profile (asks (B j)) N) := by
  let e (j : J) := dE A (profile (asks (B j)) M) (profile (asks (B j)) N)
  obtain ⟨j, hj⟩ := Finite.exists_max e
  rw [dR_eq_sup_cover A hm hn]
  exact ⟨j, le_antisymm (iSup_le hj) (le_iSup e j)⟩

end Universality

section Sharpness

variable [NeZero n]

/-- Every transition across the two shifts is zero. -/
def Diagram.dies (B : Diagram.{u,v,w} K I) (A : Flow I) (t : ℝ≥0) : Prop :=
  ∀ p x, B.map ((A.le_shift t p).trans (A.le_shift t (A.shift t p))) x = 0

def Operation.dies (M : Operation.{u,v,w} K I n) (A : Flow I) (t : ℝ≥0) : Prop :=
  (∀ i, (M.U i).dies A t) ∧ M.W.dies A t

def ShiftMap.zero (B C : Diagram.{u,v,w} K I) (A : Flow I) (t : ℝ≥0) :
    ShiftMap B C (A.mono t) where
  app _ := 0
  comm _ _ := (map_zero _).symm

/-- This uses positive arity. The category does not require preservation of a unit. -/
def Morphism.zero (M N : Operation.{u,v,w} K I n) (A : Flow I) (t : ℝ≥0) :
    Morphism M N (A.mono t) where
  U i := ShiftMap.zero (M.U i) (N.U i) A t
  W := ShiftMap.zero M.W N.W A t
  mul p _ := (N.mul (A.shift t p)).map_zero.symm

def Interleaving.byZero (hm : M.dies A t) (hn : N.dies A t) :
    Interleaving M N (A.mono t) (A.le_shift t) where
  f := Morphism.zero M N A t
  g := Morphism.zero N M A t
  fgU i p x := (hm.1 i p x).symm
  fgW p x := (hm.2 p x).symm
  gfU i p x := (hn.1 i p x).symm
  gfW p x := (hn.2 p x).symm

/-- A reusable equality criterion. The outer/inner witnesses may vary with r.
The strict lower-scale condition avoids assuming failure at the threshold itself. -/
theorem exact_at (F : Probe.{u,v,z} K n D) (hm : M.dies A t) (hn : N.dies A t)
    (fail : ∀ r < t, ∃ X Y, Inside (A.shift r) X Y ∧ ¬ profile F M X ≤ profile F N Y) :
    dE A (profile F M) (profile F N) = (t : ℝ≥0∞) ∧
    dR A M N = (t : ℝ≥0∞) ∧ dI A M N = (t : ℝ≥0∞) := by
  have lb : (t : ℝ≥0∞) ≤ dE A (profile F M) (profile F N) := by
    refine le_iInf fun r => le_iInf fun hr => ENNReal.coe_le_coe.mpr (le_of_not_gt ?_)
    intro h
    obtain ⟨X, Y, k, bad⟩ := fail r h
    exact bad (hr k).1
  have ub : dI A M N ≤ (t : ℝ≥0∞) := by
    apply cost_le
    exact ⟨Interleaving.byZero hm hn⟩
  have p := probe_bound A F M N
  have q := dR_stability A M N
  exact ⟨le_antisymm (p.trans (q.trans ub)) lb, le_antisymm (q.trans ub) (lb.trans p),
    le_antisymm ub (lb.trans (p.trans q))⟩
end Sharpness

section Padding

/-- A constant module with identity transition maps. -/
def Space.constant (V : Space.{u,v} K) (I : Type w) [Preorder I] : Diagram.{u,v,w} K I where
  obj _ := V
  map _ := LinearMap.id
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def Tensor.constant (T : Tensor.{u,v} K n) (I : Type w) [Preorder I] :
    Operation.{u,v,w} K I n where
  U i := (T.U i).constant I
  W := T.W.constant I
  mul _ := T.mul
  natural _ _ := rfl

theorem Tensor.constant_mixed (T : Tensor.{u,v} K n) (X : Window I n) :
    (T.constant I).mixed X = T := rfl

/-- Enlarge the output by one permanent, unused dimension. -/
def Tensor.pad (T : Tensor.{u,u} K n) : Tensor.{u,u} K n where
  U := T.U
  W := { carrier := T.W.carrier × K }
  mul := (LinearMap.inl K T.W.carrier K).compMultilinearMap T.mul

theorem Tensor.pad_equiv (T : Tensor.{u,u} K n) :
    Restricts T T.pad ∧ Restricts T.pad T :=
  ⟨⟨fun _ => LinearMap.id, LinearMap.fst K T.W.carrier K, fun _ => rfl⟩,
   ⟨fun _ => LinearMap.id, LinearMap.inl K T.W.carrier K, fun _ => rfl⟩⟩

theorem pad_invisible (A : Flow I) (T : Tensor.{u,u} K n) :
    dR A (T.constant I) (T.pad.constant I) = 0 := by
  have e : profile (principal K n) (T.constant I) =
      profile (principal K n) (T.pad.constant I) := by
    funext X
    unfold profile
    rw [Tensor.constant_mixed, Tensor.constant_mixed]
    exact le_antisymm (principal_le_iff.mpr T.pad_equiv.1) (principal_le_iff.mpr T.pad_equiv.2)
  unfold dR
  rw [e]
  exact dE_self A (fun _ _ k => profile_mono _ k)

/-- Even all restriction-monotone tests taken together can miss an infinite
gap. A pointwise dimension test detects the extra output direction. -/
theorem pad_obstruction [Nonempty I] (A : Flow I) (T : Tensor.{u,u} K n) :
    dR A (T.constant I) (T.pad.constant I) = 0 ∧
    dI A (T.constant I) (T.pad.constant I) = ∞ := by
  refine ⟨pad_invisible A T, top_unique ?_⟩
  refine le_iInf fun r => le_iInf fun h => ?_
  obtain ⟨e⟩ := h
  obtain ⟨p⟩ := ‹Nonempty I›
  have hinj : Function.Injective (e.g.W.app p) :=
    Function.LeftInverse.injective (g := e.f.W.app (A.shift r p)) (e.gfW p)
  have dim : Module.finrank K (T.W.carrier × K) ≤ Module.finrank K T.W.carrier :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_self] at dim
  exact (Nat.not_succ_le_self _ dim).elim

end Padding

section Joint

/-!
## Joint annihilation at multiple outputs

Freeze the other inputs at arbitrary global sections. Retain an input in the
chosen slot if every resulting product dies along every selected output arrow.
The resulting subspaces are natural in the base grade. To transfer them across
an interleaving we lift the other sections using the reverse interleaving map.
-/

variable {J : Type*} {B C : Diagram.{u,v,w} K I}

/-- A family of monotone output offsets, each above the identity. -/
structure Offsets (I : Type w) [Preorder I] (J : Type*) where
  atGrade : J → I → I
  mono : ∀ j, Monotone (atGrade j)
  le : ∀ j p, p ≤ atGrade j p

/-- A compatible family over the entire diagram. -/
structure Global (B : Diagram.{u,v,w} K I) where
  val : ∀ p, (B.obj p).carrier
  comm : ∀ {p q} (h : p ≤ q), B.map h (val p) = val q

def observations (M : Operation.{u,v,w} K I n) (p : I)
    (z : ∀ k, Global (M.U k)) (i : Fin n) (x : ((M.U i).obj p).carrier) :
    (M.W.obj p).carrier :=
  M.mul p (Function.update (fun k => (z k).val p) i x)

theorem obs_natural (M : Operation.{u,v,w} K I n) {p q : I}
    (h : p ≤ q) (z : ∀ k, Global (M.U k)) (i : Fin n) (x : ((M.U i).obj p).carrier) :
    M.W.map h (observations M p z i x) =
      observations M q z i ((M.U i).map h x) := by
  unfold observations
  rw [M.natural]
  apply congrArg (M.mul q)
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hk, Global.comm]

/-- The intersection of the kernels indexed by the offsets and the sections. -/
def jointSpace (M : Operation.{u,v,w} K I n) (H : Offsets I J) (i : Fin n)
    (p : I) : Submodule K ((M.U i).obj p).carrier where
  carrier := {x | ∀ j z, M.W.map (H.le j p) (observations M p z i x) = 0}
  zero_mem' := by
    intro j z
    unfold observations
    rw [(M.mul p).map_update_zero, map_zero]
  add_mem' := by
    intro x y hx hy j z
    have a := hx j z
    have b := hy j z
    unfold observations at a b ⊢
    rw [(M.mul p).map_update_add, map_add, a, b, add_zero]
  smul_mem' := by
    intro k x hx j z
    have a := hx j z
    unfold observations at a ⊢
    rw [(M.mul p).map_update_smul, map_smul, a, smul_zero]

theorem jointSpace_map (M : Operation.{u,v,w} K I n) (H : Offsets I J) (i : Fin n)
    {p q : I} (h : p ≤ q) (x : ((M.U i).obj p).carrier)
    (hx : x ∈ jointSpace M H i p) : (M.U i).map h x ∈ jointSpace M H i q := by
  intro j z
  rw [← obs_natural, M.W.map_comp]
  have k := congrArg (M.W.map (H.mono j h)) (hx j z)
  rw [M.W.map_comp, map_zero] at k
  exact k

/-- Keep each joint annihilator with its inherited transition maps. -/
def joint (M : Operation.{u,v,w} K I n) (H : Offsets I J) (i : Fin n) :
    Diagram.{u,v,w} K I where
  obj p := { carrier := ↥(jointSpace M H i p) }
  map h := ((M.U i).map h).restrict (jointSpace_map M H i h)
  map_id p x := Subtype.ext ((M.U i).map_id p x.val)
  map_comp h k x := Subtype.ext ((M.U i).map_comp h k x.val)

variable {s b : I → I} {hs : Monotone s} {le_s : ∀ p, p ≤ s p}

/-- A monotone earlier grade suffices. Exact inverse shifts are unnecessary. -/
def liftSection (g : ShiftMap C B hs) (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p)
    (z : Global C) : Global B where
  val p := B.map (lo p) (g.app (b p) (z.val (b p)))
  comm := by
    intro p q h
    rw [← z.comm (hb h), g.comm, B.map_comp, B.map_comp]

theorem push_lift {f : ShiftMap B C hs} {g : ShiftMap C B hs}
    (k : Returns le_s g f) (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p)
    (z : Global C) (p : I) :
    f.app p ((liftSection g hb lo z).val p) = z.val (s p) := by
  change f.app p (B.map (lo p) (g.app (b p) (z.val (b p)))) = _
  rw [f.comm, k, C.map_comp, z.comm]

theorem obs_lift (e : Interleaving M N hs le_s) (hb : Monotone b)
    (lo : ∀ p, s (b p) ≤ p) (z : ∀ k, Global (N.U k)) (p : I)
    (i : Fin n) (x : ((M.U i).obj p).carrier) :
    e.f.W.app p (observations M p (fun k => liftSection (e.g.U k) hb lo (z k)) i x) =
      observations N (s p) z i ((e.f.U i).app p x) := by
  unfold observations
  rw [e.f.mul]
  apply congrArg (N.mul (s p))
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hk]
    exact push_lift (e.gfU k) hb lo (z k) p

theorem jointSpace_shift (e : Interleaving M N hs le_s) (H : Offsets I J)
    (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p)
    (cmp : ∀ j p, s (H.atGrade j p) ≤ H.atGrade j (s p))
    (i : Fin n) (p : I) (x : ((M.U i).obj p).carrier)
    (hx : x ∈ jointSpace M H i p) : (e.f.U i).app p x ∈ jointSpace N H i (s p) := by
  intro j z
  rw [← obs_lift e hb lo]
  have k := congrArg (e.f.W.app (H.atGrade j p))
    (hx j (fun a => liftSection (e.g.U a) hb lo (z a)))
  rw [e.f.W.comm, map_zero] at k
  have v := congrArg (N.W.map (cmp j p)) k
  rw [N.W.map_comp, map_zero] at v
  exact v

def jointShift (e : Interleaving M N hs le_s) (H : Offsets I J)
    (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p)
    (cmp : ∀ j p, s (H.atGrade j p) ≤ H.atGrade j (s p)) (i : Fin n) :
    ShiftMap (joint M H i) (joint N H i) hs where
  app p := ((e.f.U i).app p).restrict (jointSpace_shift e H hb lo cmp i p)
  comm h x := Subtype.ext ((e.f.U i).comm h x.val)

/-- The ordinary vector-space interleaving, with the same equations as each
leg of an operation interleaving. -/
def Interleaved (B C : Diagram.{u,v,w} K I) {s : I → I} (hs : Monotone s)
    (le_s : ∀ p, p ≤ s p) : Prop :=
  ∃ (f : ShiftMap B C hs) (g : ShiftMap C B hs), Returns le_s f g ∧ Returns le_s g f

theorem joint_interleaving (e : Interleaving M N hs le_s) (H : Offsets I J)
    (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p)
    (cmp : ∀ j p, s (H.atGrade j p) ≤ H.atGrade j (s p)) (i : Fin n) :
    Interleaved (joint M H i) (joint N H i) hs le_s :=
  ⟨jointShift e H hb lo cmp i, jointShift e.symm H hb lo cmp i,
    fun p x => Subtype.ext (e.fgU i p x.val), fun p x => Subtype.ext (e.gfU i p x.val)⟩

def moduleDistance (A : Flow I) (B C : Diagram.{u,v,w} K I) : ℝ≥0∞ :=
  cost (fun t => Interleaved B C (A.mono t) (A.le_shift t))

theorem Interleaved.symm (h : Interleaved B C hs le_s) : Interleaved C B hs le_s := by
  obtain ⟨f, g, a, k⟩ := h
  exact ⟨g, f, k, a⟩

theorem moduleDistance_symm (A : Flow I) (B C : Diagram.{u,v,w} K I) :
    moduleDistance A B C = moduleDistance A C B :=
  le_antisymm (cost_mono (fun _ h => Interleaved.symm h))
    (cost_mono (fun _ h => Interleaved.symm h))

/-- For every smaller shift, exhibit a surviving source fiber too large
to pass through the proposed intermediate fiber. -/
theorem module_lower (A : Flow I) (B C : Diagram.{u,v,w} K I) (t : ℝ≥0)
    (witness : ∀ r < t, ∃ p,
      Function.Injective (B.map ((A.le_shift r p).trans (A.le_shift r (A.shift r p)))) ∧
        Module.finrank K (C.obj (A.shift r p)).carrier < Module.finrank K (B.obj p).carrier) :
    (t : ℝ≥0∞) ≤ moduleDistance A B C := by
  refine le_iInf fun r => le_iInf fun h => ENNReal.coe_le_coe.mpr (le_of_not_gt ?_)
  intro hrt
  obtain ⟨p, hinj, hdim⟩ := witness r hrt
  obtain ⟨f, g, hfg, _⟩ := h
  have hf : Function.Injective (f.app p) := by
    intro x y eq
    apply hinj
    rw [← hfg, ← hfg, eq]
  exact (not_le_of_gt hdim) (LinearMap.finrank_le_finrank_of_injective hf)

theorem joint_stability (A : Flow I) (H : Offsets I J)
    (back : ∀ t, ∃ b : I → I, Monotone b ∧ ∀ p, A.shift t (b p) ≤ p)
    (cmp : ∀ t j p, A.shift t (H.atGrade j p) ≤ H.atGrade j (A.shift t p))
    (i : Fin n) (M N : Operation.{u,v,w} K I n) :
    moduleDistance A (joint M H i) (joint N H i) ≤ dI A M N := by
  apply cost_mono
  rintro t ⟨e⟩
  obtain ⟨b, hb, lo⟩ := back t
  exact joint_interleaving e H hb lo (cmp t) i

variable {ι : Type w}

/-- Any family of nonnegative vectors defines fixed output shifts. -/
def translationOffsets (d : J → ι → ℝ≥0) : Offsets (ι → ℝ) J where
  atGrade j p a := p a + (d j a : ℝ)
  mono _ _ _ h a := add_le_add_left (h a) _
  le _ _ _ := le_add_of_nonneg_right (NNReal.coe_nonneg _)

theorem joint_diagonal (d : J → ι → ℝ≥0) (i : Fin n)
    (M N : Operation.{u,v,w} K (ι → ℝ) n) :
    moduleDistance (diagonal ι) (joint M (translationOffsets d) i)
      (joint N (translationOffsets d) i) ≤ dI (diagonal ι) M N := by
  apply joint_stability
  · intro t
    exact ⟨fun p a => p a - (t : ℝ), fun _ _ h a => sub_le_sub (h a) le_rfl,
      fun p a => (sub_add_cancel (p a) (t : ℝ)).le⟩
  · intro t j p a
    exact (add_right_comm (p a) (d j a : ℝ) (t : ℝ)).le

end Joint

section Anchored

/-!
## Annihilation against classes from a finite anchor

If all global sections vanish, a fixed source grade b still supplies tests at
every p ≥ b. Reverse the order in b, retain the usual order in p, and shift
the endpoints outwards. This makes the reverse interleaving map available at
the earlier source grade, without choosing representatives in an image.
-/

variable {J : Type*}

structure Anchor (I : Type w) [Preorder I] where
  b : I
  p : I
  bp : b ≤ p

instance : Preorder (Anchor I) where
  le X Y := Y.b ≤ X.b ∧ X.p ≤ Y.p
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩

theorem Anchor.ext {X Y : Anchor I} (h : X.b = Y.b) (k : X.p = Y.p) : X = Y := by
  cases X
  cases Y
  congr

def localObservations (M : Operation.{u,v,w} K I n) (X : Anchor I)
    (z : ∀ k, ((M.U k).obj X.b).carrier) (i : Fin n) (x : ((M.U i).obj X.p).carrier) :
    (M.W.obj X.p).carrier :=
  M.mul X.p (Function.update (fun k => (M.U k).map X.bp (z k)) i x)

/-- The tests at a smaller anchor transport to all tests at the later target
that are needed for naturality. -/
theorem local_obs_natural (M : Operation.{u,v,w} K I n) {X Y : Anchor I}
    (h : X ≤ Y) (z : ∀ k, ((M.U k).obj Y.b).carrier) (i : Fin n)
    (x : ((M.U i).obj X.p).carrier) :
    M.W.map h.2 (localObservations M X (fun k => (M.U k).map h.1 (z k)) i x) =
      localObservations M Y z i ((M.U i).map h.2 x) := by
  unfold localObservations
  rw [M.natural]
  apply congrArg (M.mul Y.p)
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hk, Diagram.map_comp]

def anchorSpace (M : Operation.{u,v,w} K I n) (H : Offsets I J) (i : Fin n)
    (X : Anchor I) : Submodule K ((M.U i).obj X.p).carrier where
  carrier := {x | ∀ j z, M.W.map (H.le j X.p) (localObservations M X z i x) = 0}
  zero_mem' := by
    intro j z
    unfold localObservations
    rw [(M.mul X.p).map_update_zero, map_zero]
  add_mem' := by
    intro x y hx hy j z
    have a := hx j z
    have b := hy j z
    unfold localObservations at a b ⊢
    rw [(M.mul X.p).map_update_add, map_add, a, b, add_zero]
  smul_mem' := by
    intro k x hx j z
    have a := hx j z
    unfold localObservations at a ⊢
    rw [(M.mul X.p).map_update_smul, map_smul, a, smul_zero]

theorem anchorSpace_map (M : Operation.{u,v,w} K I n) (H : Offsets I J) (i : Fin n)
    {X Y : Anchor I} (h : X ≤ Y) (x : ((M.U i).obj X.p).carrier)
    (hx : x ∈ anchorSpace M H i X) : (M.U i).map h.2 x ∈ anchorSpace M H i Y := by
  intro j z
  rw [← local_obs_natural M h, M.W.map_comp]
  have k := congrArg (M.W.map (H.mono j h.2))
    (hx j (fun a => (M.U a).map h.1 (z a)))
  rw [M.W.map_comp, map_zero] at k
  exact k

def anchored (M : Operation.{u,v,w} K I n) (H : Offsets I J) (i : Fin n) :
    Diagram.{u,v,w} K (Anchor I) where
  obj X := { carrier := ↥(anchorSpace M H i X) }
  map h := ((M.U i).map h.2).restrict (anchorSpace_map M H i h)
  map_id X x := Subtype.ext ((M.U i).map_id X.p x.val)
  map_comp h k x := Subtype.ext ((M.U i).map_comp h.2 k.2 x.val)

variable {s b : I → I} {hs : Monotone s} {le_s : ∀ p, p ≤ s p}

def expand (le_s : ∀ p, p ≤ s p) (lo : ∀ p, s (b p) ≤ p)
    (X : Anchor I) : Anchor I where
  b := b X.b
  p := s X.p
  bp := (le_s _).trans ((lo X.b).trans (X.bp.trans (le_s X.p)))

theorem expand_mono (hs : Monotone s) (le_s : ∀ p, p ≤ s p)
    (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p) : Monotone (expand le_s lo) :=
  fun _ _ h => ⟨hb h.1, hs h.2⟩

theorem le_expand (le_s : ∀ p, p ≤ s p) (lo : ∀ p, s (b p) ≤ p)
    (X : Anchor I) : X ≤ expand le_s lo X :=
  ⟨(le_s _).trans (lo X.b), le_s X.p⟩

theorem local_obs_lift (e : Interleaving M N hs le_s)
    (lo : ∀ p, s (b p) ≤ p) (X : Anchor I) (z : ∀ k, ((N.U k).obj (b X.b)).carrier)
    (i : Fin n) (x : ((M.U i).obj X.p).carrier) :
    e.f.W.app X.p (localObservations M X
      (fun k => (M.U k).map (lo X.b) ((e.g.U k).app (b X.b) (z k))) i x) =
      localObservations N (expand le_s lo X) z i ((e.f.U i).app X.p x) := by
  unfold localObservations
  rw [e.f.mul]
  apply congrArg (N.mul (s X.p))
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hk]
    rw [(e.f.U k).comm, (e.f.U k).comm, e.gfU k, (N.U k).map_comp, (N.U k).map_comp]
    rfl

theorem anchorSpace_shift (e : Interleaving M N hs le_s) (H : Offsets I J)
    (lo : ∀ p, s (b p) ≤ p) (cmp : ∀ j p, s (H.atGrade j p) ≤ H.atGrade j (s p))
    (i : Fin n) (X : Anchor I) (x : ((M.U i).obj X.p).carrier)
    (hx : x ∈ anchorSpace M H i X) :
    (e.f.U i).app X.p x ∈ anchorSpace N H i (expand le_s lo X) := by
  intro j z
  rw [← local_obs_lift e lo]
  have k := congrArg (e.f.W.app (H.atGrade j X.p))
    (hx j (fun a => (M.U a).map (lo X.b) ((e.g.U a).app (b X.b) (z a))))
  rw [e.f.W.comm, map_zero] at k
  have v := congrArg (N.W.map (cmp j X.p)) k
  rw [N.W.map_comp, map_zero] at v
  exact v

def anchoredShift (e : Interleaving M N hs le_s) (H : Offsets I J)
    (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p)
    (cmp : ∀ j p, s (H.atGrade j p) ≤ H.atGrade j (s p)) (i : Fin n) :
    ShiftMap (anchored M H i) (anchored N H i) (expand_mono hs le_s hb lo) where
  app X := ((e.f.U i).app X.p).restrict (anchorSpace_shift e H lo cmp i X)
  comm h x := Subtype.ext ((e.f.U i).comm h.2 x.val)

theorem anchored_interleaving (e : Interleaving M N hs le_s) (H : Offsets I J)
    (hb : Monotone b) (lo : ∀ p, s (b p) ≤ p)
    (cmp : ∀ j p, s (H.atGrade j p) ≤ H.atGrade j (s p)) (i : Fin n) :
    Interleaved (anchored M H i) (anchored N H i)
      (expand_mono hs le_s hb lo) (le_expand le_s lo) :=
  ⟨anchoredShift e H hb lo cmp i, anchoredShift e.symm H hb lo cmp i,
    fun X x => Subtype.ext (e.fgU i X.p x.val),
    fun X x => Subtype.ext (e.gfU i X.p x.val)⟩

variable {ι : Type w}

def earlier (t : ℝ≥0) (p : ι → ℝ) (a : ι) : ℝ := p a - (t : ℝ)

theorem earlier_mono (t : ℝ≥0) : Monotone (earlier (ι := ι) t) :=
  fun _ _ h a => sub_le_sub (h a) le_rfl

theorem earlier_le (t : ℝ≥0) (p : ι → ℝ) : (diagonal ι).shift t (earlier t p) ≤ p :=
  fun a => (sub_add_cancel (p a) (t : ℝ)).le

def anchorFlow (ι : Type w) : Flow (Anchor (ι → ℝ)) where
  shift t := expand ((diagonal ι).le_shift t) (earlier_le t)
  mono t := expand_mono ((diagonal ι).mono t) _ (earlier_mono t) _
  time X _ _ h := ⟨fun _ => sub_le_sub le_rfl (NNReal.coe_mono h), (diagonal ι).time X.p h⟩
  zero X := Anchor.ext (funext fun a => by simp [expand, earlier]) ((diagonal ι).zero X.p)
  add t r X := Anchor.ext (funext fun a => by simp [expand, earlier, sub_sub])
    ((diagonal ι).add t r X.p)

/-- Stability with finite anchors. No nonzero global section is required. -/
theorem anchored_diagonal (d : J → ι → ℝ≥0) (i : Fin n)
    (M N : Operation.{u,v,w} K (ι → ℝ) n) :
    moduleDistance (anchorFlow ι) (anchored M (translationOffsets d) i)
      (anchored N (translationOffsets d) i) ≤ dI (diagonal ι) M N := by
  apply cost_mono
  rintro t ⟨e⟩
  exact anchored_interleaving e (translationOffsets d) (earlier_mono t) (earlier_le t)
    (fun j p a => (add_right_comm (p a) (d j a : ℝ) (t : ℝ)).le) i

end Anchored

end
end TensorTDA

-- Dependency checks for the identities, metrics, examples and comparisons.
#print axioms TensorTDA.factor
#print axioms TensorTDA.Interleaving.restrictions
#print axioms TensorTDA.profile_iso
#print axioms TensorTDA.profile_mono
#print axioms TensorTDA.outputRank
#print axioms TensorTDA.dE_self
#print axioms TensorTDA.dE_symm
#print axioms TensorTDA.dE_triangle
#print axioms TensorTDA.dI_self
#print axioms TensorTDA.dI_symm
#print axioms TensorTDA.dI_triangle
#print axioms TensorTDA.interleaving_erosion
#print axioms TensorTDA.stability
#print axioms TensorTDA.erodes_iff_inner
#print axioms TensorTDA.diagonal_restrictions
#print axioms TensorTDA.binary_erosion
#print axioms TensorTDA.ternary_erosion
#print axioms TensorTDA.probe_obstruction
#print axioms TensorTDA.probe_bound
#print axioms TensorTDA.dR_stability
#print axioms TensorTDA.dR_eq_sup
#print axioms TensorTDA.dR_single_query
#print axioms TensorTDA.exact_at
#print axioms TensorTDA.pad_obstruction
#print axioms TensorTDA.joint
#print axioms TensorTDA.push_lift
#print axioms TensorTDA.joint_interleaving
#print axioms TensorTDA.module_lower
#print axioms TensorTDA.joint_stability
#print axioms TensorTDA.joint_diagonal
#print axioms TensorTDA.anchored
#print axioms TensorTDA.anchored_interleaving
#print axioms TensorTDA.anchored_diagonal
