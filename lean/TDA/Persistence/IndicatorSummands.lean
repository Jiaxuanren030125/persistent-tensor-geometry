import TDA.Persistence.Indicator
import TDA.Persistence.Modules
import TDA.Persistence.Geometry

/-!
# All indecomposable summands of a family with incomparable supports

In the planar realization distinct vertices have no shifted containment
at scale zero. Consequently every endomorphism is diagonal. We identify
the images of primitive natural idempotents with the individual indicators.
Any orthogonal family of primitive projections resolving the identity
has exactly the original labels, each with multiplicity one.
-/
namespace TDA.Summand
noncomputable section
universe u

variable {I J : Type} {𝕜 : Type u} [Field 𝕜] {U : I → Upset}

/-- The only inclusions among these labeled upsets are the identities. -/
def Separated (U : I → Upset) : Prop :=
  ∀ i j, Covers (U i) (U j) 0 → i = j

/-- Distinct vertices of the planar realization have incomparable upset supports. -/
theorem separated_planar {S : Type} [Fintype S] (R : S → S → Prop) (c : ℕ)
    (e : I → S) (he : Function.Injective e) :
    Separated (fun i => Planar.upset R c (e i)) :=
  fun i j h => he ((Planar.covers_zero_iff R c (e i) (e j)).mp h)

/-- A natural endomorphism whose square agrees with itself at every grade. -/
def Projection (f : Natural 𝕜 U U 0) : Prop :=
  ∀ p x, (f.app (shift p 0) (f.app p x)).val = (f.app p x).val

/-- A nonzero idempotent with no nonzero proper subprojection.
Here g is a subprojection of f if both composites are g. -/
def Primitive (f : Natural 𝕜 U U 0) : Prop :=
  Projection f ∧ (∃ p x, (f.app p x).val ≠ 0) ∧
  ∀ g : Natural 𝕜 U U 0, Projection g →
    (∀ p x, (f.app (shift p 0) (g.app p x)).val = (g.app p x).val) →
    (∀ p x, (g.app (shift p 0) (f.app p x)).val = (g.app p x).val) →
    (∀ p x, (g.app p x).val = 0) ∨ (∀ p x, (g.app p x).val = (f.app p x).val)

/-- Each vector is a sum of finitely many of its components.
The indexing type J is allowed to be infinite in this definition. -/
def Decomposition (P : J → Natural 𝕜 U U 0) : Prop :=
  (∀ j, Primitive (P j)) ∧
  (∀ j k, j ≠ k → ∀ p x, ((P j).app (shift p 0) ((P k).app p x)).val = 0) ∧
  ∀ p (x : Fiber 𝕜 U p), ∃ s : Finset J, ∑ j ∈ s, ((P j).app p x).val = x.val

/-- The map preserves coordinate `i` and annihilates all other coordinates. -/
def Coordinate (f : Natural 𝕜 U U 0) (i : I) : Prop :=
  (∀ p x, (f.app p x).val i = x.val i) ∧
  (∀ p x j, j ≠ i → (f.app p x).val j = 0)

/-- Actual image of a natural map at each grade. -/
def image (f : Natural 𝕜 U U 0) (p : Plane) : Submodule 𝕜 (I → 𝕜) :=
  LinearMap.range ((Fiber 𝕜 U (shift p 0)).subtype.comp (f.app p))

/-- The image subspaces increase with the grade by naturality. -/
theorem image_mono (f : Natural 𝕜 U U 0) : Monotone (image f) := by
  rintro p q h _ ⟨x, rfl⟩
  exact ⟨fiberMap 𝕜 U h x, f.comm h x⟩

/-- An isomorphism of the projected submodule with a single indicator. -/
def ImageIso (f : Natural 𝕜 U U 0) (V : Upset) : Prop :=
  ∃ e : ∀ p, image f p ≃ₗ[𝕜] Fiber 𝕜 (indicator V) p,
    ∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : image f p),
      e q (Submodule.inclusion (image_mono f h) x) = fiberMap 𝕜 (indicator V) h (e p x)

variable {f : Natural 𝕜 U U 0} {i : I}

/-- Evaluation in the selected coordinate gives the natural isomorphism.
The inverse inserts a scalar into that coordinate. -/
theorem Coordinate.imageIso (hf : Coordinate f i) : ImageIso f (U i) := by
  classical
  have hin (p : Plane) (x : image f p) :
      (fun _ : Unit => x.val i) ∈ Fiber 𝕜 (indicator (U i)) p := by
    obtain ⟨x, y, rfl⟩ := x
    intro _ h
    exact (hf.1 p y).trans (y.property i h)
  have hout (p : Plane) (y : Fiber 𝕜 (indicator (U i)) p) :
      Pi.single i (y.val ()) ∈ image f p := by
    have hmem : Pi.single i (y.val ()) ∈ Fiber 𝕜 U p := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact (Pi.single_eq_same _ _).trans (y.property () hj)
      · exact Pi.single_eq_of_ne hji _
    let x : Fiber 𝕜 U p := ⟨Pi.single i (y.val ()), hmem⟩
    refine ⟨x, ?_⟩
    change (f.app p x).val = _
    funext j
    by_cases hji : j = i
    · subst j
      exact hf.1 p x
    · rw [hf.2 p x j hji, Pi.single_eq_of_ne hji]
  let e (p : Plane) : image f p ≃ₗ[𝕜] Fiber 𝕜 (indicator (U i)) p :=
    { toFun := fun x => ⟨_, hin p x⟩
      invFun := fun y => ⟨_, hout p y⟩
      left_inv := by
        rintro ⟨_, x, rfl⟩
        apply Subtype.ext
        change Pi.single i ((f.app p x).val i) = (f.app p x).val
        funext j
        by_cases hji : j = i
        · subst j
          exact Pi.single_eq_same _ _
        · rw [Pi.single_eq_of_ne hji, hf.2 p x j hji]
      right_inv := by
        intro y
        apply Subtype.ext
        funext u
        change (Pi.single i (y.val ()) : I → 𝕜) i = y.val ()
        exact Pi.single_eq_same _ _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨e, fun _ _ _ _ => rfl⟩

variable [Fintype I]

/-- Natural endomorphisms are all diagonal over the fixed field. -/
theorem diagonal (hU : Separated U) (g : Natural 𝕜 U U 0) :
    ∃ d : I → 𝕜, ∀ p x i, (g.app p x).val i = d i * x.val i := by
  obtain ⟨A, hA, hg⟩ := g.exists_matrix
  refine ⟨fun i => A i i, ?_⟩
  intro p x i
  rw [hg]
  change ∑ j, A i j * x.val j = A i i * x.val i
  apply Finset.sum_eq_single i
  · intro j _ hji
    have hz : A i j = 0 := Classical.byContradiction fun h => hji (hU j i (hA j i h))
    rw [hz, zero_mul]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

/-- Each label admits a natural projection onto its own coordinate. -/
theorem coordinate_exists (𝕜 : Type u) [Field 𝕜] (U : I → Upset) (i : I) :
    ∃ g : Natural 𝕜 U U 0, Coordinate g i := by
  classical
  let a : I → 𝕜 := Pi.single i 1
  have ha : Respects U U 0 (Matrix.diagonal a) := by
    intro j k h
    by_cases hkj : k = j
    · subst k
      exact Covers.self _ le_rfl
    · exact (h (Matrix.diagonal_apply_ne _ hkj)).elim
  refine ⟨ha.toNatural, ?_, ?_⟩
  · intro p x
    rw [Respects.toNatural_apply, Matrix.mulVec_diagonal, show a i = 1 from Pi.single_eq_same _ _,
      one_mul]
  · intro p x j hji
    rw [Respects.toNatural_apply, Matrix.mulVec_diagonal, show a j = 0 from Pi.single_eq_of_ne hji _,
      zero_mul]

omit [Fintype I] in
/-- Selecting the same coordinate twice leaves the first projection unchanged. -/
theorem Coordinate.projection (hf : Coordinate f i) : Projection f := by
  intro p x
  funext j
  by_cases h : j = i
  · subst j
    exact hf.1 _ _
  · rw [hf.2 _ _ _ h, hf.2 _ _ _ h]

/-- A coordinate projection acts nontrivially at a grade in the selected support. -/
theorem Coordinate.nonzero (hf : Coordinate f i) : ∃ p x, (f.app p x).val ≠ 0 := by
  obtain ⟨p, hp⟩ := common_grade U
  let x : Fiber 𝕜 U p := fullFiber hp (fun _ => 1)
  refine ⟨p, x, ?_⟩
  intro h
  exact one_ne_zero ((hf.1 p x).symm.trans (congrFun h i))

/-- Along a diagonal natural idempotent every scalar is either zero or one. -/
theorem Projection.mask (hf : Projection f) (hU : Separated U) :
    ∃ d : I → 𝕜, (∀ p x i, (f.app p x).val i = d i * x.val i) ∧
      (∀ i, d i = 0 ∨ d i = 1) := by
  obtain ⟨d, hd⟩ := diagonal hU f
  refine ⟨d, hd, ?_⟩
  intro i
  obtain ⟨p, hp⟩ := common_grade U
  let x : Fiber 𝕜 U p := fullFiber hp (fun _ => 1)
  have h := congrFun (hf p x) i
  rw [hd, hd, show x.val i = 1 from rfl, mul_one] at h
  by_cases hz : d i = 0
  · exact Or.inl hz
  · exact Or.inr (mul_left_cancel₀ hz (h.trans (mul_one _).symm))

/-- The only primitive projections in this endomorphism ring are the
individual coordinate projections. -/
theorem Primitive.coordinate (hf : Primitive f) (hU : Separated U) :
    ∃ i, Coordinate f i := by
  obtain ⟨d, hd, hd01⟩ := Projection.mask hf.1 hU
  obtain ⟨p, x, hx⟩ := hf.2.1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hone : d i = 1 := (hd01 i).resolve_left (by
    intro hz
    apply hi
    rw [hd, hz, zero_mul]
    rfl)
  have hfix : ∀ q y, (f.app q y).val i = y.val i := by
    intro q y
    rw [hd, hone, one_mul]
  obtain ⟨g, hg⟩ := coordinate_exists 𝕜 U i
  have hfg : ∀ q y, (f.app (shift q 0) (g.app q y)).val = (g.app q y).val := by
    intro q y
    funext j
    by_cases hji : j = i
    · subst j
      exact hfix _ _
    · rw [hd, hg.2 _ _ _ hji, mul_zero]
  have hgf : ∀ q y, (g.app (shift q 0) (f.app q y)).val = (g.app q y).val := by
    intro q y
    funext j
    by_cases hji : j = i
    · subst j
      rw [hg.1, hfix, hg.1]
    · rw [hg.2 _ _ _ hji, hg.2 _ _ _ hji]
  obtain h | h := hf.2.2 g hg.projection hfg hgf
  · obtain ⟨q, y, hy⟩ := hg.nonzero
    exact (hy (h q y)).elim
  · exact ⟨i, hfix, fun q y j hji => (congrFun (h q y).symm j).trans (hg.2 q y j hji)⟩

/-- In a separated family, each coordinate projection is primitive. -/
theorem Coordinate.primitive (hf : Coordinate f i) (hU : Separated U) :
    Primitive f := by
  refine ⟨hf.projection, hf.nonzero, ?_⟩
  intro g hg hfg _
  obtain ⟨d, hd, hd01⟩ := hg.mask hU
  have hoff (p : Plane) (x : Fiber 𝕜 U p) (j : I) (h : j ≠ i) :
      (g.app p x).val j = 0 :=
    (congrFun (hfg p x).symm j).trans (hf.2 _ _ j h)
  rcases hd01 i with hz | ho
  · left
    intro p x
    funext j
    by_cases h : j = i
    · subst j
      rw [hd, hz, zero_mul]
      rfl
    · exact hoff _ _ _ h
  · right
    intro p x
    funext j
    by_cases h : j = i
    · subst j
      rw [hd, ho, one_mul, hf.1]
    · rw [hoff _ _ _ h, hf.2 _ _ _ h]

/-- The image of a primitive projection on a separated family is naturally
isomorphic to one of its indicators. -/
theorem Primitive.imageIso (hf : Primitive f) (hU : Separated U) :
    ∃ i, ImageIso f (U i) := by
  obtain ⟨i, hi⟩ := hf.coordinate hU
  exact ⟨i, hi.imageIso⟩

/-- The maximum dimension is exactly one for *every* indecomposable
projection image, independently of how a decomposition was chosen. -/
theorem Primitive.finrank (hf : Primitive f) (hU : Separated U) :
    (∀ p, Module.finrank 𝕜 (image f p) ≤ 1) ∧
      ∃ p, Module.finrank 𝕜 (image f p) = 1 := by
  obtain ⟨i, e, _⟩ := hf.imageIso hU
  obtain ⟨p, hp⟩ := indicator_finrank_one 𝕜 (U i)
  exact ⟨fun q => (e q).finrank_eq.trans_le (indicator_finrank_le 𝕜 (U i) q),
    p, (e p).finrank_eq.trans hp⟩

variable {P : J → Natural 𝕜 U U 0}

/-- Orthogonality excludes duplicate labels and completeness excludes
omitted labels. Evaluating at one common grade suffices for both. -/
theorem Decomposition.coordinates (hP : Decomposition P) (hU : Separated U) :
    ∃ e : J ≃ I, ∀ j, Coordinate (P j) (e j) := by
  choose a ha using fun j => (hP.1 j).coordinate hU
  obtain ⟨p, hp⟩ := common_grade U
  let x : Fiber 𝕜 U p := fullFiber hp (fun _ => 1)
  have inj : Function.Injective a := by
    intro j k he
    by_contra hne
    have h := congrFun (hP.2.1 j k hne p x) (a j)
    rw [(ha j).1, he, (ha k).1] at h
    exact one_ne_zero h
  have surj : Function.Surjective a := by
    intro i
    by_contra hn
    obtain ⟨s, hs⟩ := hP.2.2 p x
    have h := congrFun hs i
    rw [Finset.sum_apply] at h
    have hz : ∑ j ∈ s, ((P j).app p x).val i = 0 :=
      Finset.sum_eq_zero fun j _ => (ha j).2 p x i (fun he => hn ⟨j, he.symm⟩)
    exact one_ne_zero (h.symm.trans hz)
  exact ⟨Equiv.ofBijective a ⟨inj, surj⟩, ha⟩

/-- Every decomposition into primitive projection images consists of
the very same indicator modules, up to natural isomorphism and relabeling. -/
theorem Decomposition.recovery (hP : Decomposition P) (hU : Separated U) :
    ∃ e : J ≃ I, ∀ j, ImageIso (P j) (U (e j)) := by
  obtain ⟨e, he⟩ := hP.coordinates hU
  exact ⟨e, fun j => (he j).imageIso⟩

/-- The coordinate projections themselves give such a resolution. -/
theorem coordinate_decomposition (𝕜 : Type u) [Field 𝕜] (hU : Separated U) :
    ∃ E : I → Natural 𝕜 U U 0, Decomposition E ∧ ∀ i, Coordinate (E i) i := by
  choose E hE using coordinate_exists 𝕜 U
  refine ⟨E, ⟨fun i => (hE i).primitive hU, ?_, ?_⟩, hE⟩
  · intro i j hij p x
    funext k
    by_cases hki : k = i
    · subst k
      rw [(hE i).1, (hE j).2 _ _ _ hij]
      rfl
    · exact (hE i).2 _ _ _ hki
  · intro p x
    refine ⟨Finset.univ, ?_⟩
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · exact (hE i).1 p x
    · exact fun j _ hji => (hE j).2 p x i hji.symm
    · exact fun hi => (hi (Finset.mem_univ i)).elim

/-- The set of dimensions in the rank parameter from Conjecture 6.1. -/
def summandRanks (𝕜 : Type u) [Field 𝕜] (U : I → Upset) : Set ℕ :=
  {n | ∃ f : Natural 𝕜 U U 0, Primitive f ∧ ∃ p, Module.finrank 𝕜 (image f p) = n}

/-- The fiber dimensions of primitive projection images have maximum one in
a nonempty finite separated family. -/
theorem ranks_max (𝕜 : Type u) [Field 𝕜] [Nonempty I] (hU : Separated U) :
    IsGreatest (summandRanks 𝕜 U) 1 := by
  constructor
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨g, hg⟩ := coordinate_exists 𝕜 U i
    have h := hg.primitive hU
    exact ⟨g, h, (h.finrank hU).2⟩
  · rintro _ ⟨f, hf, p, rfl⟩
    exact (hf.finrank hU).1 p

/-- For a nonempty finite separated family, the supremum in the rank parameter is one. -/
theorem ranks_sup (𝕜 : Type u) [Field 𝕜] [Nonempty I] (hU : Separated U) :
    sSup (summandRanks 𝕜 U) = 1 :=
  (ranks_max 𝕜 hU).csSup_eq

end
end TDA.Summand
