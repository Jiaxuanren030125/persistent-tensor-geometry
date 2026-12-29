import TDA.General.Base

/-!
# Erosion neighborhoods of arbitrary two-parameter modules

We follow [Bjerkevik, Definitions 3.2 and 3.8](https://arxiv.org/pdf/2305.15550).
The numerator and denominator are subfunctors of the given source module.
The construction takes the actual quotient of each numerator fiber and
uses the quotient maps induced by the source's structure maps.

We prove invariance under natural isomorphism of the source and the target.
For an indicator, taking subspaces inside each fiber is equivalent to
working inside the single ambient coordinate space of `Erosion.Piece`.
-/

namespace TDA.General
open Erosion Erosion.Diagram
noncomputable section

universe u
variable {𝕜 : Type u} [Field 𝕜] {X Y Z : Diagram.{u,u} 𝕜} {t : ℝ}

/-- Two nested subfunctors, constrained respectively by the incoming image
and outgoing kernel at a finite nonnegative scale. -/
structure ENData (X : Diagram.{u,u} 𝕜) (ht : 0 ≤ t) where
  /-- The numerator subspace of each source fiber. -/
  upper : ∀ p, Submodule 𝕜 (X.obj p)
  /-- The denominator subspace of each source fiber. -/
  lower : ∀ p, Submodule 𝕜 (X.obj p)
  /-- The source structure maps preserve the numerator subspaces. -/
  upper_map : ∀ ⦃p q⦄ (h : p ≤ q) ⦃x⦄, x ∈ upper p → X.map h x ∈ upper q
  /-- The source structure maps preserve the denominator subspaces. -/
  lower_map : ∀ ⦃p q⦄ (h : p ≤ q) ⦃x⦄, x ∈ lower p → X.map h x ∈ lower q
  /-- Each denominator lies in the corresponding numerator. -/
  nested : ∀ p, lower p ≤ upper p
  /-- The numerator contains the image from the grade shifted back by `t`. -/
  contains : ∀ p, LinearMap.range (X.map (shift_neg_le ht p)) ≤ upper p
  /-- The map to the grade shifted forward by `t` kills the denominator. -/
  killed : ∀ p, lower p ≤ LinearMap.ker (X.map (le_shift p ht))

namespace ENData
variable {ht : 0 ≤ t} (D : ENData X ht)

/-- View the lower subspace as a subspace of the numerator. -/
def denominator (p : Plane) : Submodule 𝕜 (D.upper p) :=
  (D.lower p).comap (D.upper p).subtype

/-- The numerator modulo the denominator at grade `p`. -/
abbrev space (p : Plane) := (D.upper p) ⧸ (D.denominator p)

/-- The source structure map restricted to the numerator fibers. -/
def upperMap {p q : Plane} (h : p ≤ q) : D.upper p →ₗ[𝕜] D.upper q :=
  (X.map h).restrict (fun _ hx => D.upper_map h hx)

/-- The linear map on quotient fibers induced by the restricted structure map. -/
def map {p q : Plane} (h : p ≤ q) : D.space p →ₗ[𝕜] D.space q :=
  (D.denominator p).mapQ (D.denominator q) (D.upperMap h) (fun _ hx => D.lower_map h hx)

/-- The induced map from a quotient fiber to itself is the identity. -/
theorem map_id (p : Plane) : D.map (le_refl p) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  have ey : D.upperMap (le_refl p) y = y := Subtype.ext (DFunLike.congr_fun (X.map_id p) y.val)
  exact congrArg (Submodule.Quotient.mk (p := D.denominator p)) ey

/-- The induced quotient maps compose along chains of grades. -/
theorem map_comp {p q r : Plane} (h : p ≤ q) (k : q ≤ r) :
    (D.map k).comp (D.map h) = D.map (h.trans k) := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  have ey : D.upperMap k (D.upperMap h y) = D.upperMap (h.trans k) y :=
    Subtype.ext (DFunLike.congr_fun (X.map_comp h k) y.val)
  exact congrArg (Submodule.Quotient.mk (p := D.denominator r)) ey

/-- The subquotient functor represented by this pair of subfunctors. -/
def quotient : Diagram.{u,u} 𝕜 where
  obj := D.space
  map h := D.map h
  map_id := D.map_id
  map_comp h k := D.map_comp h k

end ENData

/-- Definition 3.8. The candidate is naturally isomorphic to a subquotient
of the source module satisfying the two erosion conditions. -/
def EN (X Y : Diagram.{u,u} 𝕜) {t : ℝ} (ht : 0 ≤ t) : Prop :=
  ∃ D : ENData X ht, Iso Y D.quotient

variable {ht : 0 ≤ t}

namespace ENData
variable (D : ENData Y ht) (e : ∀ p, X.obj p ≃ₗ[𝕜] Y.obj p)
  (he : ∀ ⦃p q : Plane⦄ (h : p ≤ q) (x : X.obj p), e q (X.map h x) = Y.map h (e p x))

/-- Pull back both subfunctors along a natural isomorphism. -/
def pull : ENData X ht where
  upper p := (D.upper p).comap (e p).toLinearMap
  lower p := (D.lower p).comap (e p).toLinearMap
  upper_map := by
    intro p q h x hx
    change e q (X.map h x) ∈ D.upper q
    rw [he]
    exact D.upper_map h hx
  lower_map := by
    intro p q h x hx
    change e q (X.map h x) ∈ D.lower q
    rw [he]
    exact D.lower_map h hx
  nested p := fun _ hx => D.nested p hx
  contains p := by
    rintro _ ⟨z, rfl⟩
    exact D.contains p ⟨e _ z, (he _ z).symm⟩
  killed p := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply (e _).injective
    rw [he, map_zero]
    exact LinearMap.mem_ker.mp (D.killed p hx)

/-- The pullback identification restricts to the two numerator fibers. -/
def pullEquiv (p : Plane) : (D.pull e he).upper p ≃ₗ[𝕜] D.upper p :=
  (e p).ofSubmodule' (D.upper p)

/-- The numerator equivalence maps the pulled-back denominator onto the original one. -/
theorem denominator_pull (p : Plane) :
    ((D.pull e he).denominator p).map (D.pullEquiv e he p).toLinearMap = D.denominator p := by
  have hg : (D.pull e he).denominator p =
      (D.denominator p).comap (D.pullEquiv e he p).toLinearMap := rfl
  rw [hg]
  exact Submodule.map_comap_eq_of_surjective (D.pullEquiv e he p).surjective _

/-- Transport commutes with taking the quotient and with all structure maps. -/
theorem pull_iso : Iso (D.pull e he).quotient D.quotient := by
  refine ⟨fun p => Submodule.Quotient.equiv _ _ (D.pullEquiv e he p)
    (D.denominator_pull e he p), ?_⟩
  intro p q h x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  have ey : D.pullEquiv e he q ((D.pull e he).upperMap h y) =
      D.upperMap h (D.pullEquiv e he p y) := Subtype.ext (he h y.val)
  exact congrArg (Submodule.Quotient.mk (p := D.denominator q)) ey

end ENData

/-- Pull back an erosion witness along a natural isomorphism of source diagrams. -/
theorem en_transport (h : Iso X Y) (k : EN Y Z ht) : EN X Z ht := by
  obtain ⟨e, he⟩ := h
  obtain ⟨D, hD⟩ := k
  exact ⟨D.pull e he, hD.trans (D.pull_iso e he).symm⟩

/-- Naturally isomorphic source diagrams have the same erosion neighborhood. -/
theorem en_source_iff (h : Iso X Y) : EN X Z ht ↔ EN Y Z ht :=
  ⟨en_transport h.symm, en_transport h⟩

/-- Membership in an erosion neighborhood is invariant under natural isomorphism. -/
theorem en_target_iff (h : Iso Y Z) : EN X Y ht ↔ EN X Z ht := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D, h.symm.trans hD⟩
  · rintro ⟨D, hD⟩
    exact ⟨D, h.trans hD⟩

namespace ENData
variable {U : Upset}

/-- Restrict the ambient coordinate subspaces to subspaces of the actual fibers. -/
def ofPiece (P : Piece 𝕜 U ht) : ENData (family 𝕜 (indicator U)) ht where
  upper p := (P.upper p).comap (Fiber 𝕜 (indicator U) p).subtype
  lower p := (P.lower p).comap (Fiber 𝕜 (indicator U) p).subtype
  upper_map := fun _ _ h _ hx => P.upper_mono h hx
  lower_map := fun _ _ h _ hx => P.lower_mono h hx
  nested p := fun _ hx => P.nested p hx
  contains p := by
    intro x hx
    exact P.contains p ⟨x, hx, rfl⟩
  killed p := by
    intro x hx
    have hz : (Fiber 𝕜 (indicator U) p).subtype x ∈ kernelAt 𝕜 U ht p := P.killed p hx
    rw [kernelAt_eq] at hz
    exact LinearMap.mem_ker.mpr (Subtype.ext hz)

/-- Identify the numerator inside the indicator fiber with its ambient subspace. -/
def ofPieceEquiv (P : Piece 𝕜 U ht) (p : Plane) :
    (ofPiece P).upper p ≃ₗ[𝕜] P.upper p :=
  Submodule.comapSubtypeEquivOfLe (P.inside p)

/-- The numerator equivalence maps the internal denominator onto its ambient form. -/
theorem denominator_ofPiece (P : Piece 𝕜 U ht) (p : Plane) :
    ((ofPiece P).denominator p).map (ofPieceEquiv P p).toLinearMap = P.denominator p := by
  have hg : (ofPiece P).denominator p =
      (P.denominator p).comap (ofPieceEquiv P p).toLinearMap := rfl
  rw [hg]
  exact Submodule.map_comap_eq_of_surjective (ofPieceEquiv P p).surjective _

/-- Restricting ambient subspaces to the fibers preserves the quotient naturally. -/
theorem ofPiece_iso (P : Piece 𝕜 U ht) : Iso (ofPiece P).quotient P.quotient := by
  refine ⟨fun p => Submodule.Quotient.equiv _ _ (ofPieceEquiv P p)
    (denominator_ofPiece P p), ?_⟩
  intro p q h x
  exact Submodule.Quotient.induction_on _ x (fun _ => rfl)

/-- Flatten a subspace of a singleton fiber to a subspace of its ambient line.
Naturality of the inclusions turns the two subfunctor conditions into monotonicity. -/
def toPiece (D : ENData (family 𝕜 (indicator U)) ht) : Piece 𝕜 U ht where
  upper p := (D.upper p).map (Fiber 𝕜 (indicator U) p).subtype
  lower p := (D.lower p).map (Fiber 𝕜 (indicator U) p).subtype
  upper_mono := by
    intro p q h
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, D.upper_map h hx, rfl⟩
  lower_mono := by
    intro p q h
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, D.lower_map h hx, rfl⟩
  nested p := Submodule.map_mono (D.nested p)
  inside p := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  contains p := Submodule.map_mono (D.contains p)
  killed p := Submodule.map_mono (D.killed p)

/-- The numerator and denominator families determine the erosion data. -/
theorem data_ext {A B : ENData X ht} (h₁ : A.upper = B.upper) (h₂ : A.lower = B.lower) :
    A = B := by
  cases A; cases B; congr

/-- Passing to ambient coordinates and restricting back to the fibers recovers the data. -/
theorem ofPiece_toPiece (D : ENData (family 𝕜 (indicator U)) ht) :
    ofPiece (toPiece D) = D := by
  apply data_ext
  · funext p
    exact Submodule.comap_map_eq_of_injective
      (Fiber 𝕜 (indicator U) p).subtype_injective (D.upper p)
  · funext p
    exact Submodule.comap_map_eq_of_injective
      (Fiber 𝕜 (indicator U) p).subtype_injective (D.lower p)

end ENData

/-- The general erosion neighborhood agrees with the indicator construction
for every presentation of the source by an isomorphic module. -/
theorem en_indicator {𝕜 : Type u} [Field 𝕜] {X Y : Diagram.{u,u} 𝕜} {U : Upset}
    (h : Diagram.Iso X (Diagram.family 𝕜 (indicator U))) {t : ℝ} (ht : 0 ≤ t) :
    EN X Y ht ↔ Erosion.Neighborhood U ht Y := by
  rw [en_source_iff h]
  constructor
  · rintro ⟨D, hD⟩
    have e := ENData.ofPiece_iso (ENData.toPiece D)
    rw [ENData.ofPiece_toPiece] at e
    exact ⟨_, hD.trans e⟩
  · rintro ⟨P, hP⟩
    exact ⟨_, hP.trans (ENData.ofPiece_iso P).symm⟩

end
end TDA.General
