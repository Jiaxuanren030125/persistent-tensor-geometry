import WindowMaps

/-!
# Rank additivity on the recovered syzygies

The forward implication needed for hooks follows from an equivalence. For
an exact pair of horizontal differentials, additivity of vertical ranks is
equivalent to lifting every vertical-kernel cycle within the kernel.
-/

namespace TensorTDA.Cubic

open Module

variable {K : Type*} [Field K]

section Linear

variable {X Y Z X' Y' : Type*}
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]
  [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']

/-- Rank-nullity for a map restricted at both ends. -/
theorem restrict_count [FiniteDimensional K X] (a : X →ₗ[K] X')
    (S : Submodule K X) (T : Submodule K X') (ha : ∀ x ∈ S, a x ∈ T) :
    finrank K (LinearMap.range (a.restrict ha)) + finrank K (S ⊓ a.ker : Submodule K X) =
      finrank K S := by
  have hi : S ⊓ a.ker ≤ S := inf_le_left
  have hk : LinearMap.ker (a.restrict ha) = LinearMap.range (Submodule.inclusion hi) := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    change a x.val = 0 ↔ _
    exact ⟨fun hx => ⟨⟨x.val, x.property, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property.2⟩
  have ht := (a.restrict ha).finrank_range_add_finrank_ker
  rw [hk, LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)] at ht
  exact ht

/-- The syzygies of `f, g` are `ker f, ker g` at the source grade. Their
targets can be arbitrary subspaces containing the corresponding images. -/
theorem rank_add_iff_lift [FiniteDimensional K X] [FiniteDimensional K Y]
    (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) (he : Function.Exact f g)
    (a : X →ₗ[K] X') (b : Y →ₗ[K] Y')
    (S : Submodule K X') (T : Submodule K Y')
    (ha : ∀ x ∈ f.ker, a x ∈ S) (hb : ∀ y ∈ g.ker, b y ∈ T)
    (hc : ∀ x, a x = 0 → b (f x) = 0) :
    finrank K a.range =
      finrank K (LinearMap.range (a.restrict ha)) + finrank K (LinearMap.range (b.restrict hb)) ↔
    ∀ y, b y = 0 → g y = 0 → ∃ x, a x = 0 ∧ f x = y := by
  have hr : ∀ x ∈ a.ker, f x ∈ (g.ker ⊓ b.ker : Submodule K Y) :=
    fun x hx => ⟨(he _).mpr ⟨x, rfl⟩, hc x hx⟩
  let m := f.restrict hr
  have hlift : Function.Surjective m ↔
      ∀ y, b y = 0 → g y = 0 → ∃ x, a x = 0 ∧ f x = y := by
    constructor
    · intro h y hy gy
      obtain ⟨x, hx⟩ := h ⟨y, gy, hy⟩
      exact ⟨x.val, x.property, congrArg Subtype.val hx⟩
    · intro h y
      obtain ⟨x, hx, heq⟩ := h y.val y.property.2 y.property.1
      exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  have hdim : Function.Surjective m ↔
      finrank K (LinearMap.range (f.restrict hr)) =
        finrank K (g.ker ⊓ b.ker : Submodule K Y) := by
    rw [← LinearMap.range_eq_top]
    exact ⟨fun h => by change finrank K m.range = _; rw [h, finrank_top],
      Submodule.eq_top_of_finrank_eq⟩
  have h₁ := restrict_count a f.ker S ha
  have h₂ := restrict_count b g.ker T hb
  have h₃ := restrict_count f a.ker _ hr
  rw [inf_comm a.ker] at h₃
  have h₄ := f.finrank_range_add_finrank_ker
  rw [← he.linearMap_ker_eq] at h₄
  have h₅ := a.finrank_range_add_finrank_ker
  rw [← hlift, hdim]
  omega

end Linear

namespace WindowMap

variable {E E' E'' P : Type*}
    [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
    [AddCommGroup E''] [Module K E''] [PartialOrder P] [OrderTop P]
    {F : Presentation K E P} {G : Presentation K E' P} {H : Presentation K E'' P}
    (η : WindowMap F G) (hF : F.D ⊤ = F.U ⊤) (hG : G.D ⊤ = G.U ⊤)

theorem preserves_ker {p q : P} (h : p ≤ q) :
    ∀ x ∈ LinearMap.ker (η.atGrade hF hG p), F.arrow h x ∈ LinearMap.ker (η.atGrade hF hG q) := by
  intro x hx
  rw [LinearMap.mem_ker, η.atGrade_natural, LinearMap.mem_ker.mp hx, map_zero]

/-- The structure map on a syzygy of the recovered complex. -/
noncomputable def syzygy {p q : P} (h : p ≤ q) :
    LinearMap.ker (η.atGrade hF hG p) →ₗ[K] LinearMap.ker (η.atGrade hF hG q) :=
  (F.arrow h).restrict (η.preserves_ker hF hG h)

variable (θ : WindowMap G H) (hH : H.D ⊤ = H.U ⊤)

/-- Exactness at all windows gives rank additivity on the corresponding
short exact sequence of syzygies, for every comparable pair of grades. -/
theorem rank_exact [FiniteDimensional K E] [FiniteDimensional K E']
    (he : ∀ z, Function.Exact (η.atWindow z) (θ.atWindow z)) {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (F.arrow h)) =
      finrank K (LinearMap.range (η.syzygy hF hG h)) +
      finrank K (LinearMap.range (θ.syzygy hG hH h)) := by
  refine (rank_add_iff_lift _ _ (η.exact_at_grade hF hG θ hH he p)
    (F.arrow h) (G.arrow h) _ _ (η.preserves_ker hF hG h) (θ.preserves_ker hG hH h)
    ?_).mpr (η.lift_kernel hF hG θ hH he h)
  intro x hx
  rw [← η.atGrade_natural hF hG, hx, map_zero]

end WindowMap

#print axioms restrict_count
#print axioms rank_add_iff_lift
#print axioms WindowMap.preserves_ker
#print axioms WindowMap.syzygy
#print axioms WindowMap.rank_exact

end TensorTDA.Cubic
