import Diagonal
import RankExact

/-!
# Exactness after removing the diagonal

The local criteria below cover the interior, penultimate and augmented
positions of a resolution separately. The only injectivity used in the
diagram chase is the comparison from a diagonal grade in a lifted term.
-/

namespace TensorTDA.Cubic

variable {K E E' E'' E''' P : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  [AddCommGroup E''] [Module K E''] [AddCommGroup E'''] [Module K E''']
  [PartialOrder P] {F : Presentation K E P} {G : Presentation K E' P}
  {H : Presentation K E'' P} {I : Presentation K E''' P}

namespace LiftMap

/-- Every value on the diagonal in the image has a diagonal preimage. -/
def LiftsDiagonal (g : LiftMap G H) (z : Window P) : Prop :=
  ∀ y, H.windows.project z (g.linear z y) = 0 →
    ∃ y', G.windows.project z y' = 0 ∧ g.linear z y' = g.linear z y

theorem lifts_of_next (g : LiftMap G H) (k : LiftMap H I)
    (he : ∀ z, Function.Exact (g.linear z) (k.linear z)) (z : Window P) :
    g.LiftsDiagonal z := by
  intro y hy
  obtain ⟨t, ht⟩ := (H.project_zero_diag_iff z _).mp hy
  have hk : k.linear (diag z.val.1) t = 0 := by
    apply I.step_injective (diag_le z)
    rw [map_zero, ← k.natural, ht]
    exact (he z _).mpr ⟨y, rfl⟩
  obtain ⟨w, hw⟩ := (he _ _).mp hk
  refine ⟨G.step (diag_le z) w, (G.project_zero_diag_iff z _).mpr ⟨w, rfl⟩, ?_⟩
  rw [g.natural, hw, ht]

theorem lifts_of_augmentation (g : LiftMap G H) (k : Augment H I)
    (he : ∀ z, Function.Exact (g.linear z) (k.linear z)) (z : Window P) :
    g.LiftsDiagonal z := by
  intro y hy
  obtain ⟨t, ht⟩ := (H.project_zero_diag_iff z _).mp hy
  obtain ⟨w, hw⟩ := (he _ t).mp (I.diagonal_zero _ _)
  refine ⟨G.step (diag_le z) w, (G.project_zero_diag_iff z _).mpr ⟨w, rfl⟩, ?_⟩
  rw [g.natural, hw, ht]

/-- Correct a representative of a quotient cycle by a diagonal vector. -/
theorem quotient_exact_of_lifts (f : LiftMap F G) (g : LiftMap G H) (z : Window P)
    (he : Function.Exact (f.linear z) (g.linear z)) (hl : g.LiftsDiagonal z) :
    Function.Exact (f.quotient.atWindow z) (g.quotient.atWindow z) := by
  intro y
  constructor
  · intro hy
    obtain ⟨y, rfl⟩ := G.windows.project_surjective z y
    obtain ⟨y', hy', h⟩ := hl y (by rw [g.project] at hy; exact hy)
    obtain ⟨x, hx⟩ := (he (y - y')).mp (by rw [map_sub, h, sub_self])
    exact ⟨F.windows.project z x, by rw [f.project, hx, map_sub, hy', sub_zero]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := F.windows.project_surjective z x
    rw [f.project, g.project, (he _).mpr ⟨x, rfl⟩, map_zero]

/-- Interior position. -/
theorem exact_interior (f : LiftMap F G) (g : LiftMap G H) (k : LiftMap H I)
    (hfg : ∀ z, Function.Exact (f.linear z) (g.linear z))
    (hgk : ∀ z, Function.Exact (g.linear z) (k.linear z)) (z : Window P) :
    Function.Exact (f.quotient.atWindow z) (g.quotient.atWindow z) :=
  f.quotient_exact_of_lifts g z (hfg z) (g.lifts_of_next k hgk z)

/-- One position before the augmentation. -/
theorem exact_penultimate (f : LiftMap F G) (g : LiftMap G H) (k : Augment H I)
    (hfg : ∀ z, Function.Exact (f.linear z) (g.linear z))
    (hgk : ∀ z, Function.Exact (g.linear z) (k.linear z)) (z : Window P) :
    Function.Exact (f.quotient.atWindow z) (g.quotient.atWindow z) :=
  f.quotient_exact_of_lifts g z (hfg z) (g.lifts_of_augmentation k hgk z)

/-- At the augmentation there is no new target quotient to take. -/
theorem exact_augmented (f : LiftMap F G) (g : Augment G H)
    (hfg : ∀ z, Function.Exact (f.linear z) (g.linear z)) (z : Window P) :
    Function.Exact (f.quotient.atWindow z) (g.quotient.atWindow z) := by
  intro y
  constructor
  · intro hy
    obtain ⟨y, rfl⟩ := G.windows.project_surjective z y
    obtain ⟨x, rfl⟩ := (hfg z y).mp hy
    exact ⟨F.windows.project z x, f.project z x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := F.windows.project_surjective z x
    rw [f.project, g.project]
    exact (hfg z _).mpr ⟨x, rfl⟩

section Ranks

open Module

variable [OrderTop P] [FiniteDimensional K E] [FiniteDimensional K E']
    (hF : F.D ⊤ = F.U ⊤) (hG : G.D ⊤ = G.U ⊤) (hH : H.D ⊤ = H.U ⊤)

theorem rank_interior (f : LiftMap F G) (g : LiftMap G H)
    (k : LiftMap H I)
    (hfg : ∀ z, Function.Exact (f.linear z) (g.linear z))
    (hgk : ∀ z, Function.Exact (g.linear z) (k.linear z)) {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (F.arrow h)) =
      finrank K (LinearMap.range (f.quotient.syzygy hF hG h)) +
      finrank K (LinearMap.range (g.quotient.syzygy hG hH h)) :=
  f.quotient.rank_exact hF hG g.quotient hH (f.exact_interior g k hfg hgk) h

theorem rank_penultimate (f : LiftMap F G) (g : LiftMap G H) (k : Augment H I)
    (hfg : ∀ z, Function.Exact (f.linear z) (g.linear z))
    (hgk : ∀ z, Function.Exact (g.linear z) (k.linear z)) {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (F.arrow h)) =
      finrank K (LinearMap.range (f.quotient.syzygy hF hG h)) +
      finrank K (LinearMap.range (g.quotient.syzygy hG hH h)) :=
  f.quotient.rank_exact hF hG g.quotient hH (f.exact_penultimate g k hfg hgk) h

theorem rank_augmented (f : LiftMap F G) (g : Augment G H)
    (hfg : ∀ z, Function.Exact (f.linear z) (g.linear z)) {p q : P} (h : p ≤ q) :
    finrank K (LinearMap.range (F.arrow h)) =
      finrank K (LinearMap.range (f.quotient.syzygy hF hG h)) +
      finrank K (LinearMap.range (g.quotient.syzygy hG hH h)) :=
  f.quotient.rank_exact hF hG g.quotient hH (f.exact_augmented g hfg) h

end Ranks

#print axioms lifts_of_next
#print axioms lifts_of_augmentation
#print axioms quotient_exact_of_lifts
#print axioms exact_interior
#print axioms exact_penultimate
#print axioms exact_augmented
#print axioms rank_interior
#print axioms rank_penultimate
#print axioms rank_augmented

end LiftMap

end TensorTDA.Cubic
