import CubicBound

/-!
# Labelled principal sums

A single injective linear map realizes the active coordinates at all
grades. Thus the fibre isomorphisms commute with the inclusions.
Labels are arbitrary finite types, so distinct copies at the same pair
are never identified.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic Module

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {P Q : Type} [PartialOrder P] [PartialOrder Q]

def Live {I : Type} (u : I → P) (v : I → Q) (p : P) (y : Q) (f : I → K) : Prop :=
  ∀ i, ¬ (u i ≤ p ∧ v i ≤ y) → f i = 0

structure Frame (X : P → Q → Submodule K E) where
  Label : Type
  [finite : Fintype Label]
  u : Label → P
  v : Label → Q
  emit : (Label → K) →ₗ[K] E
  injective : Function.Injective emit
  into : ∀ {p y f}, Live u v p y f → emit f ∈ X p y
  onto : ∀ {p y z}, z ∈ X p y → ∃ f, Live u v p y f ∧ emit f = z

attribute [instance] Frame.finite

def Free (X : P → Q → Submodule K E) (b : ℕ) : Prop :=
  ∃ R : Frame X, Fintype.card R.Label ≤ b

namespace Free

variable {X : P → Q → Submodule K E} {Y : P → Q → Submodule K F} {b c : ℕ}

theorem weaken (h : Free X b) (hc : b ≤ c) : Free X c :=
  let ⟨R,hR⟩ := h
  ⟨R,hR.trans hc⟩

theorem zero : Free (fun (_ : P) (_ : Q) => (⊥ : Submodule K E)) b := by
  let R : Frame (fun (_ : P) (_ : Q) => (⊥ : Submodule K E)) :=
    { Label := Empty
      u := Empty.elim
      v := Empty.elim
      emit := 0
      injective := fun _ _ _ => funext fun i => Empty.elim i
      into := fun _ => Submodule.zero_mem _
      onto := fun hz => ⟨0, fun i => Empty.elim i, Eq.symm hz⟩ }
  exact ⟨R, by change Fintype.card Empty ≤ b; simp⟩

theorem prod (hX : Free X b) (hY : Free Y c) :
    Free (fun p y => (X p y).prod (Y p y)) (b + c) := by
  obtain ⟨R,hR⟩ := hX
  obtain ⟨S,hS⟩ := hY
  let e : (R.Label ⊕ S.Label → K) →ₗ[K] E × F :=
    (R.emit.comp (LinearMap.funLeft K K Sum.inl)).prod
      (S.emit.comp (LinearMap.funLeft K K Sum.inr))
  have he (f : R.Label ⊕ S.Label → K) :
      e f = (R.emit (fun i => f (.inl i)), S.emit (fun i => f (.inr i))) := rfl
  have hin : Function.Injective e := by
    intro f g h
    rw [he, he] at h
    funext i
    cases i with
    | inl j => exact congrFun (R.injective (congrArg Prod.fst h)) j
    | inr j => exact congrFun (S.injective (congrArg Prod.snd h)) j
  refine ⟨{ Label := R.Label ⊕ S.Label
            u := Sum.elim R.u S.u
            v := Sum.elim R.v S.v
            emit := e
            injective := hin
            into := ?_
            onto := ?_ }, ?_⟩
  · intro p y f h
    rw [he]
    exact ⟨R.into (fun i => h (.inl i)), S.into (fun j => h (.inr j))⟩
  · intro p y z hz
    obtain ⟨f,hf,ef⟩ := R.onto hz.1
    obtain ⟨g,hg,eg⟩ := S.onto hz.2
    refine ⟨Sum.elim f g, ?_, Prod.ext ef eg⟩
    intro i
    cases i with
    | inl j => exact hf j
    | inr j => exact hg j
  · change Fintype.card (R.Label ⊕ S.Label) ≤ b + c
    rw [Fintype.card_sum]
    exact Nat.add_le_add hR hS

/-- Separate finite label types may be used in different slots. -/
theorem pi {I : Type} [Fintype I] {W : I → P → Q → Submodule K E} {cost : I → ℕ}
    (h : ∀ i, Free (W i) (cost i)) :
    Free (fun p y => Submodule.pi Set.univ (fun i => W i p y)) (∑ i, cost i) := by
  choose R hR using h
  let J := Σ i, (R i).Label
  let e : (J → K) →ₗ[K] (I → E) :=
    LinearMap.pi (fun i => (R i).emit.comp (LinearMap.funLeft K K (fun j => (⟨i,j⟩ : J))))
  have he (f : J → K) (i : I) : e f i = (R i).emit (fun j => f ⟨i,j⟩) := rfl
  have hin : Function.Injective e := by
    intro f g hfg
    funext ⟨i,j⟩
    have h₁ := congrFun hfg i
    rw [he, he] at h₁
    exact congrFun ((R i).injective h₁) j
  refine ⟨{ Label := J
            u := fun j => (R j.1).u j.2
            v := fun j => (R j.1).v j.2
            emit := e
            injective := hin
            into := ?_
            onto := ?_ }, ?_⟩
  · intro p y f hf
    apply Submodule.mem_pi.mpr
    intro i _
    rw [he]
    exact (R i).into (fun j => hf ⟨i,j⟩)
  · intro p y z hz
    choose f hf ef using fun i => (R i).onto (Submodule.mem_pi.mp hz i (Set.mem_univ i))
    exact ⟨fun j => f j.1 j.2, fun j => hf j.1 j.2, funext ef⟩
  · change Fintype.card (Σ i, (R i).Label) ≤ ∑ i, cost i
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ => hR i

end Free

#print axioms Free.weaken
#print axioms Free.zero
#print axioms Free.prod
#print axioms Free.pi

end TensorTDA.Cell
