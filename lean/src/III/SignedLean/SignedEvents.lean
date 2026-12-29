import SignedCancellation

/-!
# Numerical data from projected Betti lists and a line matching

A projection records the cumulative Euler identity and an injection of
finite deaths into odd occurrences at the same time. Marking births is
unnecessary for this argument. The matched and deleted endpoints of a
line barcode comparison are recorded as finite arrays of real numbers.
The ambient matching follows without constructing a pairing of spare
entries on the line.
-/

namespace TensorTDA.Signed

noncomputable section

open Finset
open scoped Classical

variable {I J L R U V : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
  [Fintype U] [Fintype V]

/-- Occurrences strictly after the first time, up to and including the second. -/
def betweenCount (f : I → ℝ) (u v : ℝ) : ℕ :=
  (univ.filter fun i => u < f i ∧ f i ≤ v).card

theorem lowerCount_add_between (f : I → ℝ) {u v : ℝ} (huv : u ≤ v) :
    lowerCount f u + betweenCount f u v = lowerCount f v := by
  have he := card_filter_add_card_filter_not (s := univ.filter fun i => f i ≤ v)
    (fun i => f i ≤ u)
  unfold lowerCount betweenCount
  refine Eq.trans ?_ he
  congr 2
  · ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.trans huv, h⟩, And.right⟩
  · ext i
    simp only [mem_filter, mem_univ, true_and, not_le, and_comm]

/-- The two assumptions made on a projected even and odd list.
The first is Euler's identity with the dimension expressed by births
and finite deaths. The second marks the deaths among odd occurrences. -/
structure Projection (even : I → ℝ) (odd : J → ℝ) (birth : U → ℝ) (death : V → ℝ) : Prop where
  euler : ∀ t, lowerCount even t + lowerCount death t = lowerCount odd t + lowerCount birth t
  mark : ∃ f : V → J, Function.Injective f ∧ ∀ i, death i = odd (f i)

variable {even : I → ℝ} {odd : J → ℝ} {birth : U → ℝ} {death : V → ℝ}

theorem Projection.death_increment (hp : Projection even odd birth death)
    {u v : ℝ} (huv : u ≤ v) :
    lowerCount death v + lowerCount odd u ≤ lowerCount odd v + lowerCount death u := by
  obtain ⟨f, hf, htime⟩ := hp.mark
  have hgap : betweenCount death u v ≤ betweenCount odd u v := by
    unfold betweenCount
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, htime i ▸ (mem_filter.mp hi).2⟩
  have hd := lowerCount_add_between death huv
  have ho := lowerCount_add_between odd huv
  omega

theorem lowerCount_elim (f : I → ℝ) (g : J → ℝ) (x : ℝ) :
    lowerCount (Sum.elim f g) x = lowerCount f x + lowerCount g x :=
  lowerCount_sum (Sum.elim f g) x

/-- The numerical content needed from a matching on one line.
Common birth and death indices pair the two sides respectively.
Deaths of matched finite bars may be indexed independently from births.
The two deleted arrays carry both endpoints of their own intervals. -/
structure Events (h s : ℝ) where
  births : ℕ
  deaths : ℕ
  droppedL : ℕ
  droppedR : ℕ
  bL : Fin births → ℝ
  bR : Fin births → ℝ
  dL : Fin deaths → ℝ
  dR : Fin deaths → ℝ
  loL : Fin droppedL → ℝ
  hiL : Fin droppedL → ℝ
  loR : Fin droppedR → ℝ
  hiR : Fin droppedR → ℝ
  near_birth : ∀ i, |bL i - bR i| ≤ h
  near_death : ∀ j, |dL j - dR j| ≤ h
  shortL : ∀ i, loL i ≤ hiL i ∧ hiL i - loL i ≤ h + s
  shortR : ∀ j, loR j ≤ hiR j ∧ hiR j - loR j ≤ h + s

variable {s h : ℝ}

namespace Events

variable (E : Events h s)

def birthL := Sum.elim E.bL E.loL
def deathL := Sum.elim E.dL E.hiL
def birthR := Sum.elim E.bR E.loR
def deathR := Sum.elim E.dR E.hiR

/-- A deleted birth by `t` forces a death by `t + h + s`. In the
opposite direction a death by `t + s` forces a birth by `t + h`. -/
theorem count_bounds (hsh : s ≤ h) (t : ℝ) :
    lowerCount E.birthL t + lowerCount E.deathR (t + s) ≤
      lowerCount E.birthR (t + h) + lowerCount E.deathL (t + h + s) ∧
    lowerCount E.birthR t + lowerCount E.deathL (t + s) ≤
      lowerCount E.birthL (t + h) + lowerCount E.deathR (t + h + s) := by
  have lb : lowerCount E.bL t ≤ lowerCount E.bR (t + h) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.bR i ≤ t + h
      linarith only [hi, (abs_le.mp (E.near_birth i)).1]
  have rb : lowerCount E.bR t ≤ lowerCount E.bL (t + h) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.bL i ≤ t + h
      linarith only [hi, (abs_le.mp (E.near_birth i)).2]
  have ld : lowerCount E.dL (t + s) ≤ lowerCount E.dR (t + h + s) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.dR i ≤ t + h + s
      linarith only [hi, (abs_le.mp (E.near_death i)).1]
  have rd : lowerCount E.dR (t + s) ≤ lowerCount E.dL (t + h + s) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.dL i ≤ t + h + s
      linarith only [hi, (abs_le.mp (E.near_death i)).2]
  have dl : lowerCount E.loL t ≤ lowerCount E.hiL (t + h + s) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.hiL i ≤ t + h + s
      linarith only [hi, (E.shortL i).2]
  have dr : lowerCount E.loR t ≤ lowerCount E.hiR (t + h + s) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.hiR i ≤ t + h + s
      linarith only [hi, (E.shortR i).2]
  have il : lowerCount E.hiL (t + s) ≤ lowerCount E.loL (t + h) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.loL i ≤ t + h
      linarith only [hi, (E.shortL i).1, hsh]
  have ir : lowerCount E.hiR (t + s) ≤ lowerCount E.loR (t + h) :=
    lowerCount_transport _ _ id Function.injective_id fun i hi => by
      change E.loR i ≤ t + h
      linarith only [hi, (E.shortR i).1, hsh]
  simp only [birthL, deathL, birthR, deathR, lowerCount_elim]
  constructor <;> omega

/-- Transfer the line inequalities from barcode endpoints to the projected
even and odd lists. -/
theorem crossed_bounds (hs : 0 ≤ s) (hsh : s ≤ h) (t : ℝ)
    {el : I → ℝ} {ol : J → ℝ} {er : L → ℝ} {orr : R → ℝ}
    (hl : Projection el ol E.birthL E.deathL) (hr : Projection er orr E.birthR E.deathR) :
    lowerCount el t + lowerCount orr (t + s) ≤
      lowerCount er (t + h) + lowerCount ol (t + h + s) ∧
    lowerCount er t + lowerCount ol (t + s) ≤
      lowerCount el (t + h) + lowerCount orr (t + h + s) := by
  have ht : t ≤ t + h + s := by linarith only [hs, hsh]
  have ht' : t + s ≤ t + h := by linarith only [hsh]
  obtain ⟨h₁, h₂⟩ := E.count_bounds hsh t
  have l₁ := hl.euler t
  have r₁ := hr.euler t
  have l₂ := hl.euler (t + h)
  have r₂ := hr.euler (t + h)
  have l₃ := hl.death_increment ht
  have r₃ := hr.death_increment ht
  have l₄ := hl.death_increment ht'
  have r₄ := hr.death_increment ht'
  constructor <;> omega

end Events

variable {D : Type*} [Fintype D] [Nonempty D]

/-- The right summand of a crossed list consists of odd occurrences. -/
def parity : I ⊕ J → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem lowerCount_crossed (A : I → D → ℝ) (B : J → D → ℝ) (p : D → ℝ) (u s : ℝ) :
    lowerCount (oddShift (Sum.elim A B) parity s) (shift p u) =
      lowerCount (entry p 1 ∘ A) u + lowerCount (entry p 1 ∘ B) (u + s) := by
  rw [lowerCount_sum]
  apply congrArg₂ Nat.add
  · unfold lowerCount
    refine congrArg Finset.card (filter_congr fun i _ => ?_)
    rw [← diagonal_entry_le_iff]
    simp only [Function.comp_apply, entry_oddShift, parity, Sum.elim_inl, Bool.false_eq_true,
      if_false, sub_zero]
  · unfold lowerCount
    refine congrArg Finset.card (filter_congr fun j _ => ?_)
    rw [← diagonal_entry_le_iff]
    simp only [Function.comp_apply, entry_oddShift, parity, Sum.elim_inr, if_true,
      sub_le_iff_le_add]

/-- For every diagonal assume event data and the two numerical projection
properties. The arrays may change freely from one line to the next. -/
def HasEvents (el : I → D → ℝ) (ol : J → D → ℝ) (er : L → D → ℝ) (orr : R → D → ℝ)
    (h s : ℝ) : Prop :=
  ∀ p : D → ℝ, ∃ E : Events h s,
    Projection (entry p 1 ∘ el) (entry p 1 ∘ ol) E.birthL E.deathL ∧
    Projection (entry p 1 ∘ er) (entry p 1 ∘ orr) E.birthR E.deathR

variable {el : I → D → ℝ} {ol : J → D → ℝ} {er : L → D → ℝ} {orr : R → D → ℝ}

theorem HasEvents.countShift (he : HasEvents el ol er orr h s)
    (hs : 0 ≤ s) (hsh : s ≤ h) :
    CountShift (oddShift (Sum.elim el orr) parity s) (oddShift (Sum.elim er ol) parity s) h := by
  have hzero (p : D → ℝ) : shift p 0 = p := by funext k; simp [shift]
  have hboth (p : D → ℝ) :
      lowerCount (oddShift (Sum.elim el orr) parity s) p ≤
        lowerCount (oddShift (Sum.elim er ol) parity s) (shift p h) ∧
      lowerCount (oddShift (Sum.elim er ol) parity s) p ≤
        lowerCount (oddShift (Sum.elim el orr) parity s) (shift p h) := by
    obtain ⟨E, hl, hr⟩ := he p
    have ht := E.crossed_bounds hs hsh 0 hl hr
    have ha := lowerCount_crossed el orr p 0 s
    have hb := lowerCount_crossed er ol p 0 s
    rw [hzero] at ha hb
    rw [ha, hb, lowerCount_crossed, lowerCount_crossed]
    simpa only [zero_add] using ht
  exact ⟨fun p => (hboth p).1, fun p => (hboth p).2⟩

/-- The combinatorial upper bound starting from Euler data, marked deaths
and matched or deleted endpoints on the diagonals. -/
theorem HasEvents.matching (he : HasEvents el ol er orr h s)
    (hs : 0 ≤ s) (hsh : s ≤ h) :
    ∃ σ : (I ⊕ R) ≃ (L ⊕ J), ∀ i,
      dist (Sum.elim el orr i) (Sum.elim er ol (σ i)) ≤
        (2 * (Fintype.card (I ⊕ R) : ℝ) - 1) * h + s :=
  match_of_oddShift _ _ parity parity hs (hs.trans hsh) (he.countShift hs hsh)

theorem HasEvents.signed_bound (he : HasEvents el ol er orr h h) (hh : 0 ≤ h) :
    ∃ σ : (I ⊕ R) ≃ (L ⊕ J), ∀ i,
      dist (Sum.elim el orr i) (Sum.elim er ol (σ i)) ≤
        2 * (Fintype.card (I ⊕ R) : ℝ) * h :=
  signed_count_bound _ _ parity parity hh (he.countShift hh le_rfl)

theorem HasEvents.one_parameter [Subsingleton D] (he : HasEvents el ol er orr h s)
    (hs : 0 ≤ s) (hsh : s ≤ h) :
    ∃ σ : (I ⊕ R) ≃ (L ⊕ J), ∀ i,
      dist (Sum.elim el orr i) (Sum.elim er ol (σ i)) ≤ h + s := by
  have hent (x : D → ℝ) (k : D) : entry 0 1 x = x k := by
    apply eq_of_forall_ge_iff
    intro u
    rw [diagonal_entry_le_iff, Pi.le_def]
    simp only [shift, Pi.zero_apply, zero_add]
    exact ⟨fun hv => hv k, fun hk j => (Subsingleton.elim k j) ▸ hk⟩
  obtain ⟨σ, hσ⟩ := (he.countShift hs hsh).lineMatch (hs.trans hsh) 0 1 (fun _ => le_rfl)
  refine ⟨σ, fun i => restore_pair _ _ parity parity hs ?_⟩
  apply (dist_pi_le_iff (hs.trans hsh)).mpr
  intro k
  have hi := hσ i
  rw [hent _ k, hent _ k] at hi
  exact (Real.dist_eq _ _).trans_le hi

end

#print axioms lowerCount_add_between
#print axioms Projection.death_increment
#print axioms lowerCount_elim
#print axioms Events.count_bounds
#print axioms Events.crossed_bounds
#print axioms lowerCount_crossed
#print axioms HasEvents.countShift
#print axioms HasEvents.matching
#print axioms HasEvents.signed_bound
#print axioms HasEvents.one_parameter

end TensorTDA.Signed

