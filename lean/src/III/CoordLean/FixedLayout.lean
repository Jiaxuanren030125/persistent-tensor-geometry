import CopyCycles

/-!
# A layout with fixed dimensions and only one variable permutation

There are 3m copies and 9m private variables. First come the m triples
and 3m cycle pairs. Each of the 9m remaining implications connects
a private occurrence to its prescribed copy and sign. At a given copy
the two positive occurrences precede the negative occurrence.
-/

namespace PTG.Coord.Fixed

open PTG.Clause

abbrev nVar (m : ℕ) := m*3 + (m*3)*3
abbrev nCla (m : ℕ) := (m + m*3) + (m*3)*3
abbrev V (m : ℕ) := Fin (nVar m)
abbrev C (m : ℕ) := Fin (nCla m)
abbrev Head (m : ℕ) := Fin m ⊕ Copy m
abbrev Wire (m : ℕ) := Equiv.Perm (Position m)

variable {n m : ℕ}

def vl (j : Copy m) : V m := Fin.castAdd (m*3*3) j
def vr (z : Position m) : V m := Fin.natAdd (m*3) (finProdFinEquiv z)
def cl (c : Head m) : C m := Fin.castAdd (m*3*3) (finSumFinEquiv c)
def cr (z : Position m) : C m := Fin.natAdd (m+m*3) (finProdFinEquiv z)

theorem eitherVar (v : V m) : (∃ i, v = vl i) ∨ (∃ z, v = vr z) := by
  rcases sum_cases v with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact .inl ⟨i, hi⟩
  · exact .inr ⟨finProdFinEquiv.symm j, by rw [vr, Equiv.apply_symm_apply, hj]⟩

theorem eitherClause (c : C m) : (∃ i, c = cl i) ∨ (∃ z, c = cr z) := by
  rcases sum_cases c with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact .inl ⟨finSumFinEquiv.symm i, by simp [cl, hi]⟩
  · exact .inr ⟨finProdFinEquiv.symm j, by rw [cr, Equiv.apply_symm_apply, hj]⟩

theorem vr_inj : Function.Injective (vr (m := m)) := by
  intro x y h
  simpa [vr] using congrArg (finSumFinEquiv (m := m*3) (n := m*3*3)).symm h

theorem cl_inj : Function.Injective (cl (m := m)) := by
  intro x y h
  simpa [cl] using congrArg (finSumFinEquiv (m := m+m*3) (n := m*3*3)).symm h

theorem cr_inj : Function.Injective (cr (m := m)) := by
  intro x y h
  simpa [cr] using congrArg (finSumFinEquiv (m := m+m*3) (n := m*3*3)).symm h

@[simp] theorem cl_ne_cr (c : Head m) (z : Position m) : cl c ≠ cr z := by
  intro h
  have he := congrArg (finSumFinEquiv (m := m+m*3) (n := m*3*3)).symm h
  simp [cl, cr] at he

theorem cr_value (j : Copy m) (i : Fin 3) :
    (cr (j,i)).val = m+m*3+(i.val+3*j.val) := rfl

def front (z : Position m) : Head m :=
  if z.2 = 0 then .inl (finProdFinEquiv.symm z.1).1 else .inr z.1

def atCopy (c : C m) (j : Copy m) (s : Bool) :=
  ∃ i : Fin 3, c = cr (j,i) ∧ s = polarity i

def atPrivate (σ : Wire m) (c : C m) (z : Position m) (s : Bool) :=
  c = if s then cl (front z) else cr (σ z)

def layout (σ : Wire m) : Inc (nVar m) (nCla m) := fun c u =>
  match (finSumFinEquiv (m := m*3) (n := m*3*3)).symm u.1 with
  | .inl j => atCopy c j u.2
  | .inr i => atPrivate σ c (finProdFinEquiv.symm i) u.2

instance layoutDec (σ : Wire m) (c : C m) (u : Lit (nVar m)) : Decidable (layout σ c u) := by
  unfold layout
  split
  · unfold atCopy
    infer_instance
  · unfold atPrivate
    infer_instance

@[simp] theorem at_vl (σ : Wire m) (c : C m) (j : Copy m) (s : Bool) :
    layout σ c (vl j,s) ↔ atCopy c j s := by simp [layout, vl]

@[simp] theorem at_vr (σ : Wire m) (c : C m) (z : Position m) (s : Bool) :
    layout σ c (vr z,s) ↔ atPrivate σ c z s := by simp [layout, vr]

theorem contiguous (σ : Wire m) : Contiguous (layout σ) := by
  rintro ⟨v,s⟩ a b c hab hbc ha hc
  have he : b = a ∨ b = c := by
    rcases eitherVar v with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨i, rfl, hi⟩ := (at_vl _ _ _ _).mp ha
      obtain ⟨k, rfl, hk⟩ := (at_vl _ _ _ _).mp hc
      have h₁ := cr_value j i
      have h₂ := cr_value j k
      have hp : (i = 2 ↔ k = 2) := by
        simpa [polarity] using hi.symm.trans hk
      omega
    · have eq : a = c := ((at_vr _ _ _ _).mp ha).trans ((at_vr _ _ _ _).mp hc).symm
      omega
  rcases he with rfl | rfl
  · exact ha
  · exact hc

/-- Prefix clauses each require a selected private occurrence. -/
theorem head_hit (σ : Wire m) (t : V m → Bool) (c : Head m) :
    (∃ u, layout σ (cl c) u ∧ t u.1 = u.2) ↔
      ∃ z, front z = c ∧ t (vr z) = true := by
  constructor
  · rintro ⟨⟨v,s⟩, h, he⟩
    rcases eitherVar v with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨i, h', _⟩ := (at_vl _ _ _ _).mp h
      exact (cl_ne_cr _ _ h').elim
    · rw [at_vr, atPrivate] at h
      cases s
      · exact (cl_ne_cr _ _ h).elim
      · exact ⟨z, (cl_inj h).symm, he⟩
  · rintro ⟨z, rfl, he⟩
    exact ⟨(vr z, true), (at_vr _ _ _ _).mpr rfl, he⟩

/-- Each suffix clause is an implication to the fixed signed occurrence. -/
theorem tail_hit (σ : Wire m) (t : V m → Bool) (z : Position m) :
    (∃ u, layout σ (cr (σ z)) u ∧ t u.1 = u.2) ↔
      (t (vr z) = true → wanted (fun i => t (vl i)) (σ z)) := by
  constructor
  · rintro ⟨⟨v,s⟩, h, he⟩ hv
    rcases eitherVar v with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨i, hi, hs⟩ := (at_vl _ _ _ _).mp h
      rw [cr_inj hi]
      exact he.trans hs
    · rw [at_vr, atPrivate] at h
      cases s
      · have e : z = k := σ.injective (cr_inj h)
        subst k
        exact Bool.noConfusion (he.symm.trans hv)
      · exact (cl_ne_cr _ _ h.symm).elim
  · intro h
    cases he : t (vr z) with
    | false => exact ⟨(vr z, false), (at_vr _ _ _ _).mpr rfl, he⟩
    | true =>
      refine ⟨(vl (σ z).1, polarity (σ z).2), (at_vl _ _ _ _).mpr ?_, h he⟩
      exact ⟨(σ z).2, rfl, rfl⟩

/-- Eliminate all private variables, retaining an obligation for each prefix clause. -/
theorem eliminate (σ : Wire m) :
    Satisfiable (layout σ) ↔
      ∃ v : Copy m → Bool, ∀ c : Head m, ∃ z, front z = c ∧ wanted v (σ z) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i => t (vl i), fun c => ?_⟩
    obtain ⟨z, hz, he⟩ := (head_hit σ t c).mp (ht _)
    exact ⟨z, hz, (tail_hit σ t z).mp (ht _) he⟩
  · rintro ⟨v, hv⟩
    let mark := fun i : Fin (m*3*3) =>
      decide (v (σ (finProdFinEquiv.symm i)).1 = polarity (σ (finProdFinEquiv.symm i)).2)
    let t : V m → Bool := fun i => Sum.elim v mark (finSumFinEquiv.symm i)
    have hl (i : Copy m) : t (vl i) = v i := by simp [t, vl]
    have hr (z : Position m) : t (vr z) = true ↔ wanted v (σ z) := by
      simp only [t, mark, vr, wanted, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
        Equiv.symm_apply_apply, decide_eq_true_eq]
    refine ⟨t, ?_⟩
    intro c
    rcases eitherClause c with ⟨i, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨z, hz, hw⟩ := hv i
      exact (head_hit σ t i).mpr ⟨z, hz, (hr z).mpr hw⟩
    · obtain ⟨z, rfl⟩ := σ.surjective y
      apply (tail_hit σ t z).mpr
      simpa only [hl] using (hr z).mp

theorem front_triple (G : Triples n m) (v : Copy m → Bool) (c : Fin m) :
    (∃ z, front z = .inl c ∧ wanted v (wiring G z)) ↔
    ∃ i, v (occNo c i) = true := by
  constructor
  · rintro ⟨⟨j,k⟩, h, hw⟩
    by_cases hk : k = 0
    · subst k
      simp [front] at h
      refine ⟨(finProdFinEquiv.symm j).2, ?_⟩
      rw [← h]
      change v (finProdFinEquiv (finProdFinEquiv.symm j)) = true
      rw [Equiv.apply_symm_apply]
      exact (wanted_zero G v j).mp hw
    · simp [front, hk] at h
  · rintro ⟨i, h⟩
    exact ⟨(occNo c i,0), by simp [front, occNo], (wanted_zero _ _ _).mpr h⟩

theorem front_pair (G : Triples n m) (v : Copy m → Bool) (j : Copy m) :
    (∃ z, front z = .inr j ∧ wanted v (wiring G z)) ↔
    (v j = (signed G j).2 → v (succCopy G j) = (signed G (succCopy G j)).2) := by
  constructor
  · rintro ⟨⟨i,k⟩, h, hw⟩ hv
    have hk : k ≠ 0 := by intro hk; simp [front, hk] at h
    simp [front, hk] at h
    subst i
    have he : k = 1 ∨ k = 2 := by omega
    rcases he with rfl | rfl
    · exact ((wanted_one G v j).mp hw hv).elim
    · exact (wanted_two G v j).mp hw
  · intro h
    by_cases he : v j = (signed G j).2
    · exact ⟨(j,2), by simp [front], (wanted_two _ _ _).mpr (h he)⟩
    · exact ⟨(j,1), by simp [front], (wanted_one _ _ _).mpr he⟩

theorem layout_iff (G : Triples n m) :
    Satisfiable (layout (wiring G)) ↔ ThreeSAT G := by
  rw [eliminate, ← balanced_iff, BalancedSAT]
  apply exists_congr
  intro v
  constructor
  · intro h
    exact ⟨fun c => (front_triple G v c).mp (h _), fun j => (front_pair G v j).mp (h _)⟩
  · rintro ⟨hc, hj⟩ (c | j)
    · exact (front_triple G v c).mpr (hc c)
    · exact (front_pair G v j).mpr (hj j)

theorem layout_size (m : ℕ) :
    nVar m = 12*m ∧ nCla m = 13*m ∧ Fintype.card (Position m) = 9*m ∧
      N (nVar m) (nCla m) = 62*m+3 := by
  simp [nVar, nCla, Copy, Position, N]
  omega

#print axioms contiguous
#print axioms head_hit
#print axioms tail_hit
#print axioms eliminate
#print axioms layout_iff
#print axioms layout_size

end PTG.Coord.Fixed
