import ThinSlice

/-!
# Row and column scaling on a connected bipartite incidence graph

No simplicity assumption is needed. The graph has at least one edge.
Its vertex set is the disjoint sum of the row and column types.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical

structure Pattern (R C E : Type*) where
  row : E → R
  col : E → C

namespace Pattern

variable {R C E K : Type*} [Field K] (G : Pattern R C E)

inductive Adj : R ⊕ C → R ⊕ C → Prop where
  | forward (e : E) : Adj (.inl (G.row e)) (.inr (G.col e))
  | backward (e : E) : Adj (.inr (G.col e)) (.inl (G.row e))

structure Connected : Prop where
  edge : Nonempty E
  path : ∀ i j, Relation.ReflTransGen G.Adj i j

theorem row_onto (hc : G.Connected) : Function.Surjective G.row := by
  obtain ⟨e⟩ := hc.edge
  intro i
  rcases (hc.path (.inl i) (.inr (G.col e))).cases_head with h | ⟨_, h, _⟩
  · cases h
  · cases h with
    | forward f => exact ⟨f, rfl⟩

theorem col_onto (hc : G.Connected) : Function.Surjective G.col := by
  obtain ⟨e⟩ := hc.edge
  intro j
  rcases (hc.path (.inr j) (.inl (G.row e))).cases_head with h | ⟨_, h, _⟩
  · cases h
  · cases h with
    | backward f => exact ⟨f, rfl⟩

theorem propagate {T : Type*} (hc : G.Connected) (f : R ⊕ C → T)
    (hf : ∀ e, f (.inl (G.row e)) = f (.inr (G.col e))) (i j : R ⊕ C) :
    f i = f j := by
  have hp := hc.path i j
  induction hp with
  | refl => rfl
  | tail _ h ih =>
    apply ih.trans
    cases h with
    | forward e => exact hf e
    | backward e => exact (hf e).symm

/-- A fixed candidate for the column multiplier. Both multiplier families
are unrestricted field elements at this stage. -/
def Fits (a h : E → K) (x : C → K) : Prop :=
  ∃ u : R → K, ∀ e, h e = u (G.row e) * a e * x (G.col e)

/-- Equality up to invertible diagonal row and column scalings. -/
def Scales (a h : E → K) : Prop :=
  ∃ (u : R → K) (x : C → K), (∀ i, u i ≠ 0) ∧ (∀ j, x j ≠ 0) ∧
    ∀ e, h e = u (G.row e) * a e * x (G.col e)

variable {a h : E → K} {x y : C → K}

theorem nonzero_factors (hc : G.Connected) (hh : ∀ e, h e ≠ 0)
    (u : R → K) (hf : ∀ e, h e = u (G.row e) * a e * x (G.col e)) :
    (∀ i, u i ≠ 0) ∧ (∀ e, a e ≠ 0) ∧ (∀ j, x j ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨e, rfl⟩ := G.row_onto hc i
    exact hh e (by rw [hf e, hi, zero_mul, zero_mul])
  · intro e he
    exact hh e (by rw [hf e, he, mul_zero, zero_mul])
  · intro j hj
    obtain ⟨e, rfl⟩ := G.col_onto hc j
    exact hh e (by rw [hf e, hj, mul_zero])

theorem scales_iff (hc : G.Connected) (hh : ∀ e, h e ≠ 0) :
    G.Scales a h ↔ ∃ x, G.Fits a h x := by
  constructor
  · rintro ⟨u, x, _, _, hf⟩
    exact ⟨x, u, hf⟩
  · rintro ⟨x, u, hf⟩
    obtain ⟨hu, _, hx⟩ := G.nonzero_factors hc hh u hf
    exact ⟨u, x, hu, hx, hf⟩

theorem fits_smul (hx : G.Fits a h x) (k : K) (hk : k ≠ 0) :
    G.Fits a h (k • x) := by
  obtain ⟨u, hf⟩ := hx
  refine ⟨fun i => u i / k, ?_⟩
  intro e
  rw [hf e, Pi.smul_apply, smul_eq_mul]
  calc
    _ = u (G.row e) / k * k * a e * x (G.col e) := by rw [div_mul_cancel₀ _ hk]
    _ = _ := by ac_rfl

/-- The edge equations identify the row ratio and the reciprocal column
ratio. A path propagates that value to every vertex. -/
theorem fits_unique (hc : G.Connected) (hh : ∀ e, h e ≠ 0)
    (hx : G.Fits a h x) (hy : G.Fits a h y) :
    ∃ k : K, k ≠ 0 ∧ k • x = y := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨_, ha, hxn⟩ := G.nonzero_factors hc hh u hu
  obtain ⟨hvn, _, hyn⟩ := G.nonzero_factors hc hh v hv
  let f : R ⊕ C → K := Sum.elim (fun i => u i / v i) (fun j => y j / x j)
  have hf (e : E) : f (.inl (G.row e)) = f (.inr (G.col e)) := by
    change u (G.row e) / v (G.row e) = y (G.col e) / x (G.col e)
    apply (div_eq_div_iff (hvn _) (hxn _)).mpr
    apply mul_right_cancel₀ (ha e)
    calc
      _ = u (G.row e) * a e * x (G.col e) := by ac_rfl
      _ = v (G.row e) * a e * y (G.col e) := (hu e).symm.trans (hv e)
      _ = _ := by ac_rfl
  obtain ⟨e⟩ := hc.edge
  refine ⟨f (.inr (G.col e)), div_ne_zero (hyn _) (hxn _), ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, G.propagate hc f hf _ (.inr j)]
  exact div_mul_cancel₀ _ (hxn j)

theorem fits_card [Fintype K] [Fintype C] (hc : G.Connected) (hh : ∀ e, h e ≠ 0)
    (hs : G.Scales a h) :
    (Finset.univ.filter (G.Fits a h)).card = Fintype.card K - 1 := by
  obtain ⟨u, x, _, hn, hf⟩ := hs
  have hx : G.Fits a h x := ⟨u, hf⟩
  have he : (Finset.univ.erase (0 : K)).card = Fintype.card K - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ _)
  rw [← he]
  symm
  apply Finset.card_bij (fun k _ => k • x)
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      G.fits_smul hx k (Finset.mem_erase.mp hk).1⟩
  · intro k _ l _ hkl
    obtain ⟨e⟩ := hc.edge
    exact mul_right_cancel₀ (hn (G.col e)) (congrFun hkl (G.col e))
  · intro y hy
    obtain ⟨k, hk, heq⟩ := G.fits_unique hc hh hx (Finset.mem_filter.mp hy).2
    exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, heq⟩

end Pattern

end

#print axioms Pattern.row_onto
#print axioms Pattern.col_onto
#print axioms Pattern.propagate
#print axioms Pattern.nonzero_factors
#print axioms Pattern.scales_iff
#print axioms Pattern.fits_smul
#print axioms Pattern.fits_unique
#print axioms Pattern.fits_card

end TensorTDA.Thin

