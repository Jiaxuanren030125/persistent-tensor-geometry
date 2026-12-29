import ClauseValues

/-!
# Contiguous selections of satisfying literals

A contiguous incidence allows a satisfying choice in which each literal
is selected in one interval. Choose a true literal whose occurrences
begin earliest, breaking ties by the same order in every clause.
-/

namespace PTG.Clause.Intervals

variable {V C : Type} [LinearOrder C]

/-- Each signed literal occurs in an interval, possibly empty. -/
def Contiguous (F : C → V × Bool → Prop) : Prop :=
  ∀ u a b c, a ≤ b → b ≤ c → F a u → F c u → F b u

/-- Equal choices at two indices force that choice throughout the interval. -/
def Runs (pick : C → V × Bool) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → pick a = pick c → pick b = pick a

variable [Fintype C]

/-- A choice function with contiguous fibres exists for every satisfying assignment. -/
theorem select_runs [Fintype V] {F : C → V × Bool → Prop} (hf : Contiguous F)
    (t : V → Bool) (hs : ∀ c, ∃ u, F c u ∧ t u.1 = u.2) :
    ∃ pick : C → V × Bool, (∀ c, F c (pick c)) ∧ (∀ c, t (pick c).1 = (pick c).2) ∧
      Runs pick := by
  classical
  let T (c : C) (u : V × Bool) := F c u ∧ t u.1 = u.2
  have convex (u : V × Bool) (a b c : C) (h : a ≤ b) (k : b ≤ c) (p : T a u) (q : T c u) :
      T b u := ⟨hf u a b c h k p.1 q.1, p.2⟩
  have start (c : C) : ∃ d : C, (∃ u, T c u ∧ T d u) ∧ ∀ j u, T c u → T j u → d ≤ j := by
    let s := Finset.univ.filter (fun j => ∃ u, T c u ∧ T j u)
    obtain ⟨u, hu⟩ := hs c
    have hn : s.Nonempty :=
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hu⟩⟩
    exact ⟨s.min' hn, (Finset.mem_filter.mp (s.min'_mem hn)).2, fun j v hv hw =>
      s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hw⟩)⟩
  choose d hd le using start
  let rank := Fintype.equivFin (V × Bool)
  have best (c : C) : ∃ u, T c u ∧ T (d c) u ∧ ∀ v, T c v → T (d c) v → rank u ≤ rank v := by
    let s := Finset.univ.filter (fun u => T c u ∧ T (d c) u)
    obtain ⟨u, hu⟩ := hd c
    obtain ⟨v, hv, hmin⟩ := s.exists_min_image rank
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    have h := (Finset.mem_filter.mp hv).2
    exact ⟨v, h.1, h.2, fun w h₁ h₂ => hmin w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩)⟩
  choose pick here there first using best
  refine ⟨pick, fun i => (here i).1, fun i => (here i).2, ?_⟩
  intro a b c hab hbc hp
  have hb := convex _ a b c hab hbc (here a) (hp.symm ▸ here c)
  have hba : d b ≤ d a := le b _ _ hb (there a)
  have haa : d a ≤ a := le a _ _ (here a) (here a)
  have ha := convex _ (d b) a b (hba.trans haa) hab (there b) (here b)
  have he : d a = d b := le_antisymm (le a _ _ ha (there b)) hba
  exact rank.injective (le_antisymm (first b _ hb (he ▸ there a))
    (first a _ ha (he.symm ▸ there b)))

variable [DecidableEq V] (t : V → Bool) (pick : C → V × Bool)

/-- The clauses selecting the true sign of variable i. -/
def hits (i : V) : Finset C := Finset.univ.filter (fun c => pick c = (i, t i))

omit [LinearOrder C] in
@[simp] theorem mem_hits (i : V) (c : C) :
    c ∈ hits t pick i ↔ pick c = (i, t i) := by simp [hits]

theorem selected_interval (hr : Runs pick) (i : V) (h : (hits t pick i).Nonempty) (c : C) :
    pick c = (i, t i) ↔ (hits t pick i).min' h ≤ c ∧ c ≤ (hits t pick i).max' h := by
  let s := hits t pick i
  constructor
  · intro he
    have hm := (mem_hits t pick i c).mpr he
    exact ⟨s.min'_le c hm, s.le_max' c hm⟩
  · rintro ⟨hl, hu⟩
    have ha := (mem_hits t pick i _).mp (s.min'_mem h)
    have hb := (mem_hits t pick i _).mp (s.max'_mem h)
    exact (hr _ _ _ hl hu (ha.trans hb.symm)).trans ha

/-- A selected run ends at a nonfinal position precisely when the next choice differs. -/
theorem run_boundary (hr : Runs pick) (i : V) (h : (hits t pick i).Nonempty)
    {c k : C} (hn : Ternary.nextClause c = some k) :
    c = (hits t pick i).max' h ↔ pick c = (i, t i) ∧ pick c ≠ pick k := by
  have hck : c < k := by
    have hh := Ternary.next_spec c c
    simpa [hn] using hh
  constructor
  · intro he
    have hp := (mem_hits t pick i _).mp (he.symm ▸ (hits t pick i).max'_mem h)
    refine ⟨hp, fun heq => hck.not_ge ?_⟩
    rw [he]
    exact (hits t pick i).le_max' k ((mem_hits t pick i _).mpr (heq.symm.trans hp))
  · rintro ⟨hp, hk⟩
    have hu := (selected_interval t pick hr i h c).mp hp
    refine le_antisymm hu.2 (le_of_not_gt fun hc => hk ?_)
    have link := Ternary.next_spec c ((hits t pick i).max' h)
    simp only [hn] at link
    have hlo := hu.1.trans hck.le
    have hhi : k ≤ (hits t pick i).max' h := le_of_not_gt fun hz => hc.not_ge (link.mp hz)
    exact hp.trans ((selected_interval t pick hr i h k).mpr ⟨hlo, hhi⟩).symm

#print axioms select_runs
#print axioms mem_hits
#print axioms selected_interval
#print axioms run_boundary

end PTG.Clause.Intervals
