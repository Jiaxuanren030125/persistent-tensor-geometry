import ConvexEmbedding
import TDA.Persistence.Distances

/-!
# From the directed support obstruction to two exact thresholds

We cap every directed walk distance at C, including pairs with no path.
For bipartite support graphs and odd c, taking C = c + 2 leaves the
entire half-open range below C obstructed by the Hall deficit at c.
-/
namespace TDA.ConvexPlanar
noncomputable section
universe u

section Digraph
variable {S : Type} [Fintype S] (R : S → S → Prop) (C : ℕ)

/-- Walk length truncated at C. Unreachable pairs receive C as well. -/
def clipped (v w : S) : ℕ := min (Planar.delta R C v w) C

theorem clipped_triangle (s v w : S) :
    clipped R C s w ≤ clipped R C s v + clipped R C v w := by
  by_cases h : Planar.delta R C v w < C
  · have ha := Planar.delta_append R C s (Planar.delta_steps R C v w (by omega))
    unfold clipped
    omega
  · unfold clipped
    omega

/-- The truncated costs satisfy the hypotheses of the convex embedding. -/
def graphCost : Cost S where
  d v w := clipped R C v w
  cap := C
  nonneg _ _ := Nat.cast_nonneg _
  bounded v w := by exact_mod_cast min_le_right (Planar.delta R C v w) C
  diagonal v := by simp [clipped]
  triangle s v w := by exact_mod_cast clipped_triangle R C s v w

/-- In the unsaturated range the directed distance is realized by an actual path. -/
theorem clipped_steps {v w : S} (h : clipped R C v w < C) :
    Steps R (clipped R C v w) v w := by
  unfold clipped at h ⊢
  have h' : Planar.delta R C v w < C := by omega
  rw [min_eq_left h'.le]
  exact Planar.delta_steps R C v w (by omega)

/-- Full inclusion criterion, including the threshold and arbitrary real scales. -/
theorem graph_covers (v w : S) (t : ℝ) :
    Covers ((graphCost R C).upset v) ((graphCost R C).upset w) t ↔
      (C : ℝ) ≤ t ∨ ∃ n : ℕ, (n : ℝ) ≤ t ∧ Steps R n v w := by
  rw [Cost.covers]
  change (clipped R C v w : ℝ) ≤ t ↔ _
  constructor
  · intro h
    by_cases ht : (C : ℝ) ≤ t
    · exact Or.inl ht
    · exact Or.inr ⟨_, h, clipped_steps R C (by exact_mod_cast h.trans_lt (lt_of_not_ge ht))⟩
  · rintro (h | ⟨n, hn, p⟩)
    · exact (graphCost R C).bounded v w |>.trans h
    · exact (Nat.cast_le.mpr ((min_le_left _ C).trans (Planar.delta_le R C p))).trans hn

theorem zero_forces_eq (hC : 0 < C) {v w : S}
    (h : Covers ((graphCost R C).upset v) ((graphCost R C).upset w) 0) : v = w := by
  rcases (graph_covers R C v w 0).mp h with h' | ⟨n, hn, p⟩
  · exact ((Nat.cast_pos.mpr hC : (0 : ℝ) < C).not_ge h').elim
  · have hn' : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    subst n
    cases p
    rfl

end Digraph

section Inverse
variable {𝕜 : Type u} [Field 𝕜] {I : Type} (A B : Matrix I I 𝕜)

/-- The sides of the bipartition, used solely for path parity. -/
def side : I ⊕ I → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem support_parity {v w : I ⊕ I} {n : ℕ} (p : Steps (support A B) n v w) :
    (side v + n) % 2 = side w % 2 := by
  induction p with
  | nil => simp
  | @cons x y z n e _ ih =>
    cases x <;> cases y <;> simp only [support] at e
    all_goals first | contradiction | (simp only [side, Sum.elim_inl, Sum.elim_inr] at ih ⊢; omega)

variable [Fintype I] (c : ℕ)

/-- The two barcode families share an embedding and a threshold. -/
abbrev left (i : I) : Upset := (graphCost (support A B) (c+2)).upset (.inl i)
abbrev right (i : I) : Upset := (graphCost (support A B) (c+2)).upset (.inr i)

/-- A subthreshold inclusion across the two parts is witnessed by a path of length at most c. -/
theorem cross_reach (hc : Odd c) {v w : I ⊕ I} (hv : side v ≠ side w)
    {t : ℝ} (ht : t < ((c + 2 : ℕ) : ℝ))
    (h : Covers ((graphCost (support A B) (c+2)).upset v)
                ((graphCost (support A B) (c+2)).upset w) t) :
    Reach (support A B) c v w := by
  obtain ⟨n, hn, p⟩ := ((graph_covers _ _ _ _ _).mp h).resolve_left ht.not_ge
  have hn' : n < c + 2 := by exact_mod_cast hn.trans_lt ht
  have hpar := support_parity A B p
  have hc' := Nat.odd_iff.mp hc
  apply p.bound
  cases v <;> cases w <;> simp only [side, Sum.elim_inl, Sum.elim_inr] at hv hpar <;> omega

/-- Every permutation works at the cap. Any permutation below it violates Hall's inequality. -/
theorem matched_iff (hc : Odd c) (S : Set I)
    (hS : (neighbors (support A B) c S).ncard < S.ncard) (t : ℝ) :
    Matched (left A B c) (right A B c) t ↔ ((c+2 : ℕ) : ℝ) ≤ t := by
  constructor
  · rintro ⟨e, he⟩
    by_contra! ht
    apply hS.not_ge
    apply hall_necessary S e
    intro i
    exact ⟨cross_reach A B c hc (v := .inl i) (w := .inr (e i)) zero_ne_one ht (he i).1,
      cross_reach A B c hc (v := .inr (e i)) (w := .inl i) one_ne_zero ht (he i).2⟩
  · intro ht
    refine ⟨Equiv.refl I, fun i => ?_⟩
    exact ⟨(graph_covers _ _ _ _ _).mpr (.inl ht), (graph_covers _ _ _ _ _).mpr (.inl ht)⟩

/-- At every nonnegative scale below one, all forward matrix entries would vanish.
Above and at one, the chosen inverse matrices respect the required inclusions. -/
theorem interleaved_iff [DecidableEq I] [Nonempty I] (hab : A * B = 1) (hba : B * A = 1)
    (t : ℝ) : Interleaved 𝕜 (left A B c) (right A B c) t ↔ 1 ≤ t := by
  constructor
  · rintro ⟨F, G, _, hgf, hf, _⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    have hnz : (∑ j, G i j * F j i) ≠ 0 := by
      rw [← Matrix.mul_apply, hgf, Matrix.one_apply_eq]
      exact one_ne_zero
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rcases (graph_covers (support A B) (c+2) (.inl i) (.inr j) t).mp
        (hf i j (right_ne_zero_of_mul hj)) with hu | ⟨n, hn, p⟩
    · exact le_trans (by exact_mod_cast (show 1 ≤ c + 2 by omega)) hu
    · have hp : 1 ≤ n := by
        cases n with
        | zero => cases p
        | succ => omega
      exact le_trans (by exact_mod_cast hp) hn
  · intro ht
    refine ⟨A, B, hab, hba, ?_, ?_⟩
    · intro i j h
      exact (graph_covers _ _ _ _ _).mpr (.inr ⟨1, by simpa using ht, .single h⟩)
    · intro j i h
      exact (graph_covers _ _ _ _ _).mpr (.inr ⟨1, by simpa using ht, .single h⟩)

end Inverse

/-- Geometric and matrix-level data, before passing to arbitrary diagrams. -/
structure Thresholds (𝕜 : Type u) [Field 𝕜] {I : Type} [Fintype I] [DecidableEq I]
    (C : ℕ) (U V : I → Upset) : Prop where
  closedU : ∀ i, IsClosed (U i).carrier
  closedV : ∀ i, IsClosed (V i).carrier
  convexU : ∀ i, Convex ℝ (U i).carrier
  convexV : ∀ i, Convex ℝ (V i).carrier
  sepU : Summand.Separated U
  sepV : Summand.Separated V
  inter : ∀ t : ℝ, Interleaved 𝕜 U V t ↔ 1 ≤ t
  matchAt : ∀ t : ℝ, Matched U V t ↔ (C : ℝ) ≤ t

/-- The proof only needs a pair of inverse matrices with a strict neighborhood deficit. -/
theorem of_deficit {𝕜 : Type u} [Field 𝕜] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A B : Matrix I I 𝕜) (c : ℕ) (hc : Odd c) (hab : A * B = 1) (hba : B * A = 1)
    (S : Set I) (hS : (neighbors (support A B) c S).ncard < S.ncard) :
    Thresholds 𝕜 (c+2) (left A B c) (right A B c) where
  closedU i := (graphCost (support A B) (c+2)).closed (.inl i)
  closedV i := (graphCost (support A B) (c+2)).closed (.inr i)
  convexU i := (graphCost (support A B) (c+2)).convex (.inl i)
  convexV i := (graphCost (support A B) (c+2)).convex (.inr i)
  sepU _ _ h := Sum.inl.inj (zero_forces_eq (support A B) (c+2) (by omega) h)
  sepV _ _ h := Sum.inr.inj (zero_forces_eq (support A B) (c+2) (by omega) h)
  inter := interleaved_iff A B c hab hba
  matchAt := matched_iff A B c hc S hS

/-- This is the only invocation of the public matrix counterexample. -/
theorem thresholds (𝕜 : Type u) [Field 𝕜] (c : ℕ) (hc : Odd c) :
    ∃ n : ℕ, 0 < n ∧ ∃ U V : Fin n → Upset, Thresholds 𝕜 (c+2) U V := by
  obtain ⟨n, hn, A, B, S, hab, hba, hS⟩ := inverse_counterexample 𝕜 c hc
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨n, hn, _, _, of_deficit A B c hc hab hba S hS⟩

#print axioms graph_covers
#print axioms of_deficit
#print axioms thresholds

end
end TDA.ConvexPlanar
