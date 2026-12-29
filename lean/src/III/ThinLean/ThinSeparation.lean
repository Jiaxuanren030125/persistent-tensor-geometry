import ThinSupport
import ThinInteger

/-!
# Independence of the full family of connected rank functions

The ambient incidence graph is arbitrary. Different summands may have
different connected nonempty supports. The only identification allowed
between arrays is by invertible row and column scalings.
-/

namespace TensorTDA.Thin.Pattern

noncomputable section

open scoped Classical

variable {R C E I K : Type*} [Field K] [Fintype E] [Fintype K] (G : Pattern R C E)

/-- An integer combination of ambient ranks depending on the target h. -/
def probe (h a : E → K) : ℤ :=
  ∑ Y : active h → K, -weight (pairing (trim (active h) h) Y) *
    G.rank a (pad (active h) Y)

theorem probe_triangular (a : I → E → K)
    (hc : ∀ i, (G.subpattern (active (a i))).Connected)
    (hd : ∀ i j, G.Scales (a i) (a j) → i = j)
    (i j : I) (hle : (active (a j)).toFinset.card ≤ (active (a i)).toFinset.card) :
    G.probe (a i) (a j) ≡ (if j = i then 1 else 0) [ZMOD (Fintype.card K : ℤ) - 1] := by
  have he : G.Matches (a j) (a i) ↔ j = i := by
    constructor
    · exact fun hm => hd j i (G.matches_scales_of_size hm hle)
    · rintro rfl
      exact G.matches_self _
  simpa only [probe, he] using G.support_transform (hc i) (a j)

variable [Fintype I]

theorem probe_relation (a : I → E → K) (c : I → ℤ)
    (hr : ∀ Y, ∑ j, c j * G.rank (a j) Y = 0) (h : E → K) :
    ∑ j, c j * G.probe h (a j) = 0 := by
  simp only [probe, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro Y _
  simp_rw [mul_left_comm (c _) (-weight _), ← Finset.mul_sum, hr, mul_zero]

/-- Arbitrary integer rank relations are trivial for q > 2. -/
theorem rank_independent (hq : 2 < Fintype.card K) (a : I → E → K)
    (hc : ∀ i, (G.subpattern (active (a i))).Connected)
    (hd : ∀ i j, G.Scales (a i) (a j) → i = j)
    (c : I → ℤ) (hr : ∀ Y, ∑ i, c i * G.rank (a i) Y = 0) :
    ∀ i, c i = 0 := by
  exact triangular_independent ((Fintype.card K : ℤ) - 1) (by omega)
    (fun i => (active (a i)).toFinset.card) (fun i j => G.probe (a i) (a j))
    (G.probe_triangular a hc hd) c (fun i => G.probe_relation a c hr (a i))

/-- Equality of all ambient rank sums recovers integer multiplicities
without a bound on their size. -/
theorem multiplicities (hq : 2 < Fintype.card K) (a : I → E → K)
    (hc : ∀ i, (G.subpattern (active (a i))).Connected)
    (hd : ∀ i j, G.Scales (a i) (a j) → i = j)
    (m n : I → ℕ)
    (hr : ∀ Y, ∑ i, (m i : ℤ) * G.rank (a i) Y = ∑ i, (n i : ℤ) * G.rank (a i) Y) :
    m = n := by
  have he := G.rank_independent hq a hc hd (fun i => (m i : ℤ) - n i)
    (fun Y => by simp only [sub_mul, Finset.sum_sub_distrib, hr Y, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.mp (he i)

end

#print axioms probe_triangular
#print axioms probe_relation
#print axioms rank_independent
#print axioms multiplicities

end TensorTDA.Thin.Pattern

