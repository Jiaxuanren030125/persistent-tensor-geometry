import CellFloor

/-!
# Recovering a presentation from the sampled values

The source space is supported on the generator grades. Away from the
terminal grade the relation space is spanned by the active columns.
The terminal relation space may differ from the eventual finite value.
-/

namespace TensorTDA.Cell

open TensorTDA.Cubic

variable {K E P Q G H : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Lattice P] [Lattice Q]

def sample (M : Presentation K E Q) (e : P ↪o Q) : Presentation K E P where
  U := M.U ∘ e
  D := M.D ∘ e
  up := M.up.comp e.monotone
  rel := M.rel.comp e.monotone
  sub := fun p => M.sub (e p)

/-- Repeated relation grades and redundant columns are allowed. -/
def Columns [OrderTop Q] (M : Presentation K E Q) (t : H → Q) (w : H → E) : Prop :=
  ∀ x, x ≠ ⊤ → M.D x = Submodule.span K (w '' {j | t j ≤ x})

variable (e : P ↪o Q)

theorem sample_terminal [OrderTop P] [OrderTop Q] (M : Presentation K E Q) (he : e ⊤ = ⊤) (ht : M.D ⊤ = M.U ⊤) :
    (sample M e).D ⊤ = (sample M e).U ⊤ := by
  change M.D (e ⊤) = M.U (e ⊤)
  rw [he, ht]

theorem columns_cut [OrderTop P] [OrderTop Q] (M : Presentation K E Q) (he : e ⊤ = ⊤)
    (t : H → P) {w : H → E} (hD : Columns M (e ∘ t) w) {p : P} {x : Q}
    (hc : Cut e p x) : M.D (e p) = M.D x := by
  by_cases hx : x = ⊤
  · have hp : p = ⊤ := top_le_iff.mp ((hc ⊤).mp (by rw [hx]; exact le_top))
    rw [hp, he, hx]
  · have hp : e p ≠ ⊤ := by
      intro h
      exact hx (top_le_iff.mp (h ▸ (hc p).mpr le_rfl))
    have hs : {j | (e ∘ t) j ≤ e p} = {j | (e ∘ t) j ≤ x} :=
      Set.ext fun j => e.le_iff_le.trans (hc (t j)).symm
    rw [hD _ hp, hD _ hx, hs]

variable [Fintype G] (M : Presentation K (G → K) Q) (s : G → P)

theorem sample_active (hU : M.U = active K (e ∘ s)) :
    (sample M e).U = active K s := by
  funext p
  change M.U (e p) = _
  rw [hU]
  exact congrArg (Pi.spanSubset K)
    (show {i | (e ∘ s) i ≤ e p} = {i | s i ≤ p} from Set.ext fun _ => e.le_iff_le)

theorem active_cut (hU : M.U = active K (e ∘ s)) {p : P} {x : Q} (hc : Cut e p x) :
    M.U (e p) = M.U x := by
  rw [hU]
  exact congrArg (Pi.spanSubset K)
    (show {i | (e ∘ s) i ≤ e p} = {i | (e ∘ s) i ≤ x} from
      Set.ext fun i => e.le_iff_le.trans (hc (s i)).symm)

theorem sampled_extension [OrderTop P] [OrderTop Q] (he : e ⊤ = ⊤) (hf : Floors e)
    (hU : M.U = active K (e ∘ s)) (t : H → P) {w : H → G → K}
    (hD : Columns M (e ∘ t) w) :
    Extension e (intersectionSpace (sample M e)) (intersectionSpace M) where
  same := by
    intro p x h
    change M.D (e p.2) ⊓ M.U (e p.1) = M.D x.2 ⊓ M.U x.1
    rw [columns_cut e M he t hD h.2, active_cut e M s hU h.1]
  missing := by
    intro x hx
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have ha : v ∈ M.U x.1 := hv.2
    have hb : v ∈ M.U x.2 := M.sub x.2 hv.1
    rw [hU] at ha hb
    funext i
    by_cases hi : e (s i) ≤ x.1
    · exact mem_active.mp hb i (fun hj => hx (represents_of_le hf hi hj))
    · exact mem_active.mp ha i hi

#print axioms sample_terminal
#print axioms columns_cut
#print axioms sample_active
#print axioms active_cut
#print axioms sampled_extension

end TensorTDA.Cell
