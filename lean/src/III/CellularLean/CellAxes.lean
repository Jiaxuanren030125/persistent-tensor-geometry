import CellFloor
import Mathlib.Data.Finset.Sort

/-!
# Extracting a grid from finite lists of grades

Sort the distinct coordinate values. Ties do not change labels.
-/

namespace TensorTDA.Cell

variable {I X Y : Type*} [LinearOrder X] [LinearOrder Y] {m n : ℕ}

/-- A sorted list of all distinct values, together with the index of
every original label. -/
theorem axis_list [Fintype I] [Nonempty I] (a : I → X) :
    ∃ (m : ℕ) (f : Axis m ↪o X) (j : I → Axis m),
      m + 1 ≤ Fintype.card I ∧ ∀ i, f (j i) = a i := by
  let S := Finset.univ.image a
  have h : 0 < S.card := Finset.card_pos.mpr (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have ha (i : I) : a i ∈ Set.range (S.orderEmbOfFin hm) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem a (Finset.mem_univ i)
  choose j hj using ha
  have hc : S.card ≤ Fintype.card I := Finset.card_image_le.trans_eq (Finset.card_univ)
  exact ⟨m,S.orderEmbOfFin hm,j,hm.ge.trans hc,hj⟩

def rectangle (f : Axis m ↪o X) (g : Axis n ↪o Y) : Grid m n ↪o X × Y where
  toFun p := (f p.1, g p.2)
  inj' := fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h))
    (g.injective (congrArg Prod.snd h))
  map_rel_iff' := and_congr f.le_iff_le g.le_iff_le

def embed (f : Axis m ↪o X) (g : Axis n ↪o Y) : Grade m n ↪o WithTop (X × Y) :=
  (rectangle f g).withTopMap

theorem embed_top (f : Axis m ↪o X) (g : Axis n ↪o Y) : embed f g ⊤ = ⊤ := rfl
theorem embed_coe (f : Axis m ↪o X) (g : Axis n ↪o Y) (p : Grid m n) :
    embed f g ↑p = ↑(f p.1,g p.2) := rfl

theorem embed_sup (f : Axis m ↪o X) (g : Axis n ↪o Y) (p q : Grade m n) :
    embed f g (p ⊔ q) = embed f g p ⊔ embed f g q := by
  cases p using WithTop.recTopCoe with
  | top => simp [embed_top]
  | coe p =>
    cases q using WithTop.recTopCoe with
    | top => simp [embed_top]
    | coe q =>
      rw [← WithTop.coe_sup, embed_coe, embed_coe, embed_coe, ← WithTop.coe_sup]
      exact congrArg WithTop.some
        (Prod.ext (f.monotone.map_sup p.1 q.1) (g.monotone.map_sup p.2 q.2))

theorem embed_floors (f : Axis m ↪o X) (g : Axis n ↪o Y) : Floors (embed f g) := by
  letI : Fintype (Grade m n) := inferInstanceAs (Fintype (Option (Grid m n)))
  exact floors_of_sup (embed_sup f g)

/-- The same axes serve generators and relations. -/
theorem grid_list {G H : Type*} [Fintype G] [Fintype H] [Nonempty (G ⊕ H)]
    (s : G → X × Y) (t : H → X × Y) :
    ∃ (m n : ℕ) (f : Axis m ↪o X) (g : Axis n ↪o Y) (u : G → Grid m n) (v : H → Grid m n),
      m + 1 ≤ Fintype.card G + Fintype.card H ∧
      n + 1 ≤ Fintype.card G + Fintype.card H ∧
      (∀ i, embed f g ↑(u i) = ↑(s i)) ∧ (∀ j, embed f g ↑(v j) = ↑(t j)) := by
  let a := Sum.elim s t
  obtain ⟨m,f,i,hm,hi⟩ := axis_list (fun l => (a l).1)
  obtain ⟨n,g,j,hn,hj⟩ := axis_list (fun l => (a l).2)
  rw [Fintype.card_sum] at hm hn
  have h (l : G ⊕ H) : embed f g ↑(i l,j l) = ↑(a l) := by
    rw [embed_coe]
    exact congrArg WithTop.some (Prod.ext (hi l) (hj l))
  exact ⟨m,n,f,g,fun l => (i (.inl l),j (.inl l)),fun l => (i (.inr l),j (.inr l)),
    hm,hn,fun l => h (.inl l),fun l => h (.inr l)⟩

#print axioms axis_list
#print axioms rectangle
#print axioms embed_sup
#print axioms embed_floors
#print axioms grid_list

end TensorTDA.Cell
