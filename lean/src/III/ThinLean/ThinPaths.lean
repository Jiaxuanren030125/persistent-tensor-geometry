import ThinParts

/-!
# From occupied components to bipartite paths

A nonzero cover gives a two-edge path between the corresponding row
vertices via the source identity. Every occupied column is adjacent to
its own row. These paths certify connectedness of the actual restricted
bipartite graph for every component.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical
open Relation

theorem Pattern.reverse_path {R C E : Type*} (G : Pattern R C E) {i j : R ⊕ C}
    (h : ReflTransGen G.Adj i j) : ReflTransGen G.Adj j i := by
  induction h with
  | refl => rfl
  | tail _ he ih =>
    apply ih.head
    cases he with
    | forward e => exact .backward e
    | backward e => exact .forward e

namespace Diagram

variable {P K : Type*} [PartialOrder P] [Field K] (A : Diagram P K)

abbrev graph := (coverPattern P).doubled.subpattern (active A.arrows.entries)

abbrev Nodes :=
  ↥((coverPattern P).doubled.row '' active A.arrows.entries) ⊕
  ↥((coverPattern P).doubled.col '' active A.arrows.entries)

def idEdge (p : P) (hp : p ∈ A.occupied) : active A.arrows.entries :=
  ⟨.inl p, by
    change (if p ∈ A.occupied then (1 : K) else 0) ≠ 0
    rw [if_pos hp]
    exact one_ne_zero⟩

def node (p : P) (hp : p ∈ A.occupied) : A.Nodes :=
  .inl (A.graph.row (A.idEdge p hp))

theorem node_anchor (v : A.Nodes) :
    ∃ (p : P) (hp : p ∈ A.occupied), ReflTransGen A.graph.Adj (A.node p hp) v := by
  rcases v with ⟨p, e, he, rfl⟩ | ⟨p, e, he, rfl⟩
  · exact ⟨_, (A.arrows.entries_supported e he).1, .refl⟩
  · have hp := (A.arrows.entries_supported e he).2
    exact ⟨_, hp, .single (.forward (A.idEdge _ hp))⟩

theorem node_step {p q : P} (h : A.Step p q) (hp : p ∈ A.occupied) (hq : q ∈ A.occupied) :
    ReflTransGen A.graph.Adj (A.node p hp) (A.node q hq) := by
  let e : active A.arrows.entries := ⟨.inr ⟨(p, q), h.1⟩, h.2⟩
  exact .tail (.single (.forward (A.idEdge p hp))) (.backward e)

theorem node_path {p q : P} (he : A.classOf p = A.classOf q)
    (hp : p ∈ A.occupied) (hq : q ∈ A.occupied) :
    ReflTransGen A.graph.Adj (A.node p hp) (A.node q hq) := by
  have h : EqvGen A.Step p q := Quotient.exact he
  rw [← EqvGen.reflTransGen_symmGen] at h
  clear he
  induction h with
  | refl => rfl
  | @tail q r _ ht ih =>
    rcases ht with ht | ht
    · have hq' := (A.endpoints ht.1.le ht.2).2
      exact (ih hq').trans (A.node_step ht hq' hq)
    · have hq' := (A.endpoints ht.1.le ht.2).1
      exact (ih hq').trans (A.graph.reverse_path (A.node_step ht hq hq'))

theorem connected_of_class (hn : A.occupied.Nonempty)
    (he : ∀ p ∈ A.occupied, ∀ q ∈ A.occupied, A.classOf p = A.classOf q) :
    A.Connected := by
  obtain ⟨p, hp⟩ := hn
  refine ⟨⟨A.idEdge p hp⟩, ?_⟩
  intro i j
  obtain ⟨q, hq, hi⟩ := A.node_anchor i
  obtain ⟨r, hr, hj⟩ := A.node_anchor j
  exact (A.graph.reverse_path hi).trans ((A.node_path (he q hq r hr) hq hr).trans hj)

variable [Fintype P]

theorem part_class (t : A.components) {p q : P}
    (hp : p ∈ (A.part t).occupied) (hq : q ∈ (A.part t).occupied) :
    (A.part t).classOf p = (A.part t).classOf q := by
  have he : A.classOf p = A.classOf q := hp.2.trans hq.2.symm
  have h : EqvGen A.Step p q := Quotient.exact he
  rw [← EqvGen.reflTransGen_symmGen] at h
  clear he
  induction h with
  | refl => rfl
  | @tail q r _ ht ih =>
    rcases ht with ht | ht
    · have hq' : q ∈ (A.part t).occupied :=
        ⟨(A.endpoints ht.1.le ht.2).2, (A.step_class ht).trans hq.2⟩
      exact (ih hq').trans ((A.part t).step_class (A.part_step t ht hq').2)
    · obtain ⟨hq', hs⟩ := A.part_step t ht hq
      exact (ih hq').trans ((A.part t).step_class hs).symm

theorem part_connected (t : A.components) : (A.part t).Connected := by
  obtain ⟨p, hp, he⟩ := t.property
  exact (A.part t).connected_of_class ⟨p, hp, he⟩ fun _ hq _ hr => A.part_class t hq hr

end Diagram

end

#print axioms Pattern.reverse_path
#print axioms Diagram.node_anchor
#print axioms Diagram.node_step
#print axioms Diagram.node_path
#print axioms Diagram.connected_of_class
#print axioms Diagram.part_class
#print axioms Diagram.part_connected

end TensorTDA.Thin

