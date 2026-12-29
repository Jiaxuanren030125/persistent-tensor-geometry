import ConvexBarcodes

/-!
# Truncation at a common upper corner

Killing every fiber outside the lower cone of b preserves any nonnegative
interleaving. All structure maps between retained grades stay unchanged.
-/
namespace TDA.ConvexPlanar.Corner
noncomputable section
open Erosion Erosion.Diagram General
open scoped Classical
universe u
variable {𝕜 : Type u} [Field 𝕜] {M N : Diagram.{u,u} 𝕜} (b : Plane)

/-- The prescribed diagram vanishes outside the lower cone of b. -/
def Supported (M : Diagram.{u,u} 𝕜) : Prop := ∀ p, ¬ p ≤ b → ∀ x : M.obj p, x = 0

/-- Retain the whole fiber at grades below b, and only the zero element elsewhere. -/
def part (M : Diagram.{u,u} 𝕜) (p : Plane) : Submodule 𝕜 (M.obj p) where
  carrier := {x | p ≤ b ∨ x = 0}
  zero_mem' := .inr rfl
  add_mem' := by
    intro x y hx hy
    by_cases hp : p ≤ b
    · exact .inl hp
    · exact .inr (by rw [hx.resolve_left hp, hy.resolve_left hp, zero_add])
  smul_mem' := by
    intro a x hx
    by_cases hp : p ≤ b
    · exact .inl hp
    · exact .inr (by rw [hx.resolve_left hp, smul_zero])

def project (M : Diagram.{u,u} 𝕜) (p : Plane) : M.obj p →ₗ[𝕜] part b M p :=
  if h : p ≤ b then LinearMap.id.codRestrict (part b M p) (fun _ => .inl h) else 0

theorem project_val {p : Plane} (h : p ≤ b) (x : M.obj p) :
    (project b M p x).val = x := by
  rw [project, dif_pos h]
  rfl

theorem part_ext {p : Plane} {x y : part b M p} (h : p ≤ b → x.val = y.val) : x = y := by
  apply Subtype.ext
  by_cases hp : p ≤ b
  · exact h hp
  · exact (x.property.resolve_left hp).trans (y.property.resolve_left hp).symm

theorem map_map {p q r : Plane} (k : q ≤ r) (h : p ≤ q) (x : M.obj p) :
    M.map k (M.map h x) = M.map (h.trans k) x := DFunLike.congr_fun (M.map_comp h k) x

theorem map_same (p : Plane) (x : M.obj p) : M.map (le_refl p) x = x := by
  rw [M.map_id]
  rfl

/-- Upper truncation of an arbitrary diagram. -/
def cut (M : Diagram.{u,u} 𝕜) : Diagram.{u,u} 𝕜 where
  obj p := part b M p
  map {p q} h := (project b M q).comp ((M.map h).comp (part b M p).subtype)
  map_id p := by
    apply LinearMap.ext
    intro x
    apply part_ext b
    intro hp
    change (project b M p (M.map le_rfl x.val)).val = x.val
    rw [project_val b hp, map_same]
  map_comp {p q r} h k := by
    apply LinearMap.ext
    intro x
    apply part_ext b
    intro hr
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, project_val b hr,
      project_val b (k.trans hr), map_map]

theorem cut_supported (M : Diagram.{u,u} 𝕜) : Supported b (cut b M) :=
  fun _ hp x => Subtype.ext (x.property.resolve_left hp)

theorem cut_pfd (h : PFD M) : PFD (cut b M) := by
  intro p
  haveI : FiniteDimensional 𝕜 (M.obj p) := h p
  change FiniteDimensional 𝕜 (part b M p)
  infer_instance

theorem cut_map {p q : Plane} (h : p ≤ q) (hq : q ≤ b) (x : (cut b M).obj p) :
    ((cut b M).map h x).val = M.map h x.val :=
  project_val b hq _

variable {t : ℝ}

/-- The original shift map on retained grades, zero elsewhere. -/
def cutShift (ht : 0 ≤ t) (f : ShiftMap M N t) : ShiftMap (cut b M) (cut b N) t where
  app p := (project b N (shift p t)).comp ((f.app p).comp (part b M p).subtype)
  comm := by
    intro p q h x
    apply part_ext b
    intro hq
    rw [cut_map b _ hq]
    change (project b N (shift q t) (f.app q (((cut b M).map h x).val))).val =
      N.map (shift_mono h t) (project b N (shift p t) (f.app p x.val)).val
    rw [project_val b hq, project_val b ((shift_mono h t).trans hq),
      cut_map b _ ((le_shift q ht).trans hq), f.comm]

theorem cutShift_val (ht : 0 ≤ t) (f : ShiftMap M N t) {p : Plane} (hp : shift p t ≤ b)
    (x : (cut b M).obj p) : ((cutShift b ht f).app p x).val = f.app p x.val :=
  project_val b hp _

/-- Simultaneous upper truncation does not increase interleaving distance. -/
theorem cut_inter {ht : 0 ≤ t} (h : Interleaving M N ht) :
    Interleaving (cut b M) (cut b N) ht := by
  obtain ⟨f, g, hf, hg⟩ := h
  refine ⟨cutShift b ht f, cutShift b ht g, ?_, ?_⟩
  · intro p x
    apply part_ext b
    intro hp
    rw [cutShift_val b ht _ hp, cutShift_val b ht _ ((le_shift _ ht).trans hp), cut_map b _ hp, hf]
  · intro p x
    apply part_ext b
    intro hp
    rw [cutShift_val b ht _ hp, cutShift_val b ht _ ((le_shift _ ht).trans hp), cut_map b _ hp, hg]

#print axioms cut_inter
#print axioms cut_pfd

end
end TDA.ConvexPlanar.Corner
