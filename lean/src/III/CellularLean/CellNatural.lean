import CellTop

/-!
# Naturality under changes of coefficient diagram and target

An ambient linear map carrying each old submodule into the corresponding
new one induces a map of augmented cellular complexes, simultaneously
with any increase of the target. No injectivity is assumed.
-/

namespace TensorTDA.Cell

variable {K E F : Type*} [Ring K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] {m n : ℕ}

section Ambient

variable (f : E →ₗ[K] F)

def onTable : Table m n E →ₗ[K] Table m n F := (f.compLeft _).compLeft _
def onVert : Vert m n E →ₗ[K] Vert m n F := (onTable f).prodMap f
def onEdge : Edge m n E →ₗ[K] Edge m n F :=
  ((onTable f).prodMap (onTable f)).prodMap f

theorem on_dx (x : Table m n E) : onTable f (diff K x) = diff K (onTable f x) :=
  (diff_map (f.compLeft (Axis n)) x).symm

theorem on_dy (x : Table m n E) : onTable f (dy K x) = dy K (onTable f x) :=
  funext fun i => (diff_map f (x i)).symm

theorem on_spike (p : Grid m n) (x : E) :
    onTable f (spike K p x) = spike K p (f x) := by
  change (fun i j => f ((Pi.single p.1 (Pi.single p.2 x) : Table m n E) i j)) =
    (Pi.single p.1 (Pi.single p.2 (f x)) : Table m n F)
  funext i j
  by_cases hi : i = p.1
  · subst i
    by_cases hj : j = p.2
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  · simp [Pi.single_eq_of_ne hi]

theorem on_mass (x : Table m n E) : f (mass K x) = mass K (onTable f x) := by
  have h : total K (onTable f x) = (f.compLeft _) (total K x) :=
    total_map (f.compLeft (Axis n)) x
  change f (total K (total K x)) = total K (total K (onTable f x))
  rw [h]
  exact (total_map f (total K x)).symm

theorem on_aug (x : Vert m n E) : f (augment K x) = augment K (onVert f x) := by
  change f (mass K x.1 + x.2) = mass K (onTable f x.1) + f x.2
  rw [map_add, on_mass]

theorem on_d₁ (x : Edge m n E) : onVert f (d₁ K x) = d₁ K (onEdge f x) := by
  rcases x with ⟨⟨u,v⟩,w⟩
  change onVert f (d₁ K ((u,v),w)) = d₁ K ((onTable f u,onTable f v),f w)
  rw [d₁_apply,d₁_apply,boundary_apply,boundary_apply]
  refine Prod.ext ?_ rfl
  change onTable f (diff K u + dy K v - spike K ⊤ w) = _
  rw [map_sub,map_add,on_dx,on_dy,on_spike]

theorem on_d₂ (x : Table m n E) : onEdge f (d₂ K x) = d₂ K (onTable f x) := by
  rw [d₂_apply,d₂_apply,square_apply,square_apply]
  change ((onTable f (-dy K x),onTable f (diff K x)),f 0) = _
  rw [map_neg,on_dx,on_dy,map_zero]

end Ambient

section Diagram

variable {L : Grade m n → Submodule K E} {L' : Grade m n → Submodule K F}
    {y z : Grade m n} {f : E →ₗ[K] F}

def Preserves (f : E →ₗ[K] F) (L : Grade m n → Submodule K E)
    (L' : Grade m n → Submodule K F) : Prop :=
  ∀ b x, x ∈ L b → f x ∈ L' b

theorem on_box {r s : ℕ} (hf : Preserves f L L') {x : Table m n E}
    (hx : x ∈ box (inside L) (clip y) r s) :
    onTable f x ∈ box (inside L') (clip y) r s := by
  intro i
  exact ⟨fun j => ⟨hf _ _ ((hx i).1 j).1,
    fun h => (congrArg f (((hx i).1 j).2 h)).trans (map_zero f)⟩,
    fun h => funext fun j => (congrArg f (congrFun ((hx i).2 h) j)).trans (map_zero f)⟩

theorem on_C₀ (hf : Preserves f L L') (h : y ≤ z) {x : Vert m n E} (hx : x ∈ C₀ L y) :
    onVert f x ∈ C₀ L' z := by
  apply C₀_mono (L := L') (fun _ => le_rfl) h
  exact ⟨on_box (y := y) (r := 0) (s := 0) hf hx.1, hf _ _ hx.2.1,
    fun hn => (congrArg f (hx.2.2 hn)).trans (map_zero f)⟩

theorem on_C₁ (hf : Preserves f L L') (h : y ≤ z) {x : Edge m n E} (hx : x ∈ C₁ L y) :
    onEdge f x ∈ C₁ L' z := by
  apply C₁_mono (L := L') (fun _ => le_rfl) h
  exact ⟨⟨on_box (y := y) (r := 1) (s := 0) hf hx.1.1,
    on_box (y := y) (r := 0) (s := 1) hf hx.1.2⟩, hf _ _ hx.2.1,
    fun hn => (congrArg f (hx.2.2 hn)).trans (map_zero f)⟩

theorem on_C₂ (hf : Preserves f L L') (h : y ≤ z) {x : Table m n E} (hx : x ∈ C₂ L y) :
    onTable f x ∈ C₂ L' z :=
  C₂_mono (L := L') (fun _ => le_rfl) h (on_box (y := y) hf hx)

theorem natural (hL : Monotone L) (hL' : Monotone L') (hf : Preserves f L L') (h : y ≤ z) :
    let v : C₀ L y →ₗ[K] C₀ L' z := (onVert f).restrict (fun _ => on_C₀ hf h)
    let e : C₁ L y →ₗ[K] C₁ L' z := (onEdge f).restrict (fun _ => on_C₁ hf h)
    let w : C₂ L y →ₗ[K] C₂ L' z := (onTable f).restrict (fun _ => on_C₂ hf h)
    let a : L y →ₗ[K] L' z := f.restrict (fun x hx => hL' h (hf y x hx))
    a.comp (A y hL) = (A z hL').comp v ∧
    v.comp (D₁ y hL) = (D₁ z hL').comp e ∧
    e.comp (D₂ y hL) = (D₂ z hL').comp w :=
  ⟨LinearMap.ext fun x => Subtype.ext (on_aug f x.val),
    LinearMap.ext fun x => Subtype.ext (on_d₁ f x.val),
    LinearMap.ext fun x => Subtype.ext (on_d₂ f x.val)⟩

end Diagram

#print axioms on_spike
#print axioms on_mass
#print axioms on_aug
#print axioms on_d₁
#print axioms on_d₂
#print axioms on_C₀
#print axioms on_C₁
#print axioms on_C₂
#print axioms natural

end TensorTDA.Cell
