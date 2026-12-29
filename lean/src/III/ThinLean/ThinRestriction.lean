import ThinTransform

/-!
# Restricting a probe to a smaller edge set

Delete every inactive row and column. The corresponding matrix in the
ambient graph factors as a surjection, the restricted matrix and an
injection. This identifies their ranks for every coefficient array.
-/

namespace TensorTDA.Thin

noncomputable section

open scoped Classical
open Module

variable {E K : Type*} [Field K]

def trim (s : Set E) : (E → K) →ₗ[K] (s → K) :=
  LinearMap.funLeft K K Subtype.val

def pad (s : Set E) : (s → K) →ₗ[K] (E → K) :=
  LinearMap.pi fun i => if hi : i ∈ s then LinearMap.proj ⟨i, hi⟩ else 0

theorem pad_apply (s : Set E) (x : s → K) (i : E) :
    pad s x i = if hi : i ∈ s then x ⟨i, hi⟩ else 0 := by
  by_cases hi : i ∈ s <;> simp [pad, hi]

theorem pad_trim (s : Set E) (x : s → K) : trim s (pad s x) = x := by
  funext i
  change pad s x i.val = x i
  rw [pad_apply, dif_pos i.property]

theorem pad_injective (s : Set E) :
    Function.Injective (pad s : (s → K) →ₗ[K] (E → K)) :=
  Function.LeftInverse.injective (pad_trim s)

theorem trim_surjective (s : Set E) :
    Function.Surjective (trim s : (E → K) →ₗ[K] (s → K)) :=
  Function.RightInverse.surjective (pad_trim s)

theorem sum_trim [Fintype E] (s : Set E) (f : E → K) (hf : ∀ i, i ∉ s → f i = 0) :
    ∑ i, f i = ∑ i : s, f i := by
  rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ s)
    (fun i _ h => Classical.byContradiction fun hi => h (hf i hi))]
  exact Finset.sum_subtype _ (fun i => by simp) f

namespace Pattern

variable {R C : Type*} (G : Pattern R C E)

/-- Keep the selected edges and precisely their incident vertices. -/
def subpattern (s : Set E) : Pattern (G.row '' s) (G.col '' s) s where
  row e := ⟨G.row e, e, e.property, rfl⟩
  col e := ⟨G.col e, e, e.property, rfl⟩

variable [Fintype E]

theorem test_padded_apply (s : Set E) (a : E → K) (Y : s → K) (x : C → K) (i : R) :
    G.test a (pad s Y) x i =
      ∑ e : s, if G.row e = i then a e * Y e * x (G.col e) else 0 := by
  rw [test_apply, sum_trim s]
  · refine Finset.sum_congr rfl ?_
    intro e _
    rw [pad_apply, dif_pos e.property]
  · intro e he
    simp [pad_apply, he]

theorem test_padded (s : Set E) (a : E → K) (Y : s → K) :
    G.test a (pad s Y) =
      (pad (G.row '' s)).comp
        (((G.subpattern s).test (trim s a) Y).comp (trim (G.col '' s))) := by
  apply LinearMap.ext
  intro x
  funext i
  rw [test_padded_apply, LinearMap.comp_apply, LinearMap.comp_apply, pad_apply]
  split
  · rw [test_apply]
    apply Finset.sum_congr rfl
    intro e _
    simp only [subpattern, Subtype.mk.injEq]
    rfl
  · rename_i hi
    apply Finset.sum_eq_zero
    intro e _
    exact if_neg (fun he => hi ⟨e, e.property, he⟩)

theorem rank_padded (s : Set E) (a : E → K) (Y : s → K) :
    G.rank a (pad s Y) = (G.subpattern s).rank (trim s a) Y := by
  rw [rank, rank, test_padded, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (trim_surjective _)),
    ← (Submodule.equivMapOfInjective _ (pad_injective _) _).finrank_eq]

end Pattern

end

#print axioms pad_apply
#print axioms pad_trim
#print axioms pad_injective
#print axioms trim_surjective
#print axioms sum_trim
#print axioms Pattern.test_padded_apply
#print axioms Pattern.test_padded
#print axioms Pattern.rank_padded

end TensorTDA.Thin

