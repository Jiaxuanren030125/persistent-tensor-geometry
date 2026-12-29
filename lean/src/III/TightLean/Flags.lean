import TightWindows
import Mathlib.Data.Fin.Rev

/-!
# Sharp distortion for diagrams of inclusions

For any odd m, two diagrams over the plane have all transition maps injective,
maximum dimension m, window distance one and interleaving distance m.
The argument works over every field. Every coordinate is an upset indicator.
-/

noncomputable section
namespace PTG.TightWindows.Flags

open scoped ENNReal NNReal
universe u
variable {m : ℕ} {p q : Grade 2} {U V : Window 2} {s : ℝ≥0}


/-- A diagram of coordinate spaces specified by increasing finite supports. -/
structure Mask (m : ℕ) where
  sites : Grade 2 → Finset (Fin m)
  mono : ∀ {p q}, p ≤ q → sites p ⊆ sites q

namespace Mask

variable (D E : Mask m) (K : Type u) [Field K]

def span (K : Type u) [Field K] (S : Finset (Fin m)) : Submodule K (Fin m → K) where
  carrier := {v | ∀ i ∉ S, v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy i hi => by change x i + y i = 0; rw [hx i hi, hy i hi, add_zero]
  smul_mem' := fun c x hx i hi => by change c*x i = 0; rw [hx i hi,mul_zero]

lemma span_dim (S : Finset (Fin m)) : Module.finrank K (span K S) = S.card := by
  let f : span K S →ₗ[K] (S → K) :=
    (LinearMap.pi fun i : S => (LinearMap.proj i.val).domRestrict (span K S))
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases k : i ∈ S
    · exact congrFun h ⟨i,k⟩
    · exact (x.property i k).trans (y.property i k).symm
  have hs : Function.Surjective f := by
    intro y
    let x : Fin m → K := fun i => if h : i ∈ S then y ⟨i,h⟩ else 0
    have hx : x ∈ span K S := by intro i k; simp [x,k]
    refine ⟨⟨x,hx⟩,?_⟩
    funext i
    change x i.val = y i
    simp [x,i.property]
  rw [(LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq, Module.finrank_pi, Fintype.card_coe]

abbrev plane : Diagram K 2 where
  obj p := span K (D.sites p)
  map h := Submodule.inclusion (fun _ hx i k => hx i (fun r => k (D.mono h r)))
  ident _ _ := rfl
  comp _ _ _ := rfl

lemma injections : InjectiveMaps (D.plane K) :=
  by
    intro p q h x y e
    have k := congrArg Subtype.val e
    exact Subtype.ext k

lemma rank (U : Window 2) : (D.plane K).rank U = (D.sites U.lo).card :=
  (LinearMap.finrank_range_of_inj (D.injections K U.valid)).trans (span_dim K _)

lemma dim_bound : DimBound (D.plane K) m := by
  intro p
  change Module.finrank K (span K (D.sites p)) ≤ m
  rw [span_dim]
  simpa using Finset.card_le_univ (D.sites p)

def into (U : Window 2) : span K (D.sites U.lo) ≃ₗ[K] (D.plane K).image U :=
  LinearEquiv.ofBijective ((D.plane K).map U.valid).rangeRestrict
    ⟨fun _ _ h => D.injections K U.valid (congrArg Subtype.val h),LinearMap.surjective_rangeRestrict _⟩

private lemma change_basis {S T : Finset (Fin m)} (h : S = T) :
    ∃ e : span K S ≃ₗ[K] span K T, ∀ x, (e x).val = x.val := by
  subst T
  exact ⟨LinearEquiv.refl K _,fun _ => rfl⟩

lemma same (h : D.sites U.lo = E.sites V.lo) :
    ∃ e : (D.plane K).image U ≃ₗ[K] (E.plane K).image V, ∀ x, (e x).val.val = x.val.val := by
  obtain ⟨c,hc⟩ := change_basis K h
  refine ⟨((D.into K U).symm.trans c).trans (E.into K V),?_⟩
  intro x
  obtain ⟨x,rfl⟩ := (D.into K U).surjective x
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact hc x

lemma windows (d : ∀ p, (D.sites p).card ≤ (E.sites (up p 1)).card ∧
      ((D.sites p).card = (E.sites (up p 1)).card → D.sites p = E.sites (up p 1)))
    (e : ∀ p, (E.sites p).card ≤ (D.sites (up p 1)).card ∧
      ((E.sites p).card = (D.sites (up p 1)).card → E.sites p = D.sites (up p 1))) :
    W (D.plane K) (E.plane K) 1 := by
  have l (U : Window 2) :
      (D.sites (U.grow 1).lo).card ≤ (E.sites U.lo).card ∧
      ((D.sites (U.grow 1).lo).card = (E.sites U.lo).card →
        D.sites (U.grow 1).lo = E.sites U.lo) := by
    simpa only [Window.grow, up_down] using d (down U.lo 1)
  have r (U : Window 2) :
      (E.sites (U.grow 1).lo).card ≤ (D.sites U.lo).card ∧
      ((E.sites (U.grow 1).lo).card = (D.sites U.lo).card →
        E.sites (U.grow 1).lo = D.sites U.lo) := by
    simpa only [Window.grow, up_down] using e (down U.lo 1)
  have same_sites (P : Tight (D.plane K) (E.plane K) 1) : D.sites P.left.lo = E.sites P.right.lo := by
    have k := P.equal
    rw [D.rank, E.rank] at k
    rcases P.aligned with a | a
    · rw [a] at k ⊢
      exact ((r _).2 k.symm).symm
    · rw [a] at k ⊢
      exact (l _).2 k
  choose c hc using fun P : Tight (D.plane K) (E.plane K) 1 => D.same E K (U := P.left) (V := P.right) (same_sites P)
  refine ⟨⟨fun U => ?_,fun U => ?_⟩,⟨⟨c,?_⟩⟩⟩
  · rw [D.rank, E.rank]; exact (r U).1
  · rw [D.rank, E.rank]; exact (l U).1
  · intro P Q k x
    apply Subtype.ext
    apply Subtype.ext
    exact (hc Q ((D.plane K).transport k.1 x)).trans (hc P x).symm

end Mask


def gap (m : ℕ) : ℝ := m+1
def A (m : ℕ) (p : Grade 2) := 0 ≤ p 0 ∧ gap m ≤ p 1
def B (m : ℕ) (p : Grade 2) := gap m ≤ p 0 ∧ 0 ≤ p 1
def born (m : ℕ) (p : Grade 2) (j : ℕ) := gap m + j ≤ p 0 ∧ (j:ℝ) ≤ p 1

lemma a_mono (m : ℕ) (h : p ≤ q) (a : A m p) : A m q :=
  ⟨a.1.trans (h 0),a.2.trans (h 1)⟩

lemma b_mono (m : ℕ) (h : p ≤ q) (a : B m p) : B m q :=
  ⟨a.1.trans (h 0),a.2.trans (h 1)⟩

lemma born_mono (m : ℕ) {j : ℕ} (h : p ≤ q) (a : born m p j) : born m q j :=
  ⟨a.1.trans (h 0),a.2.trans (h 1)⟩

/-- True is the forward flag with birth offsets 0,2,2,4,4,...
False is the reverse flag with offsets 1,1,3,3,5,... -/
def level (b : Bool) (i : ℕ) := if b then 2*((i+1)/2) else 2*(i/2)+1

def coord (m : ℕ) (b : Bool) : Equiv.Perm (Fin m) :=
  if b then Equiv.refl _ else Fin.revPerm

lemma twice (b : Bool) (i : Fin m) : coord m b (coord m b i) = i := by
  cases b <;> simp [coord]

def active (b : Bool) (p : Grade 2) (i : Fin m) : Prop :=
  (A m p ∧ (i.val = 0 ∨ B m p)) ∨
    (B m p ∧ born m p (level b (coord m b i).val))

def flag (m : ℕ) (b : Bool) : Mask m := by
  classical
  refine ⟨fun p => Finset.univ.filter (active b p), ?_⟩
  intro p q h
  apply Finset.monotone_filter_right
  intro i _ a
  rcases a with ⟨u,k⟩ | ⟨u,k⟩
  · exact Or.inl ⟨a_mono _ h u,k.imp_right (b_mono _ h)⟩
  · exact Or.inr ⟨b_mono _ h u,born_mono _ h k⟩

lemma mem_flag (b : Bool) (i : Fin m) :
    i ∈ (flag m b).sites p ↔ active b p i := by
  classical
  simp [flag]

def ordered (m : ℕ) (b : Bool) (p : Grade 2) :=
  ((flag m b).sites p).map (coord m b).toEmbedding

lemma mem_ordered (b : Bool) (i : Fin m) :
    i ∈ ordered m b p ↔ active b p (coord m b i) := by
  constructor
  · intro k
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp k
    change active b p (coord m b (coord m b j))
    rw [twice]
    exact (mem_flag _ _).mp hj
  · intro k
    exact Finset.mem_map.mpr ⟨coord m b i,(mem_flag _ _).mpr k, twice _ _⟩

lemma ordered_card (m : ℕ) (b : Bool) (p : Grade 2) :
    (ordered m b p).card = ((flag m b).sites p).card := Finset.card_map _

lemma moving (a : ¬A m p) (c : B m p) (b : Bool) (i : Fin m) :
    i ∈ ordered m b p ↔ born m p (level b i.val) := by
  rw [mem_ordered]
  simp [active,a,c,twice]

lemma born_step {i j : ℕ} (u : born m p i) (k : j ≤ i+1) :
    born m (up p 1) j := by
  have h : (j:ℝ) ≤ i+1 := by exact_mod_cast k
  simp only [born,up,NNReal.coe_one] at u ⊢
  constructor <;> linarith

lemma raises (c : B m p) (b : Bool) (i : Fin m) (e : born m (up p 1) (level b i.val)) :
    i ∈ ordered m b (up p 1) := by
  rw [mem_ordered]
  refine Or.inr ⟨b_mono _ (le_up _ _) c, ?_⟩
  rwa [twice]

lemma ordered_subset (a : ¬A m p) (c : B m p) (b : Bool) :
    ordered m b p ⊆ ordered m (!b) (up p 1) := by
  intro i hi
  apply raises c
  exact born_step ((moving a c b i).mp hi) (by cases b <;> simp [level] <;> omega)

/-- Equality at the moving arm forces every coordinate to be active.
Membership of index i forces membership of index i+1 after a one-step
change of layer, and index zero is present after the first step. -/
lemma saturation (a : ¬A m p) (c : B m p) (b : Bool)
    (e : ordered m b p = ordered m (!b) (up p 1)) :
    ordered m b p = Finset.univ := by
  have all (j : ℕ) (hj : j < m) : (⟨j,hj⟩ : Fin m) ∈ ordered m b p := by
    induction j with
    | zero =>
      rw [e]
      apply raises c
      have start : born m p 0 := by simpa [born,B] using c
      exact born_step start (by cases b <;> simp [level])
    | succ j ih =>
      have prev := (moving a c b ⟨j,by omega⟩).mp (ih (by omega))
      rw [e]
      apply raises c
      exact born_step prev (by cases b <;> simp [level]; omega)
  exact Finset.eq_univ_of_forall fun i => all _ i.isLt

theorem compare (m : ℕ) (b : Bool) (p : Grade 2) :
    ((flag m b).sites p).card ≤ ((flag m (!b)).sites (up p 1)).card ∧
    (((flag m b).sites p).card = ((flag m (!b)).sites (up p 1)).card →
      (flag m b).sites p = (flag m (!b)).sites (up p 1)) := by
  by_cases k : ¬A m p ∧ B m p
  · have inc := ordered_subset k.1 k.2 b
    have le := Finset.card_le_card inc
    rw [ordered_card,ordered_card] at le
    refine ⟨le,?_⟩
    intro e
    have h := Finset.eq_of_subset_of_card_le inc
      (by rw [ordered_card,ordered_card]; exact e.ge)
    have full : ((flag m b).sites p).card = Fintype.card (Fin m) := by
      rw [← ordered_card,saturation k.1 k.2 b h,Finset.card_univ]
    exact (Finset.eq_univ_of_card _ full).trans
      (Finset.eq_univ_of_card _ (e.symm.trans full)).symm
  · have inc : (flag m b).sites p ⊆ (flag m (!b)).sites (up p 1) := by
      intro i hi
      rw [mem_flag] at hi ⊢
      have hu := le_up p 1
      rcases hi with ⟨a,e⟩ | ⟨c,_⟩
      · exact Or.inl ⟨a_mono _ hu a,e.imp_right (b_mono _ hu)⟩
      · have a : A m p := Classical.byContradiction fun h => k ⟨h,c⟩
        exact Or.inl ⟨a_mono _ hu a,Or.inr (b_mono _ hu c)⟩
    exact ⟨Finset.card_le_card inc, fun e => Finset.eq_of_subset_of_card_le inc e.ge⟩

variable (K : Type u) [Field K]

abbrev X (K : Type u) [Field K] (m : ℕ) := (flag m true).plane K
abbrev Y (K : Type u) [Field K] (m : ℕ) := (flag m false).plane K

theorem unit_pass (m : ℕ) : W (X K m) (Y K m) 1 :=
  (flag m true).windows (flag m false) K (compare m true) (compare m false)


def a (m : ℕ) : Grade 2 := fun i => if i = 0 then 0 else gap m
def b (m : ℕ) : Grade 2 := fun i => if i = 0 then gap m else 0
def c (m : ℕ) : Grade 2 := fun _ => gap m

lemma gap_pos (m : ℕ) : 0 < gap m := by unfold gap; positivity

lemma a_le (m : ℕ) : a m ≤ c m := by
  intro i
  unfold a c
  split <;> first | exact le_rfl | exact (gap_pos m).le

lemma b_le (m : ℕ) : b m ≤ c m := by
  intro i
  unfold b c
  split <;> first | exact le_rfl | exact (gap_pos m).le

lemma anchor_a (m : ℕ) : A m (a m) := by simp [A,a]
lemma anchor_b (m : ℕ) : B m (b m) := by simp [B,b]

lemma first_only (h : (s:ℝ) < gap m) : ¬ B m (up (a m) s) := by
  intro e
  have x : gap m ≤ 0 + (s:ℝ) := e.1
  exact h.not_ge (by simpa using x)

lemma second_only (h : (s:ℝ) < gap m) : ¬ A m (up (b m) s) := by
  intro e
  have x : gap m ≤ 0 + (s:ℝ) := e.2
  exact h.not_ge (by simpa using x)

lemma reached (m : ℕ) (b' : Bool) : (flag m b').sites (c m) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  exact (mem_flag b' i).mpr (Or.inl
    ⟨a_mono _ (a_le _) (anchor_a _), Or.inr (b_mono _ (b_le _) (anchor_b _))⟩)

theorem maximum (m : ℕ) (b' : Bool) :
    Module.finrank K (((flag m b').plane K).obj (c m)) = m := by
  change Module.finrank K (Mask.span K ((flag m b').sites (c m))) = m
  rw [Mask.span_dim,reached,Finset.card_univ,Fintype.card_fin]

lemma first_active (m : ℕ) [NeZero m] : active true (a m) (0 : Fin m) :=
  Or.inl ⟨anchor_a _, Or.inl rfl⟩

lemma second_active (m : ℕ) [NeZero m] : active true (b m) (0 : Fin m) := by
  refine Or.inr ⟨anchor_b _, ?_⟩
  simp [coord,level,born,b]

def gen [NeZero m] (h : active true p (0 : Fin m)) : (X K m).obj p :=
  ⟨Pi.single 0 1,by
    intro i hi
    have k : i ≠ 0 := by rintro rfl; exact hi ((mem_flag true _).mpr h)
    exact Pi.single_eq_of_ne k _⟩

lemma rank_floor [NeZero m] (r : Ranks (X K m) (Y K m) s) : 1 ≤ s := by
  by_contra! hs
  have hs' : (s:ℝ) < 1 := by exact_mod_cast hs
  have hg : (s:ℝ) < gap m := by unfold gap; linarith
  have no : (flag m false).sites (up (b m) s) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i h
    rcases (mem_flag false i).mp h with ⟨k,_⟩ | ⟨_,k⟩
    · exact second_only hg k
    · have w : ((level false (coord m false i).val : ℕ):ℝ) ≤ 0 + (s:ℝ) := k.2
      have v : 1 ≤ ((level false (coord m false i).val : ℕ):ℝ) := by
        exact_mod_cast (show 1 ≤ level false (coord m false i).val by simp [level])
      linarith
  let U : Window 2 := ⟨up (b m) s,up (b m) s,le_rfl⟩
  have k := r.left U
  rw [(flag m true).rank K,(flag m false).rank K] at k
  change ((flag m true).sites (down (up (b m) s) s)).card ≤
    ((flag m false).sites (up (b m) s)).card at k
  rw [down_up,no,Finset.card_empty] at k
  exact (Finset.card_pos.mpr ⟨0,(mem_flag true _).mpr (second_active m)⟩).not_ge k

theorem rank_value (m : ℕ) [NeZero m] : dR (X K m) (Y K m) = 1 := by
  apply le_antisymm
  · simpa using (unit_pass K m).toRanks.bound
  · refine le_iInf fun _ => le_iInf fun h => ?_
    exact_mod_cast rank_floor K h

theorem window_value (m : ℕ) [NeZero m] : dW (X K m) (Y K m) = 1 := by
  apply le_antisymm
  · simpa using (unit_pass K m).bound
  · exact (rank_value K m).ge.trans (dR_le_dW _ _)

/-- A proposed interleaving would have to send the same first coordinate
into the fixed first line and the reverse flag at the moving arm.
The reverse flag misses the first direction until the final step. -/
theorem lower [NeZero m] (odd : m%2 = 1) (h : Interleaved (X K m) (Y K m) s) :
    (m:ℝ≥0) ≤ s := by
  by_contra! hs
  have hs' : (s:ℝ) < m := by exact_mod_cast hs
  have hg : (s:ℝ) < gap m := by unfold gap; linarith
  obtain ⟨f,g,fg,_⟩ := h
  let x := gen K (first_active m)
  let y := gen K (second_active m)
  let u := f.app (a m) x
  let v := f.app (b m) y
  have hxy : (X K m).map (a_le m) x = (X K m).map (b_le m) y := rfl
  have e := congrArg (f.app (c m)) hxy
  rw [f.natural,f.natural] at e
  have uv : u.val = v.val := congrArg Subtype.val e
  have absent : (0:Fin m) ∉ (flag m false).sites (up (b m) s) := by
    intro z
    rcases (mem_flag false _).mp z with ⟨k,_⟩ | ⟨_,k⟩
    · exact second_only hg k
    · have n : level false (coord m false (0:Fin m)).val = m := by
        simp [coord,level]
        omega
      have w : ((level false (coord m false (0:Fin m)).val : ℕ):ℝ) ≤ 0 + (s:ℝ) := k.2
      rw [n] at w
      linarith
  have uzero : u = 0 := by
    apply Subtype.ext
    funext i
    by_cases h : i = 0
    · subst i
      exact (congrFun uv 0).trans (v.property 0 absent)
    · apply u.property
      intro k
      rcases (mem_flag false _).mp k with ⟨_,l | l⟩ | ⟨l,_⟩
      · exact h (Fin.ext l)
      · exact first_only hg l
      · exact first_only hg l
  have ret := fg (a m) x
  change g.app _ u = _ at ret
  rw [uzero,map_zero] at ret
  have xzero : x = 0 := ((flag m true).injections K _)
    (ret.symm.trans (map_zero _).symm)
  have k := congrFun (congrArg Subtype.val xzero) 0
  change (Pi.single (0:Fin m) (1:K) : Fin m → K) 0 = 0 at k
  simp at k

theorem interleaving_value (m : ℕ) [NeZero m] (odd : m%2 = 1) :
    dI (X K m) (Y K m) = m := by
  apply le_antisymm
  · have up := (unit_pass K m).of_injective ((flag m true).injections K)
      ((flag m false).injections K) ((flag m true).dim_bound K)
    have eq : oddFactor m = m := by unfold oddFactor; omega
    simpa [eq] using up.bound
  · refine le_iInf fun _ => le_iInf fun h => ?_
    exact_mod_cast lower K odd h


def cuts (m : ℕ) (b' : Bool) : Finset ℝ :=
  insert 0 (insert (gap m) ((Finset.univ : Finset (Fin m)).biUnion fun i =>
    {((level b' i.val : ℕ) : ℝ),gap m + level b' i.val}))

theorem gridded (m : ℕ) (b' : Bool) :
    Gridded ((flag m b').plane K) (cuts m b') := by
  intro p q h cell
  have z (i : Fin 2) := cell i 0 (by simp [cuts])
  have v (i : Fin 2) := cell i (gap m) (by simp [cuts])
  have eq : (flag m b').sites p = (flag m b').sites q := by
    ext i
    let j := coord m b' i
    have a : A m p ↔ A m q := and_congr (z 0) (v 1)
    have b : B m p ↔ B m q := and_congr (v 0) (z 1)
    have l : ((level b' j.val:ℕ):ℝ) ∈ cuts m b' := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩))
      exact Finset.mem_insert_self _ _
    have u : gap m + level b' j.val ∈ cuts m b' := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩))
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
    have k : born m p (level b' j.val) ↔ born m q (level b' j.val) :=
      and_congr (cell 0 _ u) (cell 1 _ l)
    rw [mem_flag,mem_flag]
    unfold active
    rw [a,b,k]
  refine ⟨(flag m b').injections K h,?_⟩
  intro x
  exact ⟨⟨x.val,by
    rw [eq]
    exact x.property⟩, rfl⟩

/-- The one-sided odd factor is attained for every positive rank budget.
For even budgets the construction uses the previous odd dimension. -/
theorem sharp (r : ℕ) (hr : 1 ≤ r) :
    ∃ M N : Diagram K 2, Constructible M ∧ Constructible N ∧
      InjectiveMaps M ∧ InjectiveMaps N ∧ DimBound M r ∧ DimBound N r ∧
      dR M N = 1 ∧ dW M N = 1 ∧ dI M N = oddFactor r := by
  let m := oddFactor r
  have hm : m ≤ r := by unfold m oddFactor; omega
  haveI : NeZero m := ⟨by unfold m oddFactor; omega⟩
  have odd : m%2 = 1 := by unfold m oddFactor; omega
  exact ⟨X K m,Y K m,⟨_,gridded K m true⟩,⟨_,gridded K m false⟩,
    (flag m true).injections K,(flag m false).injections K,
    (fun p => ((flag m true).dim_bound K p).trans hm),
    (fun p => ((flag m false).dim_bound K p).trans hm),
    rank_value K m,window_value K m,interleaving_value K m odd⟩

#print axioms Mask.windows
#print axioms saturation
#print axioms unit_pass
#print axioms maximum
#print axioms rank_value
#print axioms window_value
#print axioms interleaving_value
#print axioms sharp

end PTG.TightWindows.Flags

