import Flags

/-!
# One-sided distortion on the plane over arbitrary fields

The two modules are direct sums of explicitly specified order-convex
indicators. A single principal label and pairs of short duplicate labels
yield rank budgets r and r+2 for odd r. Distances use all real grades.
-/

noncomputable section
namespace PTG.TightWindows.Stairs

open scoped ENNReal NNReal
open Flags.Mask
universe u
variable {m k : ℕ} {p q r : Grade 2} {U V : Window 2} {t : ℝ≥0}


structure Family (m : ℕ) where
  has : Grade 2 → Fin m → Prop
  convex : ∀ {p q r : Grade 2}, p ≤ q → q ≤ r → ∀ i, has p i → has r i → has q i

namespace Family

variable (D E : Family m)

def sites (p : Grade 2) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (D.has p)

def hits (U : Window 2) := D.sites U.lo ∩ D.sites U.hi

lemma mem_site (p : Grade 2) (i : Fin m) : i ∈ D.sites p ↔ D.has p i := by
  classical
  simp [sites]

lemma mem_hit (U : Window 2) (i : Fin m) :
    i ∈ D.hits U ↔ D.has U.lo i ∧ D.has U.hi i := by
  simp [hits,mem_site]

variable (K : Type u) [Field K]

def restrictTo (S : Finset (Fin m)) : (Fin m → K) →ₗ[K] span K S :=
  ((LinearMap.pi fun i => if i ∈ S then (LinearMap.proj i : (Fin m → K) →ₗ[K] K) else 0)
    ).codRestrict (span K S) (by
      intro x i hi
      change (if i ∈ S then (LinearMap.proj i : (Fin m → K) →ₗ[K] K) else 0) x = 0
      rw [if_neg hi,LinearMap.zero_apply])

lemma restrict_in {S : Finset (Fin m)} {i : Fin m} (h : i ∈ S) (x : Fin m → K) :
    (restrictTo K S x).val i = x i := by
  change (if i ∈ S then (LinearMap.proj i : (Fin m → K) →ₗ[K] K) else 0) x = _
  rw [if_pos h]
  rfl

def maps (_l : p ≤ q) : span K (D.sites p) →ₗ[K] span K (D.sites q) :=
  (restrictTo K (D.sites q)).domRestrict (span K (D.sites p))

lemma mapped (l : p ≤ q) {i : Fin m} (h : D.has q i) (x : span K (D.sites p)) :
    (D.maps K l x).val i = x.val i := restrict_in K ((D.mem_site _ _).mpr h) _

lemma absent (x : span K (D.sites p)) {i : Fin m} (h : ¬D.has p i) :
    x.val i = 0 := x.property _ (mt (D.mem_site _ _).mp h)

lemma mapped_zero (l : p ≤ q) {i : Fin m} (x : span K (D.sites p))
    (h : x.val i = 0) : (D.maps K l x).val i = 0 := by
  by_cases a : D.has q i
  · rw [D.mapped K l a,h]
  · exact D.absent K _ a

abbrev plane : Diagram K 2 where
  obj p := span K (D.sites p)
  map h := D.maps K h
  ident p x := by
    apply Subtype.ext
    funext i
    by_cases h : D.has p i
    · exact D.mapped K _ h x
    · exact (D.absent K _ h).trans (D.absent K x h).symm
  comp := by
    intro p q r a b x
    apply Subtype.ext
    funext i
    by_cases hr : D.has r i
    · rw [D.mapped K b hr,D.mapped K (a.trans b) hr]
      by_cases hp : D.has p i
      · exact D.mapped K _ (D.convex a b i hp hr) x
      · exact (D.mapped_zero K a x (D.absent K x hp)).trans (D.absent K x hp).symm
    · exact (D.absent K _ hr).trans (D.absent K _ hr).symm

lemma supported (x : (D.plane K).image U) : x.val.val ∈ span K (D.hits U) := by
  intro i h
  by_cases u : D.has U.hi i
  · have l : ¬D.has U.lo i := fun k => h ((D.mem_hit _ _).mpr ⟨k,u⟩)
    obtain ⟨v,hv⟩ := x.property
    rw [← hv]
    exact D.mapped_zero K U.valid v (D.absent K v l)
  · exact D.absent K x.val u

def identify (U : Window 2) : (D.plane K).image U ≃ₗ[K] span K (D.hits U) := by
  let f := ((span K (D.sites U.hi)).subtype.domRestrict ((D.plane K).image U)).codRestrict
    (span K (D.hits U)) (D.supported K)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    have k := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext k)
  · intro y
    let z : span K (D.sites U.lo) :=
      ⟨y.val,fun i k => y.property i (fun w => k (Finset.mem_inter.mp w).1)⟩
    refine ⟨⟨D.maps K U.valid z,z,rfl⟩,Subtype.ext ?_⟩
    funext i
    by_cases hi : D.has U.hi i
    · exact D.mapped K U.valid hi z
    · exact (D.absent K (D.maps K U.valid z) hi).trans
        (y.property i (fun w => hi ((D.mem_hit _ _).mp w).2)).symm

lemma rank (U : Window 2) : (D.plane K).rank U = (D.hits U).card :=
  (D.identify K U).finrank_eq.trans (span_dim _ _)

lemma transport_coord (h : U ≤ V) (x : (D.plane K).image U) (i : Fin m) :
    ((D.plane K).transport h x).val.val i = if i ∈ D.hits V then x.val.val i else 0 := by
  split
  · next hi => exact D.mapped K h.2 ((D.mem_hit _ _).mp hi).2 x.val
  · next hi => exact D.supported K _ _ hi

private lemma change_labels {S T : Finset (Fin m)} (h : S = T) :
    ∃ e : span K S ≃ₗ[K] span K T, ∀ x, (e x).val = x.val := by
  subst T
  exact ⟨LinearEquiv.refl K _,fun _ => rfl⟩

lemma same (h : D.hits U = E.hits V) :
    ∃ e : (D.plane K).image U ≃ₗ[K] (E.plane K).image V, ∀ x, (e x).val.val = x.val.val := by
  obtain ⟨f,hf⟩ := change_labels K h
  refine ⟨((D.identify K U).trans f).trans (E.identify K V).symm,?_⟩
  intro x
  have e := (E.identify K V).apply_symm_apply (f (D.identify K U x))
  exact (congrArg Subtype.val e).trans (hf _)

def Controlled (D E : Family m) : Prop :=
  ∀ U, (D.hits (U.grow 1)).card ≤ (E.hits U).card ∧
    ((D.hits (U.grow 1)).card = (E.hits U).card → D.hits (U.grow 1) = E.hits U)

lemma windows (a : Controlled D E) (b : Controlled E D) : W (D.plane K) (E.plane K) 1 := by
  have equal (P : Tight (D.plane K) (E.plane K) 1) : D.hits P.left = E.hits P.right := by
    have k := P.equal
    rw [D.rank,E.rank] at k
    rcases P.aligned with h | h
    · rw [h] at k ⊢
      exact ((b _).2 k.symm).symm
    · rw [h] at k ⊢
      exact (a _).2 k
  choose e he using fun P : Tight (D.plane K) (E.plane K) 1 =>
    D.same E K (U := P.left) (V := P.right) (equal P)
  refine ⟨⟨fun U => ?_,fun U => ?_⟩,⟨⟨e,?_⟩⟩⟩
  · rw [D.rank,E.rank]; exact (b U).1
  · rw [D.rank,E.rank]; exact (a U).1
  · intro P Q h x
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rw [he,D.transport_coord,E.transport_coord,he,equal Q]

end Family


abbrev Idx (k : ℕ) := Fin (2*k+1)

def D (k : ℕ) : ℝ := 4*k
def L (k : ℕ) : ℝ := 2*(D k+1)+1
def E (k : ℕ) : ℝ≥0 := 4*k+1
def start (i : Idx k) : ℝ := ↑(2*((i.val+1)/2) : ℕ)

def arm (k : ℕ) (p : Grade 2) : Prop :=
  (0 ≤ p 0 ∧ L k ≤ p 1) ∨ (L k ≤ p 0 ∧ 0 ≤ p 1)

def Source (k : ℕ) : Family (2*k+1) where
  has p i := if i.val = 0 then arm k p ∧ p 0 < L k + D k
    else L k + start i ≤ p 0 ∧ p 0 < L k + D k - start i ∧ 0 ≤ p 1
  convex := by
    intro p q r h g i
    split
    · rintro ⟨a,_⟩ ⟨_,b⟩
      refine ⟨?_,(g 0).trans_lt b⟩
      rcases a with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inl ⟨a.trans (h 0),b.trans (h 1)⟩
      · exact Or.inr ⟨a.trans (h 0),b.trans (h 1)⟩
    · exact fun a b => ⟨a.1.trans (h 0),(g 0).trans_lt b.2.1,a.2.2.trans (h 1)⟩

def Target (k : ℕ) : Family (2*k+1) where
  has p i := if i.val = 0 then 1 ≤ p 0 ∧ L k + 1 ≤ p 1 ∧ p 0 < L k + D k + 1
    else L k + start i - 1 ≤ p 0 ∧ p 0 < L k + D k - start i + 1 ∧ 1 ≤ p 1
  convex := by
    intro p q r h g i
    split
    · exact fun a b => ⟨a.1.trans (h 0),a.2.1.trans (h 1),(g 0).trans_lt b.2.2⟩
    · exact fun a b => ⟨a.1.trans (h 0),(g 0).trans_lt b.2.1,a.2.2.trans (h 1)⟩

lemma source_zero (k : ℕ) (U : Window 2) :
    0 ∈ (Source k).hits U ↔ arm k U.lo ∧ U.hi 0 < L k + D k := by
  rw [Family.mem_hit]
  simp only [Source, Fin.val_zero, if_true]
  exact ⟨fun a => ⟨a.1.1,a.2.2⟩,fun a => ⟨⟨a.1,(U.valid 0).trans_lt a.2⟩,
    ⟨a.1.imp (fun h => ⟨h.1.trans (U.valid 0),h.2.trans (U.valid 1)⟩)
      (fun h => ⟨h.1.trans (U.valid 0),h.2.trans (U.valid 1)⟩),a.2⟩⟩⟩

lemma target_zero (k : ℕ) (U : Window 2) :
    0 ∈ (Target k).hits U ↔ 1 ≤ U.lo 0 ∧ L k+1 ≤ U.lo 1 ∧ U.hi 0 < L k + D k + 1 := by
  rw [Family.mem_hit]
  simp only [Target, Fin.val_zero, if_true]
  exact ⟨fun a => ⟨a.1.1,a.1.2.1,a.2.2.2⟩,fun a =>
    ⟨⟨a.1,a.2.1,(U.valid 0).trans_lt a.2.2⟩,
      ⟨a.1.trans (U.valid 0),a.2.1.trans (U.valid 1),a.2.2⟩⟩⟩

lemma source_pos {i : Idx k} (u : i.val ≠ 0) (U : Window 2) :
    i ∈ (Source k).hits U ↔
    L k + start i ≤ U.lo 0 ∧ U.hi 0 < L k + D k - start i ∧ 0 ≤ U.lo 1 := by
  rw [Family.mem_hit]
  simp only [Source,u,if_false]
  exact ⟨fun a => ⟨a.1.1,a.2.2.1,a.1.2.2⟩,fun a =>
    ⟨⟨a.1,(U.valid 0).trans_lt a.2.1,a.2.2⟩,
      ⟨a.1.trans (U.valid 0),a.2.1,a.2.2.trans (U.valid 1)⟩⟩⟩

lemma target_pos {i : Idx k} (u : i.val ≠ 0) (U : Window 2) :
    i ∈ (Target k).hits U ↔
    L k + start i - 1 ≤ U.lo 0 ∧ U.hi 0 < L k + D k - start i + 1 ∧ 1 ≤ U.lo 1 := by
  rw [Family.mem_hit]
  simp only [Target,u,if_false]
  exact ⟨fun a => ⟨a.1.1,a.2.2.1,a.1.2.2⟩,fun a =>
    ⟨⟨a.1,(U.valid 0).trans_lt a.2.1,a.2.2⟩,
      ⟨a.1.trans (U.valid 0),a.2.1,a.2.2.trans (U.valid 1)⟩⟩⟩

lemma target_control (k : ℕ) : Family.Controlled (Target k) (Source k) := by
  intro U
  have sub : (Target k).hits (U.grow 1) ⊆ (Source k).hits U := by
    intro i hi
    by_cases z : i.val = 0
    · have e : i = 0 := Fin.ext z
      subst i
      rw [target_zero] at hi
      rw [source_zero]
      simp only [Window.grow,arm,down,up,NNReal.coe_one] at hi ⊢
      exact ⟨Or.inl ⟨by linarith,by linarith⟩,by linarith⟩
    · rw [target_pos z] at hi
      rw [source_pos z]
      simp only [Window.grow,down,up,NNReal.coe_one] at hi ⊢
      exact ⟨by linarith,by linarith,by linarith⟩
  exact ⟨Finset.card_le_card sub,fun e => Finset.eq_of_subset_of_card_le sub e.ge⟩

lemma start_ge {i : Idx k} (h : i.val ≠ 0) : 2 ≤ start i := by
  unfold start
  exact_mod_cast (show 2 ≤ (2*((i.val+1)/2) : ℕ) by omega)

lemma bounded_index {i : Idx k} (z : i.val ≠ 0) (u : i ∈ (Source k).hits U) :
    i.val + 2 < 2*k+1 := by
  have a := (source_pos z U).mp u
  by_contra! e
  have b : 2*(k:ℝ) ≤ start i := by
    unfold start
    exact_mod_cast (show 2*k ≤ 2*((i.val+1)/2) by omega)
  unfold D at a
  linarith [U.valid 0]

def bump (h : 0 < k) (i : Idx k) : Idx k :=
  if i.val = 0 then ⟨1,by omega⟩ else ⟨min (i.val+2) (2*k),by omega⟩

lemma bump_val (h : 0 < k) {i : Idx k} (u : i ∈ (Source k).hits U) :
    (bump h i).val = if i.val = 0 then 1 else i.val+2 := by
  by_cases z : i.val = 0
  · simp [bump,z]
  · have a := bounded_index z u
    simp [bump,z,min_eq_left (show i.val+2 ≤ 2*k by omega)]

lemma bump_hit (h : 0 < k) {i : Idx k} (z : i.val ≠ 0)
    (u : i ∈ (Source k).hits (U.grow 1)) : bump h i ∈ (Target k).hits U := by
  have e := bump_val h u
  rw [if_neg z] at e
  have d : start (bump h i) = start i + 2 := by
    unfold start
    exact_mod_cast (show 2*(((bump h i).val+1)/2) = 2*((i.val+1)/2)+2 by omega)
  rw [target_pos (show (bump h i).val ≠ 0 by omega)]
  rw [source_pos z] at u
  simp only [Window.grow,up,down,NNReal.coe_one] at u
  exact ⟨by linarith,by linarith,by linarith⟩


lemma source_control (h : 0 < k) : Family.Controlled (Source k) (Target k) := by
  intro U
  let j : Idx k := ⟨1,by omega⟩
  let l : Idx k := ⟨2,by omega⟩
  have jv : j.val = 1 := rfl
  have lv : l.val = 2 := rfl
  have j0 : j.val ≠ 0 := by omega
  have l0 : l.val ≠ 0 := by omega
  have js : start j = 2 := by norm_num [start,j]
  have ls : start l = 2 := by norm_num [start,l]
  by_cases z : ∃ i ∈ (Target k).hits U, i.val ≠ 0
  · obtain ⟨i,hi,zi⟩ := z
    have si := start_ge zi
    rw [target_pos zi] at hi
    have hj : j ∈ (Target k).hits U := by
      rw [target_pos j0]
      exact ⟨by linarith,by linarith,hi.2.2⟩
    have hl : l ∈ (Target k).hits U := by
      rw [target_pos l0]
      exact ⟨by linarith,by linarith,hi.2.2⟩
    have inj : ((Source k).hits (U.grow 1)).card ≤ (((Target k).hits U).erase l).card := by
      apply Finset.card_le_card_of_injOn (bump h)
      · intro a ha
        have va := bump_val h ha
        apply Finset.mem_erase.mpr
        constructor
        · intro e
          rw [e] at va
          split at va <;> omega
        · by_cases az : a.val = 0
          · have e : bump h a = j := Fin.ext (by rw [va,if_pos az,jv])
            rwa [e]
          · exact bump_hit h az ha
      · intro a ha b hb e
        have k := congrArg Fin.val e
        rw [bump_val h ha,bump_val h hb] at k
        exact Fin.ext (by split_ifs at k <;> omega)
    have strict := inj.trans_lt (Finset.card_erase_lt_of_mem hl)
    exact ⟨strict.le,fun e => (strict.ne e).elim⟩
  · have sub : (Source k).hits (U.grow 1) ⊆ (Target k).hits U := by
      intro i hi
      by_cases zi : i.val = 0
      · have e : i = 0 := Fin.ext zi
        subst i
        rw [source_zero] at hi
        rw [target_zero]
        simp only [arm,Window.grow,up,down,NNReal.coe_one] at hi
        rcases hi with ⟨a|a,b⟩
        · exact ⟨by linarith,by linarith,by linarith⟩
        · exfalso
          apply z
          refine ⟨j,?_,j0⟩
          rw [target_pos j0]
          exact ⟨by linarith,by linarith,by linarith⟩
      · exact (z ⟨bump h i,bump_hit h zi hi,by rw [bump_val h hi,if_neg zi]; omega⟩).elim
    exact ⟨Finset.card_le_card sub,fun e => Finset.eq_of_subset_of_card_le sub e.ge⟩

variable (K : Type u) [Field K]

abbrev X (K : Type u) [Field K] (k : ℕ) := (Source k).plane K
abbrev Y (K : Type u) [Field K] (k : ℕ) := (Target k).plane K

theorem unit_pass (h : 0 < k) : W (X K k) (Y K k) 1 :=
  (Source k).windows (Target k) K (source_control h) (target_control k)

def a (k : ℕ) : Grade 2 := fun i => if i = 0 then 0 else L k
def b (k : ℕ) : Grade 2 := fun i => if i = 0 then L k else 0
def c (k : ℕ) : Grade 2 := fun _ => L k

lemma D_pos (h : 0 < k) : 0 < D k := by unfold D; positivity
lemma L_pos (k : ℕ) : 0 < L k := by unfold L D; positivity
lemma delay (k : ℕ) : (E k : ℝ) = D k + 1 := by simp [D,E]

lemma a_le (k : ℕ) : a k ≤ c k := by
  intro i
  unfold a c
  split <;> first | exact le_rfl | exact (L_pos k).le

lemma b_le (k : ℕ) : b k ≤ c k := by
  intro i
  unfold b c
  split <;> first | exact le_rfl | exact (L_pos k).le

lemma a_live (k : ℕ) : (Source k).has (a k) 0 := by
  simp only [Source,Fin.val_zero,if_true,arm]
  exact ⟨Or.inl ⟨le_rfl,le_rfl⟩,by change 0 < L k + D k; unfold L D; positivity⟩

lemma b_live (h : 0 < k) : (Source k).has (b k) 0 := by
  simp only [Source,Fin.val_zero,if_true,arm]
  exact ⟨Or.inr ⟨le_rfl,le_rfl⟩,lt_add_of_pos_right _ (D_pos h)⟩

lemma c_live (h : 0 < k) : (Source k).has (c k) 0 := by
  simp only [Source,Fin.val_zero,if_true,arm]
  exact ⟨Or.inr ⟨le_rfl,(L_pos k).le⟩,lt_add_of_pos_right _ (D_pos h)⟩

theorem rank_lower (r : Ranks (X K k) (Y K k) t) : 1 ≤ t := by
  by_contra! u
  have e : (t:ℝ) < 1 := by exact_mod_cast u
  let U : Window 2 := ⟨up (a k) t,up (a k) t,le_rfl⟩
  have no : (Target k).hits U = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    by_cases z : i.val = 0
    · have iz : i = 0 := Fin.ext z
      subst i
      rw [target_zero] at hi
      have h : (1:ℝ) ≤ 0+t := hi.1
      linarith
    · rw [target_pos z] at hi
      have h : L k + start i - 1 ≤ 0+t := hi.1
      linarith [start_ge z,L_pos k]
  have yes : 0 ∈ (Source k).hits (U.grow t) := by
    rw [source_zero]
    change arm k (down (up (a k) t) t) ∧ up (up (a k) t) t 0 < L k + D k
    rw [down_up]
    refine ⟨Or.inl ⟨le_rfl,le_rfl⟩,?_⟩
    change 0+(t:ℝ)+t < L k + D k
    unfold L D
    linarith [show (0:ℝ) ≤ k by positivity]
  have le := r.left U
  rw [(Source k).rank K,(Target k).rank K,no,Finset.card_empty] at le
  exact (Finset.card_pos.mpr ⟨0,yes⟩).not_ge le

theorem unit_window (h : 0 < k) : dW (X K k) (Y K k) = 1 := by
  apply le_antisymm
  · simpa using (unit_pass K h).bound
  · refine le_iInf fun _ => le_iInf fun w => ?_
    exact_mod_cast rank_lower K w.toRanks


def gen (v : (Source k).has p 0) : (X K k).obj p :=
  ⟨Pi.single 0 1,by
    intro i h
    have u : i ≠ 0 := by rintro rfl; exact h (((Source k).mem_site p 0).mpr v)
    exact Pi.single_eq_of_ne u _⟩

lemma gen_map (l : p ≤ q) (v : (Source k).has p 0) (w : (Source k).has q 0) :
    (X K k).map l (gen K v) = gen K w := by
  apply Subtype.ext
  funext i
  by_cases z : i = 0
  · subst i
    exact (Source k).mapped K l w _
  · have u : (gen K v).val i = 0 := Pi.single_eq_of_ne z _
    have u' : (gen K w).val i = 0 := Pi.single_eq_of_ne z _
    exact ((Source k).mapped_zero K l _ u).trans u'.symm

theorem lower (h : 0 < k) (r : Interleaved (X K k) (Y K k) t) : E k ≤ t := by
  by_contra! m
  have s : (t:ℝ) < D k + 1 := by rw [← delay]; exact m
  have ht := t.coe_nonneg
  have hd := D_pos h
  have hl : D k + 1 < L k := by unfold L; linarith
  have alive : (Source k).has (up (up (a k) t) t) 0 := by
    simp only [Source,Fin.val_zero,if_true,arm,up]
    change ((0 ≤ 0+(t:ℝ)+t ∧ L k ≤ L k+t+t) ∨ _) ∧ 0+(t:ℝ)+t < L k+D k
    unfold L
    exact ⟨Or.inl ⟨by linarith,by linarith⟩,by linarith⟩
  have common : (Target k).has (up (c k) t) 0 := by
    have ht1 : 1 ≤ t := rank_lower K r.windows.toRanks
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht1
    simp only [Target,Fin.val_zero,if_true,c,up]
    exact ⟨by linarith,by linarith,by linarith⟩
  have absentB : ¬(Target k).has (up (b k) t) 0 := by
    intro z
    simp only [Target,Fin.val_zero,if_true,up] at z
    have bad : L k + 1 ≤ 0 + (t:ℝ) := z.2.1
    linarith
  obtain ⟨f,g,fg,_⟩ := r
  let u := f.app (a k) (gen K (a_live k))
  let v := f.app (b k) (gen K (b_live h))
  have eq := (gen_map K (a_le k) (a_live k) (c_live h)).trans
    (gen_map K (b_le k) (b_live h) (c_live h)).symm
  have e := congrArg (f.app (c k)) eq
  rw [f.natural,f.natural] at e
  have eq0 := congrFun (congrArg Subtype.val e) 0
  change ((Target k).maps K (up_mono t (a_le k)) u).val 0 =
    ((Target k).maps K (up_mono t (b_le k)) v).val 0 at eq0
  rw [(Target k).mapped K _ common,(Target k).mapped K _ common] at eq0
  have hz : u = 0 := by
    apply Subtype.ext
    funext i
    by_cases z : i.val = 0
    · have iz : i = 0 := Fin.ext z
      subst i
      exact eq0.trans ((Target k).absent K v absentB)
    · apply (Target k).absent K u
      intro w
      simp only [Target,z,if_false,up] at w
      have bad : L k + start i - 1 ≤ 0 + (t:ℝ) := w.1
      linarith [start_ge z]
  have ret := fg (a k) (gen K (a_live k))
  change g.app _ u = _ at ret
  rw [hz,map_zero,gen_map K _ _ alive] at ret
  have falseEq := congrFun (congrArg Subtype.val ret) 0
  change (0:K) = (Pi.single (0:Idx k) (1:K) : Idx k → K) 0 at falseEq
  simp at falseEq


namespace Family
variable {m : ℕ} [NeZero m] (F G : Family m)

/-- A crossing that keeps just the principal coordinate on the allowable
overlap of the two principal intervals. -/
def bridge (t : ℝ≥0) (p : Grade 2) :
    (F.plane K).obj p →ₗ[K] (G.plane K).obj (up p t) :=
  (restrictTo K (G.sites (up p t))).comp
    (((LinearMap.single K (fun _ : Fin m => K) 0).comp (LinearMap.proj 0)).domRestrict
      (span K (F.sites p)))

lemma bridge_keep (h : G.has (up p t) 0) (x : (F.plane K).obj p) :
    (bridge K F G t p x).val 0 = x.val 0 := by
  change (restrictTo K (G.sites (up p t)) (Pi.single 0 (x.val 0))).val 0 = _
  rw [restrict_in K ((G.mem_site _ _).mpr h), Pi.single_eq_same]

lemma bridge_omit {i : Fin m} (h : i ≠ 0) (x : (F.plane K).obj p) :
    (bridge K F G t p x).val i = 0 := by
  by_cases a : G.has (up p t) i
  · change (restrictTo K (G.sites (up p t)) (Pi.single 0 (x.val 0))).val i = _
    rw [restrict_in K ((G.mem_site _ _).mpr a), Pi.single_eq_of_ne h]
  · exact G.absent K _ a

lemma bridge_zero (x : (F.plane K).obj p) (h : x.val 0 = 0) :
    (bridge K F G t p x).val 0 = 0 := by
  by_cases a : G.has (up p t) 0
  · rw [bridge_keep K F G a,h]
  · exact G.absent K _ a

def Compatible (t : ℝ≥0) : Prop :=
  ∀ p q : Grade 2, p ≤ q → F.has p 0 → G.has (up q t) 0 → F.has q 0 ∧ G.has (up p t) 0

def crossing (h : Compatible F G t) : Shift (F.plane K) (G.plane K) t where
  app p := bridge K F G t p
  natural := by
    intro p q l x
    apply Subtype.ext
    funext i
    by_cases z : i = 0
    · subst i
      by_cases g : G.has (up q t) 0
      · rw [bridge_keep K F G g]
        change (F.maps K l x).val 0 =
          (G.maps K (up_mono t l) (bridge K F G t p x)).val 0
        rw [G.mapped K _ g]
        by_cases f : F.has p 0
        · obtain ⟨v,w⟩ := h _ _ l f g
          rw [F.mapped K _ v,bridge_keep K F G w]
        · exact (F.mapped_zero K _ _ (F.absent K x f)).trans
            (bridge_zero K F G x (F.absent K x f)).symm
      · exact (G.absent K _ g).trans (G.absent K _ g).symm
    · exact (bridge_omit K F G z _).trans
        (G.mapped_zero K (up_mono t l) _ (bridge_omit K F G z _)).symm

lemma bridge_return (h : Compatible F G t) (k : Compatible G F t)
    (ok : ∀ (p : Grade 2) i, F.has p i → F.has (up (up p t) t) i →
      i = 0 ∧ G.has (up p t) 0) :
    RoundTrip (crossing K F G h) (crossing K G F k) := by
  intro p x
  apply Subtype.ext
  funext i
  let l := (le_up p t).trans (le_up _ t)
  change (bridge K G F t (up p t) (bridge K F G t p x)).val i = (F.maps K l x).val i
  by_cases c : F.has (up (up p t) t) i
  · rw [F.mapped K l c]
    by_cases b : F.has p i
    · obtain ⟨rfl,a⟩ := ok p i b c
      rw [bridge_keep K G F c, bridge_keep K F G a]
    · rw [F.absent K x b]
      by_cases z : i = 0
      · subst i
        exact bridge_zero K G F _ (bridge_zero K F G x (F.absent K x b))
      · exact bridge_omit K G F z _
  · exact (F.absent K _ c).trans (F.absent K _ c).symm

end Family


lemma forward (k : ℕ) : Family.Compatible (Source k) (Target k) (E k) := by
  intro p q pq hp hq
  have hd : 0 ≤ D k := by unfold D; positivity
  have x := pq 0
  have y := pq 1
  simp only [Source,Target,Fin.val_zero,if_true,arm,up,delay] at hp hq ⊢
  rcases hp with ⟨a | a,b⟩
  · exact ⟨⟨Or.inl ⟨by linarith,by linarith⟩,by linarith⟩,by linarith,by linarith,by linarith⟩
  · exfalso; linarith

lemma reverse (k : ℕ) : Family.Compatible (Target k) (Source k) (E k) := by
  intro p q pq hp hq
  have hd : 0 ≤ D k := by unfold D; positivity
  have x := pq 0
  have y := pq 1
  simp only [Source,Target,Fin.val_zero,if_true,arm,up,delay] at hp hq ⊢
  exact ⟨⟨by linarith,by linarith,by linarith⟩,Or.inl ⟨by linarith,by linarith⟩,by linarith⟩

lemma source_round (k : ℕ) (p : Grade 2) (i : Idx k)
    (u : (Source k).has p i) (v : (Source k).has (up (up p (E k)) (E k)) i) :
    i = 0 ∧ (Target k).has (up p (E k)) 0 := by
  have hd : 0 ≤ D k := by unfold D; positivity
  by_cases z : i.val = 0
  · have e : i = 0 := Fin.ext z
    subst i
    simp only [Source,Target,Fin.val_zero,if_true,arm,up,delay] at u v ⊢
    rcases u with ⟨a | a,b⟩
    · exact ⟨trivial,by linarith,by linarith,by linarith⟩
    · exfalso; linarith
  · simp only [Source,z,if_false,up,delay] at u v
    exfalso
    linarith [start_ge z]

lemma target_round (k : ℕ) (p : Grade 2) (i : Idx k)
    (u : (Target k).has p i) (v : (Target k).has (up (up p (E k)) (E k)) i) :
    i = 0 ∧ (Source k).has (up p (E k)) 0 := by
  have hd : 0 ≤ D k := by unfold D; positivity
  by_cases z : i.val = 0
  · have e : i = 0 := Fin.ext z
    subst i
    simp only [Source,Target,Fin.val_zero,if_true,arm,up,delay] at u v ⊢
    exact ⟨trivial,Or.inl ⟨by linarith,by linarith⟩,by linarith⟩
  · simp only [Target,z,if_false,up,delay] at u v
    exfalso
    linarith [start_ge z]

theorem upper (k : ℕ) : Interleaved (X K k) (Y K k) (E k) :=
  ⟨_,_,Family.bridge_return K (Source k) (Target k) (forward k) (reverse k) (source_round k),
    Family.bridge_return K (Target k) (Source k) (reverse k) (forward k) (target_round k)⟩

theorem interleaving_value (h : 0 < k) :
    dI (X K k) (Y K k) = 4*(k:ℝ≥0∞)+1 := by
  apply le_antisymm
  · simpa [E] using (upper K k).bound
  · refine le_iInf fun _ => le_iInf fun r => ?_
    simpa [E] using ENNReal.coe_le_coe.mpr (lower K h r)


theorem source_dim (h : 0 < k) : DimBound (X K k) (2*k-1) := by
  intro p
  change Module.finrank K (span K ((Source k).sites p)) ≤ _
  rw [span_dim]
  have incl : Set.MapsTo (fun i : Idx k => i.val)
      (↑((Source k).sites p) : Set (Idx k)) (↑(Finset.range (2*k-1)) : Set ℕ) := by
    intro i hi
    apply Finset.mem_range.mpr
    change i.val < 2*k-1
    by_cases z : i.val = 0
    · omega
    · have bound := bounded_index (U := ⟨p,p,le_rfl⟩) z (Finset.mem_inter.mpr ⟨hi,hi⟩)
      omega
  have cap := Finset.card_le_card_of_injOn _ incl Fin.val_injective.injOn
  simpa only [Finset.card_range] using cap

theorem target_dim (k : ℕ) : DimBound (Y K k) (2*k+1) := by
  intro p
  change Module.finrank K (span K ((Target k).sites p)) ≤ _
  rw [span_dim]
  simpa using Finset.card_le_univ ((Target k).sites p)

def peak (k : ℕ) : Grade 2 := fun _ => L k + 2*k

theorem source_max (h : 0 < k) :
    Module.finrank K ((X K k).obj (peak k)) = 2*k-1 := by
  refine le_antisymm (source_dim K h _) ?_
  change _ ≤ Module.finrank K (span K ((Source k).sites (peak k)))
  rw [span_dim]
  let f : Fin (2*k-1) → Idx k := fun i => ⟨i.val,by omega⟩
  have hit (i : Fin (2*k-1)) : f i ∈ (Source k).sites (peak k) := by
    rw [Family.mem_site]
    have hl := L_pos k
    have hk : 0 < (k:ℝ) := by exact_mod_cast h
    by_cases z : (f i).val = 0
    · simp only [Source,z,if_true,arm,peak,D]
      exact ⟨Or.inl ⟨by linarith,by linarith⟩,by linarith⟩
    · have a : start (f i) < 2*(k:ℝ) := by
        unfold start
        exact_mod_cast (show 2*(((f i).val+1)/2) < 2*k by change 2*((i.val+1)/2) < 2*k; omega)
      simp only [Source,z,if_false,peak,D]
      exact ⟨by linarith,by linarith,by linarith⟩
  have inj : Function.Injective f := by
    intro i j e
    have k := congrArg Fin.val e
    exact Fin.ext k
  have bound := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := (Source k).sites (peak k)) f (fun i _ => hit i) inj.injOn
  simpa using bound

theorem target_max (h : 0 < k) :
    Module.finrank K ((Y K k).obj (peak k)) = 2*k+1 := by
  have hit : (Target k).sites (peak k) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rw [Family.mem_site]
    have hl : 1 ≤ L k := by unfold L D; linarith [show (0:ℝ) ≤ k by positivity]
    have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    by_cases z : i.val = 0
    · simp only [Target,z,if_true,peak,D]
      exact ⟨by linarith,by linarith,by linarith⟩
    · have a : start i ≤ 2*(k:ℝ) := by
        unfold start
        exact_mod_cast (show 2*((i.val+1)/2) ≤ 2*k by omega)
      simp only [Target,z,if_false,peak,D]
      exact ⟨by linarith,by linarith,by linarith⟩
  change Module.finrank K (span K ((Target k).sites (peak k))) = _
  rw [span_dim,hit,Finset.card_univ,Fintype.card_fin]


def cuts (k : ℕ) : Finset ℝ :=
  {0,1,L k,L k + 1,L k + D k,L k + D k + 1} ∪
    (Finset.univ : Finset (Idx k)).biUnion fun i =>
      {L k + start i,L k + D k - start i,L k + start i - 1,L k + D k - start i + 1}

private lemma grid_of_support (F : Family m) (G : Finset ℝ)
    (same : ∀ {p q}, SameCell G p q → ∀ i, F.has p i ↔ F.has q i) :
    Gridded (F.plane K) G := by
  intro p q h c
  have e := same c
  have u : F.sites p = F.sites q := by ext i; rw [F.mem_site,F.mem_site,e]
  have keep (x : (F.plane K).obj p) : (F.maps K h x).val = x.val := by
    funext i
    by_cases z : F.has q i
    · exact F.mapped K h z _
    · exact (F.absent K _ z).trans (F.absent K x (mt (e i).mp z)).symm
  constructor
  · intro x y l
    exact Subtype.ext ((keep x).symm.trans ((congrArg Subtype.val l).trans (keep y)))
  · intro y
    let x : (F.plane K).obj p := ⟨y.val,by rw [u]; exact y.property⟩
    exact ⟨x,Subtype.ext (keep x)⟩

theorem source_grid (k : ℕ) : Gridded (X K k) (cuts k) := by
  apply grid_of_support
  intro p q cell i
  have z (j : Fin 2) := cell j 0 (by simp [cuts])
  have l (j : Fin 2) := cell j (L k) (by simp [cuts])
  have t := cell 0 (L k + D k) (by simp [cuts])
  have st := cell 0 (L k + start i) (by
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩))
  have en := cell 0 (L k + D k - start i) (by
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩))
  simp only [Source,arm,← not_le,z,l,t,st,en]

theorem target_grid (k : ℕ) : Gridded (Y K k) (cuts k) := by
  apply grid_of_support
  intro p q cell i
  have o (j : Fin 2) := cell j 1 (by simp [cuts])
  have l := cell 1 (L k + 1) (by simp [cuts])
  have t := cell 0 (L k + D k + 1) (by simp [cuts])
  have st := cell 0 (L k + start i - 1) (by
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩))
  have en := cell 0 (L k + D k - start i + 1) (by
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩))
  simp only [Target,← not_le,o,l,t,st,en]

/-- For every positive odd r the two finite-grid diagrams have maximum
dimensions r and r+2, with exact distances one and 2r+3. -/
theorem odd_lower (r : ℕ) (hr : r%2 = 1) :
    ∃ M N : Diagram K 2, Constructible M ∧ Constructible N ∧
      DimBound M r ∧ DimBound N (r+2) ∧
      (∃ p, Module.finrank K (M.obj p) = r ∧ Module.finrank K (N.obj p) = r+2) ∧
      dW M N = 1 ∧ dI M N = 2*(r:ℝ≥0∞)+3 := by
  let k := r/2+1
  have h : 0 < k := by unfold k; omega
  have e : 2*k-1 = r := by unfold k; omega
  have f : 2*k+1 = r+2 := by omega
  have g : 4*k+1 = 2*r+3 := by omega
  refine ⟨X K k,Y K k,⟨_,source_grid K k⟩,⟨_,target_grid K k⟩,
    ?_,?_,⟨peak k,(source_max K h).trans e,(target_max K h).trans f⟩,unit_window K h,?_⟩
  · exact fun p => (source_dim K h p).trans e.le
  · exact fun p => (target_dim K k p).trans f.le
  · rw [interleaving_value K h]
    exact_mod_cast g

/-- The one-sided uniform bound is sharp at rank one. -/
theorem rank_one :
    ∃ M N : Diagram K 2, Constructible M ∧ Constructible N ∧
      DimBound M 1 ∧ DimBound N 3 ∧ dW M N = 1 ∧ dI M N = 5 := by
  obtain ⟨M,N,hM,hN,u,v,_,w,i⟩ := odd_lower K 1 rfl
  exact ⟨M,N,hM,hN,u,v,w,by norm_num at i; exact i⟩

/-- In particular the lower slope is at least two in the two-sided rank
budget over every field. The construction does not require a field extension. -/
theorem two_sided (r : ℕ) (h : 3 ≤ r) :
    ∃ M N : Diagram K 2, Constructible M ∧ Constructible N ∧
      DimBound M r ∧ DimBound N r ∧ dW M N = 1 ∧
      dI M N = ((2*r-3+2*(r%2) : ℕ) : ℝ≥0∞) := by
  let j := r-3+r%2
  obtain ⟨M,N,hM,hN,u,v,_,w,e⟩ := odd_lower K j (by unfold j; omega)
  refine ⟨M,N,hM,hN,fun p => (u p).trans ?_,fun p => (v p).trans ?_,w,?_⟩
  · unfold j; omega
  · unfold j; omega
  · rw [e]
    exact_mod_cast (show 2*j+3 = 2*r-3+2*(r%2) by unfold j; omega)

#print axioms Family.windows
#print axioms source_control
#print axioms target_control
#print axioms unit_window
#print axioms lower
#print axioms upper
#print axioms source_max
#print axioms target_max
#print axioms odd_lower
#print axioms rank_one
#print axioms two_sided

end PTG.TightWindows.Stairs

