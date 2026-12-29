import Stairs

/-!
# A third of a cut difference

An all-field computation on three rectangles in the real plane.
The obstruction to the middle distance is a mixed-orientation arrow.
No barcode isometry theorem or decomposition theorem is used.
-/

noncomputable section
namespace PTG.TightWindows.Third

open scoped NNReal ENNReal
open Stairs
universe u
variable {U V : Window 2} {p q : Grade 2} {t : ℝ≥0}


def box (l r : ℝ) (p : Grade 2) : Prop := l ≤ p 0 ∧ p 0 < r ∧ 0 ≤ p 1 ∧ p 1 < 5
lemma convex {l r : ℝ} {z : Grade 2} (h : p ≤ q) (g : q ≤ z)
    (u : box l r p) (v : box l r z) : box l r q :=
  ⟨u.1.trans (h 0),(g 0).trans_lt v.2.1,u.2.2.1.trans (h 1),(g 1).trans_lt v.2.2.2⟩

/-- Label zero is the longer-lived second summand on the left and
the unique nonempty summand on the right. -/
def M : Family 2 where
  has p i := if i = 0 then box 2 5 p else box 0 4 p
  convex h g i := by split <;> exact convex h g

def N : Family 2 where
  has p i := i = 0 ∧ box 1 6 p
  convex h g _ x y := ⟨x.1,convex h g x.2 y.2⟩

def covers (l r : ℝ) (U : Window 2) : Prop :=
  l ≤ U.lo 0 ∧ U.hi 0 < r ∧ 0 ≤ U.lo 1 ∧ U.hi 1 < 5

lemma box_pair (l r : ℝ) (U : Window 2) :
    box l r U.lo ∧ box l r U.hi ↔ covers l r U := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a.1,b.2.1,a.2.2.1,b.2.2.2⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,(U.valid 0).trans_lt b,c,(U.valid 1).trans_lt d⟩,
      ⟨a.trans (U.valid 0),b,c.trans (U.valid 1),d⟩⟩

lemma m0 (U : Window 2) : 0 ∈ M.hits U ↔ covers 2 5 U := by
  rw [Family.mem_hit]
  simp [M,box_pair]

lemma m1 (U : Window 2) : 1 ∈ M.hits U ↔ covers 0 4 U := by
  rw [Family.mem_hit]
  simp [M,box_pair]

lemma n0 (U : Window 2) : 0 ∈ N.hits U ↔ covers 1 6 U := by
  rw [Family.mem_hit]
  simp [N,box_pair]

lemma n_only (U : Window 2) : N.hits U ⊆ {0} :=
  fun _ h => Finset.mem_singleton.mpr (((N.mem_hit _ _).mp h).1.1)

lemma either (i : Fin 2) : i = 0 ∨ i = 1 := by omega

lemma exclude {S : Finset (Fin 2)} {i j : Fin 2} (a : i ≠ j) (h : j ∉ S) : S ⊆ {i} := by
  intro k hk
  apply Finset.mem_singleton.mpr
  by_contra u
  have e : k = j := by omega
  exact h (e ▸ hk)

lemma singleton_of_pos {S : Finset (Fin 2)} {i : Fin 2} (s : S ⊆ {i}) (h : S.Nonempty) :
    S = {i} := by
  obtain ⟨x,hx⟩ := h
  have e := Finset.mem_singleton.mp (s hx)
  exact Finset.Subset.antisymm s (Finset.singleton_subset_iff.mpr (e ▸ hx))

abbrev X (K : Type u) [Field K] := M.plane K
abbrev Y (K : Type u) [Field K] := N.plane K
def pt (x y : ℝ) : Grade 2 := fun i => if i = 0 then x else y
def atPoint (x y : ℝ) : Window 2 := ⟨pt x y,pt x y,le_rfl⟩
@[simp] lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl

def scale : ℝ≥0 := 5/3

variable (K : Type u) [Field K]

lemma unit_ranks : Ranks (X K) (Y K) 1 := by
  constructor
  · intro U
    rw [M.rank,N.rank]
    apply Finset.card_le_card
    intro i hi
    have e : i = 0 := Finset.mem_singleton.mp (n_only _ hi)
    subst i
    rw [n0] at hi
    rw [m0]
    simp only [covers,Window.grow,up,down,NNReal.coe_one] at hi ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro U
    rw [M.rank,N.rank]
    by_cases h : (M.hits (U.grow 1)).Nonempty
    · have pair : ¬(0 ∈ M.hits (U.grow 1) ∧ 1 ∈ M.hits (U.grow 1)) := by
        rw [m0,m1]
        simp only [covers,Window.grow,up,down,NNReal.coe_one]
        intro k
        linarith [U.valid 0]
      have has : 0 ∈ N.hits U := by
        obtain ⟨i,hi⟩ := h
        rw [n0]
        rcases either i with rfl | rfl
        · rw [m0] at hi
          simp only [covers,Window.grow,up,down,NNReal.coe_one] at hi ⊢
          exact ⟨by linarith,by linarith,by linarith,by linarith⟩
        · rw [m1] at hi
          simp only [covers,Window.grow,up,down,NNReal.coe_one] at hi ⊢
          exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      have cap : (M.hits (U.grow 1)).card ≤ 1 := by
        by_cases z : 0 ∈ M.hits (U.grow 1)
        · simpa using Finset.card_le_card
            (exclude (show (0:Fin 2) ≠ 1 by decide) (fun k => pair ⟨z,k⟩))
        · simpa using Finset.card_le_card (exclude (show (1:Fin 2) ≠ 0 by decide) z)
      exact cap.trans (Finset.card_pos.mpr ⟨0,has⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp

lemma rank_lower (h : Ranks (X K) (Y K) t) : 1 ≤ t := by
  by_contra! k
  have lt : (t:ℝ) < 1 := by exact_mod_cast k
  let U : Window 2 := ⟨pt (1+t) t,pt 5 t,fun i => by
    rcases either i with rfl | rfl <;> simp; linarith⟩
  have a : 0 ∈ N.hits (U.grow t) := by
    rw [n0]
    simp only [covers,Window.grow,up,down,U,pt0,pt1]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have b : M.hits U = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i u
    rcases either i with rfl | rfl
    · rw [m0] at u
      simp only [covers,U,pt0] at u
      linarith
    · rw [m1] at u
      simp only [covers,U,pt0] at u
      linarith
  have r := h.right U
  rw [N.rank,M.rank,b,Finset.card_empty] at r
  exact (Finset.card_pos.mpr ⟨0,a⟩).not_ge r

theorem erosion : dR (X K) (Y K) = 1 := by
  apply le_antisymm
  · simpa using (unit_ranks K).bound
  · exact le_iInf fun _ => le_iInf fun h => by exact_mod_cast rank_lower K h

def coord (D : Family 2) (U : Window 2) (i : Fin 2) : (D.plane K).image U →ₗ[K] K :=
  (LinearMap.proj i).comp ((Flags.Mask.span K (D.hits U)).subtype.comp (D.identify K U).toLinearMap)

lemma coord_inj {D : Family 2} {i : Fin 2} (s : D.hits U ⊆ {i}) :
    Function.Injective (coord K D U i) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases k : j = i
  · subst j
    exact h
  · have a : j ∉ D.hits U := fun u => k (Finset.mem_singleton.mp (s u))
    exact (D.supported K x j a).trans (D.supported K y j a).symm

lemma coord_surj {D : Family 2} {i : Fin 2} (s : i ∈ D.hits U) :
    Function.Surjective (coord K D U i) := by
  intro x
  let y : Flags.Mask.span K (D.hits U) := ⟨Pi.single i x, by
    intro j k
    exact Pi.single_eq_of_ne (by intro e; exact k (e.symm ▸ s)) _⟩
  obtain ⟨z,hz⟩ := (D.identify K U).surjective y
  refine ⟨z,?_⟩
  change (D.identify K U z).val i = x
  rw [hz]
  exact Pi.single_eq_same _ _

lemma coord_transport {D : Family 2} (h : U ≤ V) {i : Fin 2} (s : i ∈ D.hits V)
    (x : (D.plane K).image U) :
    coord K D V i ((D.plane K).transport h x) = coord K D U i x :=
  D.mapped K h.2 (((D.mem_hit _ _).mp s).2) x.val


variable {K : Type u} [Field K]

lemma card_eq (P : Tight (X K) (Y K) t) :
    (M.hits P.left).card = (N.hits P.right).card := by
  have e := P.equal
  rw [M.rank,N.rank] at e
  exact e

lemma left_pos {P : Tight (X K) (Y K) t} (a : (N.hits P.right).Nonempty) :
    (M.hits P.left).Nonempty :=
  Finset.card_pos.mp ((Finset.card_pos.mpr a).trans_eq (card_eq P).symm)

lemma zero_left {P : Tight (X K) (Y K) t} (e : ¬ (N.hits P.right).Nonempty) :
    Subsingleton ((X K).image P.left) := by
  apply (Module.finrank_zero_iff (R := K)).mp
  change (M.plane K).rank P.left = 0
  rw [M.rank,card_eq P, Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty]

lemma zero_right {P : Tight (X K) (Y K) t} (e : ¬ (N.hits P.right).Nonempty) :
    Subsingleton ((Y K).image P.right) := by
  apply (Module.finrank_zero_iff (R := K)).mp
  change (N.plane K).rank P.right = 0
  rw [N.rank,Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty]

lemma hasN {U : Window 2} (a : (N.hits U).Nonempty) : 0 ∈ N.hits U := by
  rw [singleton_of_pos (n_only U) a]
  simp

lemma vertical {P : Tight (X K) (Y K) t} (a : (N.hits P.right).Nonempty) :
    (0 ≤ P.left.lo 1 ∧ P.left.hi 1 < 5) ∧ (0 ≤ P.right.lo 1 ∧ P.right.hi 1 < 5) := by
  refine ⟨?_,((n0 _).mp (hasN a)).2.2⟩
  obtain ⟨i,hi⟩ := left_pos (P := P) a
  rcases either i with rfl | rfl
  · exact ((m0 _).mp hi).2.2
  · exact ((m1 _).mp hi).2.2

def index (P : Tight (X K) (Y K) scale) : Fin 2 := by
  classical
  exact if P.left = P.right.grow scale then 1 else 0

lemma only (P : Tight (X K) (Y K) scale) : M.hits P.left ⊆ {index P} := by
  classical
  unfold index
  split
  · next h =>
      apply exclude (by decide : (1:Fin 2) ≠ 0)
      rw [h,m0]
      simp only [covers,Window.grow,down,up,scale,NNReal.coe_div,NNReal.coe_ofNat]
      intro k
      linarith [P.right.valid 0]
  · next h =>
      have r := P.aligned.resolve_right h
      by_cases a : (N.hits P.right).Nonempty
      · have k := (n0 _).mp (hasN a)
        rw [r] at k
        have u : 0 ∈ M.hits P.left := by
          rw [m0]
          simp only [covers,Window.grow,down,up,scale,NNReal.coe_div,NNReal.coe_ofNat] at k ⊢
          exact ⟨by linarith,by linarith,by linarith,by linarith⟩
        have e : M.hits P.left = {0} := by
          apply Eq.symm
          apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr u)
          rw [card_eq P]
          exact Finset.card_le_card (n_only _)
        exact e.le
      · have k := card_eq P
        rw [Finset.not_nonempty_iff_eq_empty.mp a,Finset.card_empty] at k
        rw [Finset.card_eq_zero.mp k]
        exact Finset.empty_subset _

lemma hasM {P : Tight (X K) (Y K) scale} (a : (N.hits P.right).Nonempty) :
    index P ∈ M.hits P.left := by
  rw [singleton_of_pos (only P) (left_pos (P := P) a)]
  simp

lemma same_index {P Q : Tight (X K) (Y K) scale} (h : P ≤ Q)
    (a : (N.hits P.right).Nonempty) (b : (N.hits Q.right).Nonempty) : index P = index Q := by
  classical
  have hp := vertical (P := P) a
  have hq := vertical (P := Q) b
  have l : P.left.lo 1 ≤ Q.left.lo 1 := h.1.1 1
  have r : P.right.lo 1 ≤ Q.right.lo 1 := h.2.1 1
  unfold index
  split_ifs with m n n
  · rfl
  · have e := Q.aligned.resolve_right n
    have v := Q.left.valid 1
    rw [m] at hp
    rw [e] at hq r
    simp only [Window.grow,up,down,scale,NNReal.coe_div,NNReal.coe_ofNat] at hp hq r
    exfalso
    linarith
  · have e := P.aligned.resolve_right m
    have v := Q.right.valid 1
    rw [e] at hp
    rw [n] at hq l
    simp only [Window.grow,up,down,scale,NNReal.coe_div,NNReal.coe_ofNat] at hp hq l
    exfalso
    linarith
  · rfl

lemma choice (P : Tight (X K) (Y K) scale) :
    ∃ e : (X K).image P.left ≃ₗ[K] (Y K).image P.right,
      ∀ x, coord K N P.right 0 (e x) = coord K M P.left (index P) x := by
  by_cases a : (N.hits P.right).Nonempty
  · let f := LinearEquiv.ofBijective (coord K M P.left (index P))
      ⟨coord_inj K (only P),coord_surj K (hasM (P := P) a)⟩
    let g := LinearEquiv.ofBijective (coord K N P.right 0)
      ⟨coord_inj K (n_only _),coord_surj K (hasN a)⟩
    exact ⟨f.trans g.symm,fun x => g.apply_symm_apply _⟩
  · haveI := zero_left (P := P) a
    refine ⟨LinearEquiv.ofFinrankEq _ _ P.equal,?_⟩
    intro x
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]

theorem pass (K : Type u) [Field K] : W (X K) (Y K) scale := by
  have h : 1 ≤ scale := by unfold scale; rw [le_div_iff₀ (by norm_num)]; norm_num
  obtain ⟨b,hb⟩ := exists_add_of_le h
  have k := (unit_ranks K).trans (W.self (Y K) b).toRanks
  rw [← hb] at k
  choose e he using choice (K := K)
  refine ⟨k,⟨⟨e,?_⟩⟩⟩
  intro P Q h x
  by_cases a : (N.hits P.right).Nonempty
  · by_cases b : (N.hits Q.right).Nonempty
    · apply coord_inj K (n_only Q.right)
      rw [he,coord_transport K h.1 (hasM (P := Q) b),coord_transport K h.2 (hasN b),he,same_index h a b]
    · haveI := zero_right (P := Q) b
      exact Subsingleton.elim _ _
  · haveI := zero_left (P := P) a
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero,map_zero]


theorem threshold (w : W (X K) (Y K) t) : scale ≤ t := by
  by_contra! z
  have lo : 1 ≤ (t:ℝ) := by exact_mod_cast rank_lower K w.toRanks
  have hi : (t:ℝ) < 5/3 := by unfold scale at z; exact_mod_cast z
  let U := atPoint t t
  let V := atPoint 4 (2*t)
  have hx : M.hits (U.grow t) = {1} := by
    apply singleton_of_pos
    · apply exclude (by decide : (1:Fin 2) ≠ 0)
      rw [m0]
      simp only [U,atPoint,Window.grow,up,down,covers,pt0,pt1]
      intro h
      linarith
    · refine ⟨1,(m1 _).mpr ?_⟩
      simp only [U,atPoint,Window.grow,up,down,covers,pt0,pt1]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hy : N.hits U = {0} := by
    refine singleton_of_pos (n_only _) ⟨0,(n0 _).mpr ?_⟩
    simp only [U,atPoint,covers,pt0,pt1]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have gx : M.hits V = {0} := by
    apply singleton_of_pos
    · apply exclude (by decide : (0:Fin 2) ≠ 1)
      rw [m1]
      simp [V,atPoint,covers]
    · refine ⟨0,(m0 _).mpr ?_⟩
      simp only [V,atPoint,covers,pt0,pt1]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have gy : N.hits (V.grow t) = {0} := by
    refine singleton_of_pos (n_only _) ⟨0,(n0 _).mpr ?_⟩
    simp only [V,atPoint,Window.grow,up,down,covers,pt0,pt1]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  let P : Tight (X K) (Y K) t := ⟨U.grow t,U,Or.inr rfl,by
    rw [M.rank,N.rank,hx,hy,Finset.card_singleton,Finset.card_singleton]⟩
  let Q : Tight (X K) (Y K) t := ⟨V,V.grow t,Or.inl rfl,by
    rw [M.rank,N.rank,gx,gy,Finset.card_singleton]⟩
  have cmp : P ≤ Q := by
    constructor <;> constructor <;> intro i <;> rcases either i with rfl | rfl <;>
      simp only [P,Q,U,V,atPoint,Window.grow,up,down,pt0,pt1] <;> linarith
  obtain ⟨e⟩ := w.iso
  obtain ⟨x,k⟩ := coord_surj K (D := M) (U := U.grow t) (i := 1) (by simp [hx]) 1
  have xz : (X K).transport cmp.1 x = 0 := by
    apply coord_inj K (D := M) (U := V) (i := 0) gx.le
    rw [coord_transport K cmp.1 (show 0 ∈ M.hits Q.left from by change 0 ∈ M.hits V; simp [gx]),map_zero]
    exact M.supported K x 0 (by simp [hx])
  have ez : (Y K).transport cmp.2 (e.app P x) = 0 := by
    rw [← e.natural cmp,xz,map_zero]
  have y0 : e.app P x = 0 := by
    apply coord_inj K (n_only P.right)
    rw [map_zero,← coord_transport K cmp.2 (show 0 ∈ N.hits Q.right from by
      change 0 ∈ N.hits (V.grow t); simp [gy]),ez,map_zero]
  have x0 : x = 0 := (e.app P).injective (y0.trans (map_zero _).symm)
  rw [x0,map_zero] at k
  exact zero_ne_one k

theorem window_value (K : Type u) [Field K] : dW (X K) (Y K) = 5/3 := by
  apply le_antisymm
  · simpa [scale] using (pass K).bound
  · refine le_iInf fun _ => le_iInf fun w => ?_
    simpa [scale] using ENNReal.coe_le_coe.mpr (threshold w)

theorem two_interleaved (K : Type u) [Field K] : Interleaved (X K) (Y K) 2 := by
  have f : Family.Compatible M N 2 := by
    intro p q k a b
    have h := k 0
    have l := k 1
    simp only [M,N,box,if_true,up,NNReal.coe_ofNat] at a b ⊢
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,trivial,
      by linarith,by linarith,by linarith,by linarith⟩
  have g : Family.Compatible N M 2 := by
    intro p q k a b
    have h := k 0
    have l := k 1
    simp only [M,N,box,if_true,up,NNReal.coe_ofNat] at a b ⊢
    exact ⟨⟨trivial,by linarith,by linarith,by linarith,by linarith⟩,
      by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨_,_,Family.bridge_return K M N f g ?_,Family.bridge_return K N M g f ?_⟩
  · intro p i a b
    rcases either i with rfl | rfl
    · simp only [M,N,box,if_true,up,NNReal.coe_ofNat] at a b ⊢
      exact ⟨trivial,trivial,by linarith,by linarith,by linarith,by linarith⟩
    · simp only [M,show (1:Fin 2) ≠ 0 by decide,if_false,up,NNReal.coe_ofNat,box] at a b
      exfalso
      linarith
  · intro p i a b
    obtain ⟨rfl,a⟩ := a
    simp only [M,N,box,if_true,up,NNReal.coe_ofNat] at a b ⊢
    exact ⟨trivial,by linarith,by linarith,by linarith,by linarith⟩


theorem lower (iw : Interleaved (X K) (Y K) t) : 2 ≤ t := by
  by_contra! h
  have lo : 1 ≤ (t:ℝ) := by exact_mod_cast rank_lower K iw.windows.toRanks
  have hi : (t:ℝ) < 2 := by exact_mod_cast h
  obtain ⟨f,g,fg,gf⟩ := iw
  let p := pt 0 0
  let z := up p t
  let q := pt t 0
  let r := pt (4-t) 0
  have qz : q ≤ z := by
    intro i
    rcases either i with rfl | rfl <;> simp only [z,p,q,up,pt0,pt1] <;> linarith
  have qr : q ≤ r := by
    intro i
    rcases either i with rfl | rfl <;> simp only [q,r,pt0,pt1] <;> linarith
  have xp : M.has p 1 := by norm_num [M,p,box]
  have nq : N.has q 0 := by
    refine ⟨rfl,?_⟩
    simp only [box,q,pt0,pt1]
    exact ⟨lo,by linarith,le_rfl,by norm_num⟩
  have nr : N.has r 0 := by
    refine ⟨rfl,?_⟩
    simp only [box,r,pt0,pt1]
    exact ⟨by linarith,by linarith,le_rfl,by norm_num⟩
  have nz : N.has z 0 := by
    refine ⟨rfl,?_⟩
    simp only [box,z,p,up,pt0,pt1]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have finalY : N.has (up (up r t) t) 0 := by
    refine ⟨rfl,?_⟩
    simp only [box,r,up,pt0,pt1]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have firstX : M.has (up z t) 1 := by
    simp only [M,show (1:Fin 2) ≠ 0 by decide,if_false,box,z,p,up,pt0,pt1]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have secondX : M.has (up z t) 0 := by
    simp only [M,if_true,box,z,p,up,pt0,pt1]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have dead : ¬ M.has (up r t) 1 := by
    simp only [M,show (1:Fin 2) ≠ 0 by decide,if_false,box,r,up,pt0,pt1]
    intro k
    linarith
  let x : (X K).obj p := ⟨Pi.single 1 1,by
    intro i u
    exact Pi.single_eq_of_ne (by intro e; exact u ((M.mem_site _ _).mpr (e.symm ▸ xp))) _⟩
  let y := f.app p x
  have fwd : g.app z y = M.maps K ((le_up p t).trans (le_up z t)) x := fg p x
  have nz0 : y.val 0 ≠ 0 := by
    intro h0
    have yz : y = 0 := by
      apply Subtype.ext
      funext i
      rcases either i with rfl | rfl
      · exact h0
      · exact N.absent K y (by simp [N])
    have eq := congrFun (congrArg Subtype.val fwd) 1
    rw [yz,map_zero,M.mapped K _ firstX] at eq
    change (0:K) = (Pi.single (1:Fin 2) (1:K) : Fin 2 → K) 1 at eq
    simp at eq
  let y' : (Y K).obj q := ⟨y.val,by
    intro i u
    have k : i ≠ 0 := fun e => u ((N.mem_site _ _).mpr (e.symm ▸ nq))
    exact N.absent K y (fun e => k e.1)⟩
  have same : (Y K).map qz y' = y := by
    apply Subtype.ext
    funext i
    rcases either i with rfl | rfl
    · exact N.mapped K qz nz _
    · exact (N.absent K _ (by simp [N])).trans (N.absent K y (by simp [N])).symm
  have k := g.natural qz y'
  rw [same,fwd] at k
  have hzero : (g.app q y').val 0 = 0 := by
    have eq := congrFun (congrArg Subtype.val k) 0
    change (M.maps K ((le_up p t).trans (le_up z t)) x).val 0 =
      (M.maps K (up_mono t qz) (g.app q y')).val 0 at eq
    rw [M.mapped K _ secondX,M.mapped K _ secondX] at eq
    exact eq.symm.trans (Pi.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1) (1:K))
  have killed : g.app r ((Y K).map qr y') = 0 := by
    rw [g.natural]
    apply Subtype.ext
    funext i
    rcases either i with rfl | rfl
    · exact M.mapped_zero K (up_mono _ qr) _ hzero
    · exact M.absent K _ dead
  have ret := gf r ((Y K).map qr y')
  rw [killed,map_zero] at ret
  have eq := congrFun (congrArg Subtype.val ret) 0
  change (0:K) = (N.maps K ((le_up r t).trans (le_up _ t)) (N.maps K qr y')).val 0 at eq
  rw [N.mapped K _ finalY,N.mapped K qr nr] at eq
  exact nz0 eq.symm

theorem interleaving_value (K : Type u) [Field K] : dI (X K) (Y K) = 2 := by
  apply le_antisymm
  · simpa using (two_interleaved K).bound
  · exact le_iInf fun _ => le_iInf fun h => by exact_mod_cast lower h

theorem separation (K : Type u) [Field K] :
    dR (X K) (Y K) = 1 ∧ dW (X K) (Y K) = 5/3 ∧ dI (X K) (Y K) = 2 :=
  ⟨erosion K,window_value K,interleaving_value K⟩


def cuts : Finset ℝ := {0,1,2,4,5,6}

lemma boxes {l r : ℝ} (hl : l ∈ cuts) (hr : r ∈ cuts) (c : SameCell cuts p q) :
    box l r p ↔ box l r q := by
  simp only [box,← not_le,c 0 _ hl,c 0 _ hr,c 1 0 (by simp [cuts]),c 1 5 (by simp [cuts])]

private lemma grid_of_sites (K : Type u) [Field K] (F : Family 2)
    (same : ∀ {p q}, SameCell cuts p q → ∀ i, F.has p i ↔ F.has q i) :
    Gridded (F.plane K) cuts := by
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

theorem grids (K : Type u) [Field K] : Gridded (X K) cuts ∧ Gridded (Y K) cuts := by
  constructor
  · apply grid_of_sites K M
    intro p q c i
    simp only [M]
    split <;> exact boxes (by simp [cuts]) (by simp [cuts]) c
  · apply grid_of_sites K N
    intro p q c i
    exact and_congr Iff.rfl (boxes (by simp [cuts]) (by simp [cuts]) c)

lemma integral {x : ℝ} (h : x ∈ cuts) : ∃ i : ℤ, x = i := by
  simp only [cuts,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,by norm_num⟩
  · exact ⟨1,by norm_num⟩
  · exact ⟨2,by norm_num⟩
  · exact ⟨4,by norm_num⟩
  · exact ⟨5,by norm_num⟩
  · exact ⟨6,by norm_num⟩

/-- The exact value cannot be a cut difference or a half difference. -/
theorem no_half {x y : ℝ} (hx : x ∈ cuts) (hy : y ∈ cuts)
    {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2) : (x-y)/n ≠ (5/3 : ℝ) := by
  obtain ⟨i,rfl⟩ := integral hx
  obtain ⟨j,rfl⟩ := integral hy
  intro h
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_eq_div_iff p.ne' (by norm_num)] at h
  have e : (i-j)*3 = 5*(n:ℤ) := by exact_mod_cast h
  omega

#print axioms grids
#print axioms no_half
#print axioms unit_ranks
#print axioms erosion
#print axioms pass
#print axioms threshold
#print axioms window_value
#print axioms lower
#print axioms two_interleaved
#print axioms separation

end PTG.TightWindows.Third

