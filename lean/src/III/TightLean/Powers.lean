import TightWindows
import FieldReflection

/-!
# Faithfulness of simultaneous finite replication

A componentwise block argument allows cancellation of any positive number
of copies on arbitrary pointwise finite-dimensional diagrams. It follows the
stabilization and component repair proof in PTG III thread 03, adapting
its local witness to invertible block matrices with constrained entries.
The application concerns rank-equality windows over the same field.
-/

noncomputable section
namespace PTG.TightWindows.Replication

open TensorTDA.R3.FieldReflection
open Module TensorProduct
open scoped NNReal ENNReal

universe u v r
variable {k : Type u} [Field k] {n : ℕ}

section Blocks

variable {X : Type v} [AddCommGroup X] [Module k X]
  {Y : Type r} [AddCommGroup Y] [Module k Y]
  {H : Submodule k (X →ₗ[k] Y)} {J : Submodule k (Y →ₗ[k] X)}


/-- The (i,j) block of a linear map between finite powers. -/
def entry (F : (Fin n → X) →ₗ[k] (Fin n → Y)) (i j : Fin n) : X →ₗ[k] Y :=
  (LinearMap.proj i).comp (F.comp (LinearMap.single k (fun _ => X) j))

lemma expand_entry (F : (Fin n → X) →ₗ[k] (Fin n → Y)) (x : Fin n → X) (i : Fin n) :
    F x i = ∑ j, entry F i j (x j) := by
  change F x i = ∑ j, F (Pi.single j (x j)) i
  rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

structure Blocks (H : Submodule k (X →ₗ[k] Y)) (J : Submodule k (Y →ₗ[k] X)) (n : ℕ) where
  iso : (Fin n → X) ≃ₗ[k] (Fin n → Y)
  left : ∀ i j, entry iso.toLinearMap i j ∈ H
  right : ∀ i j, entry iso.symm.toLinearMap i j ∈ J

/-- Any nonzero residual vector is detected by two allowed blocks.
Stabilization takes place in the finite power of the target space.
No averaging or division by the number of copies is used. -/
theorem block_detect [NeZero n] [FiniteDimensional k Y] (C : Closed H J) (W : Blocks H J n)
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] X} (hf : f ∈ H) (hg : g ∈ J)
    (e : Module.End k X) (eg : ∀ y, e (g y) = 0) {x : X} (hx : e x ≠ 0) :
    ∃ a ∈ H, ∃ b ∈ J, e (b (a x - f (g (a x)))) ≠ 0 := by
  by_contra! h
  let U := H.map (LinearMap.applyₗ x)
  let N : Submodule k Y :=
    { carrier := {y | ∀ b ∈ J, e (b y) = 0}
      zero_mem' := by intro b _; simp
      add_mem' := by
        intro y z hy hz b hb
        rw [map_add,map_add,hy b hb,hz b hb,add_zero]
      smul_mem' := by
        intro c y hy b hb
        rw [map_smul,map_smul,hy b hb,smul_zero] }
  let U' : Submodule k (Fin n → Y) := Submodule.pi Set.univ (fun _ => U)
  let N' : Submodule k (Fin n → Y) := Submodule.pi Set.univ (fun _ => N)
  let S := W.iso.toLinearMap.comp (g.compLeft (Fin n))
  let T := (f.compLeft (Fin n)).comp W.iso.symm.toLinearMap
  let E := (e.compLeft (Fin n)).comp W.iso.symm.toLinearMap
  have hs (v) (hv : v ∈ U') : S v ∈ U' := by
    intro i _
    change W.iso.toLinearMap (g.compLeft (Fin n) v) i ∈ U
    rw [expand_entry]
    apply U.sum_mem
    intro j _
    obtain ⟨a,ha,eq⟩ := (show v j ∈ U from hv j (Set.mem_univ j))
    change a x = v j at eq
    change entry W.iso.toLinearMap i j (g (v j)) ∈ U
    rw [← eq]
    exact ⟨_, C.hjh (W.left i j) hg ha, rfl⟩
  have ht (v) (hv : v ∈ N') : T v ∈ N' := by
    intro i _ b hb
    change e (b (f (W.iso.symm.toLinearMap v i))) = 0
    rw [expand_entry,map_sum,map_sum,map_sum]
    exact Finset.sum_eq_zero (fun j _ => hv j (Set.mem_univ j) _ (C.jhj hb hf (W.right i j)))
  have he (v) (hv : v ∈ N') : E v = 0 := by
    funext i
    change e (W.iso.symm.toLinearMap v i) = 0
    rw [expand_entry,map_sum]
    exact Finset.sum_eq_zero (fun j _ => hv j (Set.mem_univ j) _ (W.right i j))
  have hes (v) : E (S v) = 0 := by
    change e.compLeft (Fin n) (W.iso.symm (W.iso (g.compLeft (Fin n) v))) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact funext fun i => eg (v i)
  have hst (v) (hv : v ∈ U') : v - T (S v) ∈ N' := by
    change v - f.compLeft (Fin n) (W.iso.symm (W.iso (g.compLeft (Fin n) v))) ∈ N'
    rw [LinearEquiv.symm_apply_apply]
    intro i _ b hb
    obtain ⟨a,ha,eq⟩ := (show v i ∈ U from hv i (Set.mem_univ i))
    change a x = v i at eq
    change e (b (v i - f (g (v i)))) = 0
    rw [← eq]
    exact h a ha b hb
  have hu : W.iso (fun _ => x) ∈ U' := by
    intro i _
    change W.iso.toLinearMap (fun _ => x) i ∈ U
    rw [expand_entry]
    exact U.sum_mem fun j _ => ⟨_,W.left i j,rfl⟩
  have bad := stabilized S T E U' N' hs ht he hes hst _ hu
  change e.compLeft (Fin n) (W.iso.symm (W.iso (fun _ => x))) = 0 at bad
  rw [LinearEquiv.symm_apply_apply] at bad
  exact hx (congrFun bad (0 : Fin n))


/-- Block form of the component improvement argument of FieldReflection.move. -/
private theorem block_move [NeZero n] [FiniteDimensional k X] [FiniteDimensional k Y]
    (C : Closed H J) (W : Blocks H J n)
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] X} (hf : f ∈ H) (hg : g ∈ J)
    (hfgf : ∀ x, f (g (f x)) = f x) (hgfg : ∀ y, g (f (g y)) = g y)
    (miss : ∃ x, g (f x) ≠ x) :
    ∃ a ∈ H, ∃ b ∈ J, ∃ x : X, x ≠ 0 ∧ f x = 0 ∧
      (LinearMap.id - g ∘ₗ f : Module.End k X) (b (a x - f (g (a x)))) = x := by
  let e : Module.End k X := LinearMap.id - g ∘ₗ f
  let d : Module.End k Y := LinearMap.id - f ∘ₗ g
  have eg (y : Y) : e (g y) = 0 := sub_eq_zero.mpr (hgfg y).symm
  have fe (x : X) : f (e x) = 0 := by simp [e,hfgf]
  let P (y : Y) := J.map (e ∘ₗ LinearMap.applyₗ y)
  have hn : ∃ y, ∃ x ∈ P y, x ≠ 0 := by
    obtain ⟨x,hx⟩ := miss
    obtain ⟨a,_,b,hb,h⟩ := block_detect C W hf hg e eg (x := x) (sub_ne_zero.mpr (Ne.symm hx))
    exact ⟨d (a x),_,⟨b,hb,rfl⟩,h⟩
  obtain ⟨y,⟨x,⟨b,hb,rfl⟩,hx⟩,hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun y => ∃ x ∈ P y, x ≠ 0) P hn
  let z := e (b y)
  have hz : e z = z := by simp only [e, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, show f z = 0 from fe _, map_zero, sub_zero]
  obtain ⟨a,ha,c,hc,hh⟩ := block_detect C W hf hg e eg (x := z) (by rw [hz]; exact hx)
  have hle : P (d (a z)) ≤ P y := by
    rintro _ ⟨j,hj,rfl⟩
    have hd : d ∘ₗ a ∈ H := H.sub_mem ha (C.hjh hf hg ha)
    have he : e ∘ₗ b ∈ J := J.sub_mem hb (C.jhj hg hf hb)
    exact ⟨_, C.jhj hj hd he,rfl⟩
  have hge : P y ≤ P (d (a z)) := hmin ⟨_,⟨c,hc,rfl⟩,hh⟩ hle
  obtain ⟨j,hj,hj'⟩ := hge (show z ∈ P y from ⟨b,hb,rfl⟩)
  exact ⟨a,ha,j,hj,z,hx,fe _,hj'⟩

private theorem block_improve [NeZero n] [FiniteDimensional k X] [FiniteDimensional k Y]
    (C : Closed H J) (W : Blocks H J n)
    {f : X →ₗ[k] Y} {g : Y →ₗ[k] X} (hf : f ∈ H) (hg : g ∈ J)
    (hfgf : ∀ x, f (g (f x)) = f x) (hgfg : ∀ y, g (f (g y)) = g y)
    (miss : ∃ x, g (f x) ≠ x) :
    ∃ a ∈ H, ∃ b ∈ J, (g ∘ₗ f).fixedSubmodule <
      (adapt g f b ∘ₗ adapt f g a).fixedSubmodule := by
  obtain ⟨a,ha,b,hb,x,hx,fx,he⟩ := block_move C W hf hg hfgf hgfg miss
  refine ⟨a,ha,b,hb,?_,?_⟩
  · intro z hz
    change g (f z) = z at hz
    change adapt g f b (adapt f g a z) = z
    rw [adapt_fixed a hz, adapt_fixed b (hfgf z),hz]
  · intro hle
    have h : x ∈ (adapt g f b ∘ₗ adapt f g a).fixedSubmodule := by
      let y := a x - f (g (a x))
      have gy : g y = 0 := by simp [y,hgfg]
      have ay : adapt f g a x = y := by simp [adapt_apply,fx,y]
      change adapt g f b (adapt f g a x) = x
      rw [ay,adapt_apply,gy,map_zero,sub_zero,zero_add]
      exact he
    have bad : g (f x) = x := hle h
    rw [fx,map_zero] at bad
    exact hx bad.symm


end Blocks


section Repair

variable {ι : Type*}
  {X : ι → Type v} {Y : ι → Type r}
  [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]

/-- Maximize the fixed subspace at a single vertex. The output is now
a genuine local witness over the identity field extension. The downstream
selection and gluing machinery is exactly that of FieldReflection. -/
private theorem local_witness [NeZero n] (D : System k X Y) (i : ι)
    [FiniteDimensional k (X i)] [FiniteDimensional k (Y i)]
    (W : Blocks (D.atH i) (D.atJ i) n) : Nonempty (Witness (D.atH i) (D.atJ i) k) := by
  let fixed (m : D.H × D.J) := (m.2.val i ∘ₗ m.1.val i).fixedSubmodule
  obtain ⟨m,_,maximal⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True) fixed ⟨0,trivial⟩
  obtain ⟨f,hf,g,hg,_,inc,fgf,gfg⟩ :=
    System.partial_inverse (D := D) i m.1.property m.2.property
  have hgf : ∀ x, g i (f i x) = x := by
    by_contra! miss
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,hlt⟩ := block_improve (D.closed i) W
      (f := f i) (g := g i) ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩ fgf gfg miss
    let o : D.H × D.J := (⟨_,System.adapt_mem hf hg ha⟩,
      ⟨_,System.adapt_mem (D := D.swap) hg hf hb⟩)
    have cap : fixed o ≤ fixed m := maximal trivial (inc.trans hlt.le)
    exact hlt.not_ge (cap.trans inc)
  have dims : n * finrank k (X i) = n * finrank k (Y i) := by
    simpa [Module.finrank_pi_fintype] using W.iso.finrank_eq
  have dim := Nat.eq_of_mul_eq_mul_left (NeZero.pos n) dims
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := f i)).mp
    (show Function.LeftInverse (g i) (f i) from hgf).injective
  have hfg (y) : f i (g i y) = y := by
    obtain ⟨x,rfl⟩ := sur y
    exact fgf x
  let u : X i ≃ₗ[k] Y i := LinearEquiv.ofLinear (f i) (g i) (LinearMap.ext hfg) (LinearMap.ext hgf)
  refine ⟨⟨u.baseChange k k _ _,?_,?_⟩⟩
  · intro ℓ
    have e : contract (u.baseChange k k _ _).toLinearMap ℓ = (ℓ 1) • f i := by
      apply LinearMap.ext
      intro x
      change coeff ℓ ((u.baseChange k k _ _) (1 ⊗ₜ[k] x)) = (ℓ 1) • f i x
      rw [LinearEquiv.baseChange_tmul,coeff_tmul]
      rfl
    rw [e]
    exact (D.atH i).smul_mem _ ⟨_,hf,rfl⟩
  · intro ℓ
    have e : contract (u.baseChange k k _ _).symm.toLinearMap ℓ = (ℓ 1) • g i := by
      apply LinearMap.ext
      intro y
      change coeff ℓ ((u.baseChange k k _ _).symm (1 ⊗ₜ[k] y)) = (ℓ 1) • g i y
      rw [LinearEquiv.baseChange_symm_tmul,coeff_tmul]
      rfl
    rw [e]
    exact (D.atJ i).smul_mem _ ⟨_,hg,rfl⟩

/-- Matrix entries of a natural transformation between finite powers
are themselves natural transformations. -/
private lemma entry_natural [Preorder ι]
    (P : ∀ i j, i ≤ j → X i →ₗ[k] X j) (Q : ∀ i j, i ≤ j → Y i →ₗ[k] Y j)
    (F : ∀ i, (Fin n → X i) ≃ₗ[k] (Fin n → Y i))
    (h : ∀ i j (a : i ≤ j) z, F j ((P i j a).compLeft (Fin n) z) =
      (Q i j a).compLeft (Fin n) (F i z))
    (l m : Fin n) (i j : ι) (a : i ≤ j) (x : X i) :
    entry (F j).toLinearMap l m (P i j a x) =
      Q i j a (entry (F i).toLinearMap l m x) := by
  have t : (P i j a).compLeft (Fin n) (Pi.single m x) = Pi.single m (P i j a x) := by
    funext w
    exact LinearMap.apply_single (fun _ : Fin n => P i j a) m w x
  have k := congrFun (h i j a (Pi.single m x)) l
  rw [t] at k
  exact k

variable [∀ i, FiniteDimensional k (X i)] [∀ i, FiniteDimensional k (Y i)]

/-- Cancellation of a positive simultaneous multiplicity on a small
pointwise finite-dimensional poset diagram, with unrestricted index set. -/
theorem poset_cancel [Preorder ι] [NeZero n]
    (P : ∀ i j, i ≤ j → X i →ₗ[k] X j) (Q : ∀ i j, i ≤ j → Y i →ₗ[k] Y j)
    (F : ∀ i, (Fin n → X i) ≃ₗ[k] (Fin n → Y i))
    (h : ∀ i j (a : i ≤ j) z, F j ((P i j a).compLeft (Fin n) z) =
      (Q i j a).compLeft (Fin n) (F i z)) :
    ∃ f : ∀ i, X i ≃ₗ[k] Y i, ∀ i j (a : i ≤ j) x, f j (P i j a x) = Q i j a (f i x) := by
  have hs (i j) (a : i ≤ j) z : (F j).symm ((Q i j a).compLeft (Fin n) z) =
      (P i j a).compLeft (Fin n) ((F i).symm z) := by
    apply (F j).injective
    rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]
  let A := {p : ι × ι // p.1 ≤ p.2}
  let src (a : A) := a.val.1
  let dst (a : A) := a.val.2
  let D := TensorTDA.R3.FieldReflection.Diagram.vertices (src := src) (dst := dst)
    (X := X) (Y := Y) (fun a => P _ _ a.property) (fun a => Q _ _ a.property)
  have W (i) : Blocks (D.atH i) (D.atJ i) n := by
    refine ⟨F i,?_,?_⟩
    · intro l m
      exact ⟨fun j => entry (F j).toLinearMap l m,
        fun a => entry_natural P Q F h l m _ _ a.property,rfl⟩
    · intro l m
      exact ⟨fun j => entry (F j).symm.toLinearMap l m,
        fun a => entry_natural Q P (fun j => (F j).symm) hs l m _ _ a.property,rfl⟩
  obtain ⟨u,v,hi,hr⟩ := D.glue (fun i => Classical.choice (local_witness D i (W i)))
  refine ⟨fun i => LinearEquiv.ofLinear (u i) (v i)
    (LinearMap.ext (hi i).2) (LinearMap.ext (hi i).1),?_⟩
  intro i j a x
  obtain ⟨f,hf,_,_,he⟩ := hr {i,j} (by simp)
  change u j (P i j a x) = Q i j a (u i x)
  rw [← (he j (by simp)).1,← (he i (by simp)).1]
  exact hf (⟨(i,j),a⟩ : A) x

end Repair


section Powers

variable {d : ℕ} {t : ℝ≥0} {X Y : PTG.TightWindows.Diagram k d}
  {U V : Window d}

/-- A finite power, equivalently a finite direct sum in these coordinates. -/
def power (n : ℕ) (X : PTG.TightWindows.Diagram k d) : PTG.TightWindows.Diagram k d where
  obj p := Fin n → X.obj p
  map h := (X.map h).compLeft (Fin n)
  ident p x := funext fun i => X.ident p (x i)
  comp h l x := funext fun i => X.comp h l (x i)

def imageEquiv (n : ℕ) (X : PTG.TightWindows.Diagram k d) (U : Window d) :
    (Fin n → X.image U) ≃ₗ[k] (power n X).image U := by
  let f := (X.image U).subtype.compLeft (Fin n)
  have hf (z : Fin n → X.image U) : f z ∈ (power n X).image U := by
    have h (i : Fin n) : ∃ x, X.map U.valid x = (z i).val := (z i).property
    choose x hx using h
    exact ⟨x,funext hx⟩
  apply LinearEquiv.ofBijective (f.codRestrict _ hf)
  constructor
  · intro x y e
    exact funext fun i => Subtype.ext (congrFun (congrArg Subtype.val e) i)
  · intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨fun i => ⟨y.val i, x i, congrFun hx i⟩,Subtype.ext rfl⟩

lemma image_natural (n : ℕ) (X : PTG.TightWindows.Diagram k d) (h : U ≤ V)
    (z : Fin n → X.image U) :
    imageEquiv n X V ((X.transport h).compLeft (Fin n) z) =
      (power n X).transport h (imageEquiv n X U z) := rfl

theorem rank_power (n : ℕ) (X : PTG.TightWindows.Diagram k d) (U : Window d) :
    (power n X).rank U = n * X.rank U := by
  unfold PTG.TightWindows.Diagram.rank
  rw [← (imageEquiv n X U).finrank_eq,Module.finrank_pi_fintype]
  simp

variable [NeZero n]

abbrev liftPoint (n : ℕ) (P : Tight X Y t) : Tight (power n X) (power n Y) t :=
  ⟨P.left,P.right,P.aligned,by rw [rank_power, rank_power, P.equal]⟩

abbrev dropPoint (P : Tight (power n X) (power n Y) t) : Tight X Y t := by
  have he := P.equal
  rw [rank_power, rank_power] at he
  exact ⟨P.left,P.right,P.aligned,Nat.eq_of_mul_eq_mul_left (NeZero.pos n) he⟩

lemma lift_mono (n : ℕ) {P Q : Tight X Y t} (h : P ≤ Q) : liftPoint n P ≤ liftPoint n Q :=
  ⟨h.1,h.2⟩

lemma drop_mono {P Q : Tight (power n X) (power n Y) t} (h : P ≤ Q) :
    dropPoint P ≤ dropPoint Q := ⟨h.1,h.2⟩

def powerIso (n : ℕ) [NeZero n] (e : ImageIso X Y t) : ImageIso (power n X) (power n Y) t where
  app P := ((imageEquiv n X P.left).symm.trans
    (LinearEquiv.piCongrRight fun _ => e.app (dropPoint P))).trans (imageEquiv n Y P.right)
  natural := by
    intro P Q h x
    obtain ⟨z,rfl⟩ := (imageEquiv n X P.left).surjective x
    rw [← image_natural n X h.1]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [← image_natural n Y h.2]
    exact congrArg (imageEquiv n Y Q.right) (funext fun i => e.natural (drop_mono h) (z i))

theorem cancel_iso (e : ImageIso (power n X) (power n Y) t) : Nonempty (ImageIso X Y t) := by
  let F := fun P : Tight X Y t =>
    ((imageEquiv n X P.left).trans (e.app (liftPoint n P))).trans (imageEquiv n Y P.right).symm
  have hn (P Q : Tight X Y t) (h : P ≤ Q) (z : Fin n → X.image P.left) :
      F Q ((X.transport h.1).compLeft (Fin n) z) =
        (Y.transport h.2).compLeft (Fin n) (F P z) := by
    apply (imageEquiv n Y Q.right).injective
    simp only [F,LinearEquiv.trans_apply, image_natural, LinearEquiv.apply_symm_apply]
    exact e.natural (lift_mono n h) _
  obtain ⟨f,hf⟩ := poset_cancel
    (k := k) (n := n) (ι := Tight X Y t)
    (X := fun P => ↥(X.image P.left)) (Y := fun P => ↥(Y.image P.right))
    (fun P Q (h : P ≤ Q) => X.transport (Tight.le_iff.mp h).1)
    (fun P Q (h : P ≤ Q) => Y.transport (Tight.le_iff.mp h).2) F hn
  exact ⟨⟨f,fun {_ _} h x => hf _ _ h x⟩⟩

theorem W_power_iff : W (power n X) (power n Y) t ↔ W X Y t := by
  constructor
  · intro h
    obtain ⟨e⟩ := h.iso
    refine ⟨⟨?_,?_⟩,cancel_iso e⟩
    · intro U
      have H := h.right U
      rw [rank_power,rank_power] at H
      exact Nat.le_of_mul_le_mul_left H (NeZero.pos n)
    · intro U
      have H := h.left U
      rw [rank_power,rank_power] at H
      exact Nat.le_of_mul_le_mul_left H (NeZero.pos n)
  · intro h
    obtain ⟨e⟩ := h.iso
    refine ⟨⟨?_,?_⟩,⟨powerIso n e⟩⟩
    · intro U
      rw [rank_power,rank_power]
      exact Nat.mul_le_mul_left n (h.right U)
    · intro U
      rw [rank_power,rank_power]
      exact Nat.mul_le_mul_left n (h.left U)

/-- Simultaneous finite replication leaves the full distance unchanged on
arbitrary pointwise finite-dimensional persistence modules. -/
theorem dW_power (n : ℕ) [NeZero n] (X Y : PTG.TightWindows.Diagram k d) :
    dW (power n X) (power n Y) = dW X Y := by
  unfold dW
  simp_rw [W_power_iff]

end Powers

#print axioms block_detect
#print axioms poset_cancel
#print axioms rank_power
#print axioms W_power_iff
#print axioms dW_power

end PTG.TightWindows.Replication

