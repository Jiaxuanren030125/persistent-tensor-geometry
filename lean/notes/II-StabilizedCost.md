# The cost of stabilization in Lean

> [Proof group II](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

[Lean source](../src/II/StabilizedCost.lean) · [Research article](../../preprints/II/32-Stabilization/paper.tex)

**Scope.** The module proves the limiting formula, maximality and normalization for a comparison geometry satisfying explicit laws. It also verifies a concrete part of the geometric input, the complementary-time matrix and its integrated rank estimate for a two-layer interleaving of finite-dimensional modules on the real parameter space. The namespace is `TensorTDA.R2.Mass`.

## 1. Analytic theorem

Let $K:\mathbb R\to\mathbb R$ be nonnegative for positive arguments, and $A\ge0$. In `Refines`, the hypothesis is

$$
 K(e)\le J K(h)+(J-1)A
 \qquad(e,h>0,\ J\in\mathbb N,\ J>0,\ h\le Je).
$$

At `rounded_bound`, the choice $J=\lceil h/e\rceil$ gives the finite estimate

$$
 eK(e)\le h(K(h)+A)+eK(h).
$$

The theorem [`stabilization_limit`](../src/II/StabilizedCost.lean) gives

$$
 \lim_{e\downarrow0} eK(e)=\inf_{h>0}h(K(h)+A).
$$

No monotonicity, minimizer or continuity is required. The lower estimate at scale $e$ subtracts $eA$ from the infimum. The upper estimate first fixes a comparison scale whose corrected value is below a prescribed strict upper bound on the infimum, then sends $e$ to zero.

## 2. How the mass estimate enters

The abstract `Geometry` has an additive commutative monoid of objects, a nonnegative real mass homomorphism $m$, and a relation $X\simeq_h Y$. Its intended objects are isomorphism classes under direct sum. The relation has identity, reversal, direct-sum compatibility, enlargement of the delay, composition with addition of delays, and finite positive distance to zero. Its final field `divide` is a finite subdivision property. A comparison at delay $h$ should have a sequence of $J+1$ comparisons at delay $e$ whenever $h\le(J+1)e$, with the $J$ interior masses paired in reverse order and each paired sum at most the sum of the endpoint masses. An interior midpoint, when present, is paired with itself.

Three separate formal calculations support that hypothesis.

* [`complementary_zero`](../src/II/StabilizedCost.lean) and `complementary_rank` take four commuting block equations and prove $T'\operatorname{diag}(1,-1)T=0$, hence the rank bound by the middle dimension over any field, including characteristic two.
* A `Twin` specifies an actual diagram on the two layers $\{0,1\}\times\mathbb R^d$. An arrow between layers is allowed when all target coordinates are at least the source coordinates plus the prescribed delay $h$. The triangle laws include naturality and the two interleaving returns. The definition `Twin.T` uses the block with inputs $X(p-t),Y(p-h+t)$ and outputs $X(p+t),Y(p+h-t)$. The proof [`Twin.rank_pair_at`](../src/II/StabilizedCost.lean) applies the linear algebra result to the matrices at $(p,t)$ and $(p-h,h-t)$. The theorem [`Twin.interpolation_mass`](../src/II/StabilizedCost.lean) integrates the estimate over $\mathbb R^d$ using translation invariance of product Lebesgue measure. It requires integrability of the two ranks and the two layer dimensions. The lemmas `frame_moves`, `transport_range`, `transport_identity` and `transport_comp` construct the maps between the image spaces as actual restrictions of the output arrows and prove their coherence. The two endpoint projection maps are bijective by `endpoint_left` and `endpoint_right`.
* [`sample_path`](../src/II/StabilizedCost.lean) turns a real-time path with those endpoint values, short comparisons and paired mass inequality into the exact finite condition used in `Geometry.divide`. It takes a global function of real time and uses it only on $[0,h]$.

These statements are connected on paper by taking the isomorphism classes of the image modules. Packaging the specific finite-grid category as a Lean instance, proving its closure and integrability from the grid conventions, and identifying a chosen library's interleaving structure with the two-layer diagram are outside this module. No quantitative refinement law for auxiliary costs is assumed in `Geometry`.

## 3. Stabilization and its universal property

Write $A(X,Y)=(m(X)+m(Y))/2$. The definition `Geometry.cost X Y h` is the infimum of $m(Z)$ over common auxiliary objects with $X+Z\simeq_hY+Z$. All assertions concerning finite-scale cost use positive delay.

| Claim | Lean statements in `Geometry` |
|---|---|
| A path gives one comparison after adding each interior term once. Auxiliary objects exist at every positive delay. | [`telescope`](../src/II/StabilizedCost.lean), `stabilizer_exists` |
| The total interior mass is bounded by the number of interior terms times the mean of the endpoint masses. | `mass_inside` |
| The finite-scale costs satisfy the stated integer refinement law, including for an unattained infimum. | [`cost_refines`](../src/II/StabilizedCost.lean) |
| The finite-scale triangle bound charges one copy of the middle object. Adding a common term changes the infimal auxiliary mass by at most its mass. | `cost_triangle`, `cost_cancel` |
| The limiting distance is nonnegative, symmetric, zero on the diagonal and satisfies the triangle inequality and exact cancellation. | [`dist_limit`](../src/II/StabilizedCost.lean), `dist_nonneg`, `dist_symm`, `dist_eq_zero_self`, `dist_triangle`, `dist_cancel` |
| It is bounded by the mean mass times the ordinary distance and dominates every translation-invariant competitor subject to that upper bound. | `dist_le_mean_raw`, `dominated_by_dist`, [`maximal`](../src/II/StabilizedCost.lean) |

The same proof gives another formula [`stabilized_raw_formula`](../src/II/StabilizedCost.lean):

$$
 D(X,Y)=\inf_Z A(X+Z,Y+Z)\,d_{\mathrm{raw}}(X+Z,Y+Z).
$$

Here $d_{\mathrm{raw}}$ takes the infimum over actual positive comparison delays. Both infima are nonempty by the geometric hypotheses. The derivation uses no prior cancellation law on the monoid itself.

## 4. Normalization and transfer

[`normalized_limit`](../src/II/StabilizedCost.lean) applies the subadditive-sequence theorem to the distances of repeated copies, so the normalized value equals their per-copy infimum. Define

$$
 B_h(X,Y)=\inf_{j\ge1}\frac{hK_h(jX,jY)}{j}.
$$

The [`recycle`](../src/II/StabilizedCost.lean) lemma uses one auxiliary object again at each of many consecutive comparisons. In particular using the exact delays $h/l$ and $l$ such comparisons avoids rounding in the proof of $B_h\le\overline D$. The theorem [`uniform_bound`](../src/II/StabilizedCost.lean) gives

$$
 0\le \overline D(X,Y)-B_h(X,Y)\le hA(X,Y).
$$

The function `budget` computes $B_h$, and `budget_limit` proves its limit. The lemmas `normalized_triangle`, `normalized_cancel`, `normalized_nsmul`, `normalized_add` and `normalized_congr` cover the algebraic norm laws on integral differences. The theorem `normalized_maximal` is maximality against integral-homogeneous competitors.

Theorems `budget_invariance` and [`normalized_invariance`](../src/II/StabilizedCost.lean) cover an additive change of model that preserves comparison and does not increase mass. They additionally require `Descends`: for each comparison after the change of model, with an arbitrary auxiliary object there, a comparison of some positive number of copies exists in the original model at the same delay, using at most the same auxiliary mass per copy. The repetition factor may depend on every part of the witness. The field-theoretic verification of this premise by finite polynomial equations, specialization and restriction of scalars remains in the article.

More generally `cost_functor`, `dist_functor` and [`normalized_functor`](../src/II/StabilizedCost.lean) verify the contraction conclusion for additive maps with mass bound $C\ge0$ and comparison preservation. The tensor-specific hypotheses and exact operator norms are separate paper arguments.

## 5. Additive tests and the comparison with zero

[`additive_test`](../src/II/StabilizedCost.lean) and `normalized_test` show that any additive $f$ with $f(X)-f(Y)\le h\,m(X)$ on every comparison has absolute differences bounded by both distances. In `RankProfile`, the radius-dependent observations are additive, interval-integrable, nonnegative, bounded by the object mass and ordered under a shift of the radius at every comparison. The one-step estimate for their interval integrals is proved by translating the integral and bounding the two remaining boundary terms. [`interval_gap`](../src/II/StabilizedCost.lean) gives a positive normalized distance from a strictly positive uniform gap on an interval of positive length. The stronger assertion that the concrete Hom tests separate all objects uses the paper's finite-grid Hom criterion. In Lean `eq_of_dist_zero` and `eq_of_normalized_zero` explicitly require a separating family.

`Geometry.Erosion` provides an additive endomorphism at one fixed positive scale, a relation modelling subquotients, one-step comparison to the erosion, eventual vanishing, and a factorization condition. It also requires the object-mass order to be strict on proper subquotients. Under those assumptions [`Erosion.least_stabilizer`](../src/II/StabilizedCost.lean) proves existence of the least auxiliary object for comparison against zero and uniqueness of its minimum-mass class. Its explicit representative is the sum of positive iterates up to extinction. With these erosion data at every scale, `normalized_zero_eq` proves equality of the two distances against zero.

## 6. Verification limits

The real split Grothendieck space, the Hahn–Banach extension, the field-specialization argument, the complete Hom separation theorem, the barcode transport identification, the Hölder inverse estimates and the completion statements are not certified by this file. Its abstract comparison, profile, erosion and finite-multiplicity descent premises are part of the formal theorem statements.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py II
~~~

This note concerns one file of the Volume II group. The command checks the six files together in the published order. See the [formalization guide](../SCOPES.md) for the boundary of each argument.
