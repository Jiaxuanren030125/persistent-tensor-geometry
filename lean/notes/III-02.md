# Interpolation, comparison maps and stabilizer refinement

> [Proof group III/02](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

The Lean construction supplies every field of the R2 comparison geometry on natural isomorphism classes of bounded finite-grid vector-space diagrams. It proves the integer refinement inequality for the infimum over actual common auxiliary diagrams. The same inequality is available in the R1 diagram language.

## Main conclusions

Fix any field $k$, including fields of characteristic two. Grades are $p\in\mathbb R^d$ with the product order, and scalar shifts are diagonal. The fibres and field live in the same Lean universe. The interpolation accepts $h\ge0$. The cost results use $d\ge1$, positive delays and $J\in\mathbb N_{>0}$, as in [the R2 manuscript](../../preprints/II/32-Stabilization/paper.tex).

For any supplied pair of natural shift maps with the two return identities, [`interpolation`](../src/III/02/PTGInterpolation.lean) constructs a family $P_t$ on the whole closed time interval. For every $t,u\in[0,h]$,

$$
 P_0\cong X,\qquad P_h\cong Y,\qquad
 P_t\simeq_{|u-t|}P_u,\qquad
 m(P_t)+m(P_{h-t})\le m(X)+m(Y).
$$

The endpoint isomorphisms intertwine both *chosen* maps. [`recover_f` and `recover_g`](../src/III/02/PTGInterpolation.lean) give the equalities on vectors at every grade. [`move_comp`](../src/III/02/PTGInterpolation.lean) treats triples of times in any order and all grades with the required slack.

Let $K_h(X,Y)$ be the infimum of $m(Z)$ over diagrams $Z$ for which $X\oplus Z\simeq_hY\oplus Z$, and let $A=(m(X)+m(Y))/2$. For $h\le Je$ the files prove

$$
 K_e(X,Y)\le J K_h(X,Y)+(J-1)A,
 \qquad
 \lim_{e\downarrow0}eK_e(X,Y)=\inf_{h>0}h\big(K_h(X,Y)+A\big).
$$

[`refine_witness`](../src/III/02/PTGInterpolation.lean) starts from any one admissible $Z$ and produces an admissible $W$ at delay $e$ with $m(W)\le Jm(Z)+(J-1)A$. [`feasible`](../src/III/02/PTGInterpolation.lean) proves the feasible set nonempty at every positive delay. [`refinement` and `cost_limit`](../src/III/02/PTGInterpolation.lean) need no attainment of the infimum.

## Proof structure

All new declarations are under `TensorTDA.R3.Interpolation`. The core file imports only [`StabilizedCost`](../src/II/StabilizedCost.lean).

1. [`Grid`](../src/III/02/PTGInterpolation.lean) stores the fibres, linear arrows, identity and composition laws, pointwise finite dimension, a finite grid and bounded support. A cut $c$ is active at coordinate $p_i$ exactly when $c\le p_i$. Comparable grades sharing a cell have bijective structure maps. A single finite cut set can include all coordinate cuts. [`integrable_dim`](../src/III/02/PTGInterpolation.lean) compares grades with their meet inside a cell and expresses the dimension function as a finite sum of indicators of measurable cells clipped to the support box. The [finite representation](../src/III/02/PTGInterpolation.lean) chooses one representative per coordinate cut pattern, including both outer cells when present. The map is monotone, has finite range and is constant on cells. [`finite_model`](../src/III/02/PTGInterpolation.lean) gives natural linear equivalences with the diagram evaluated at those representatives.
2. [`step_cls`](../src/III/02/PTGInterpolation.lean) identifies the quotient relation with ordinary shifted natural transformations and both returns. Extending a boundary map by a target arrow defines it on every pair $p+h\le q$. Conversely restriction evaluates at $q=p+h$. [`twin`](../src/III/02/PTGInterpolation.lean) verifies all eight triangle types in R2's two-layer diagram.
3. [`image`](../src/III/02/PTGInterpolation.lean) uses the actual range of the R2 block. The two source shifts are $-t,-(h-t)$ and the target shifts are $t,h-t$. The four translated cut sets give [a grid for its arrows](../src/III/02/PTGInterpolation.lean). The output arrows give injectivity within a cell and the input arrows lift preimages for surjectivity. The original support radii $R,S$ give the bound $\max(R,S)+h$. Thus [`image_mass_pair`](../src/III/02/PTGInterpolation.lean) discharges all four integrability inputs to R2's `Twin.interpolation_mass`. The second pointwise rank is evaluated at $p-h$, before integrating.
4. Natural isomorphism defines the quotient. Binary direct sum induces a commutative monoid and mass an additive homomorphism. [`geometry`](../src/III/02/PTGInterpolation.lean) proves closure of comparisons under direct sum, enlargement and composition, as well as bounded comparison with zero. [`subdivision`](../src/III/02/PTGInterpolation.lean) specializes R2's sampling result to the constructed curve. For $J$ steps it charges the $J-1$ interior slices with multiplicity, including a self-paired midpoint. R2's telescope, mass estimate, infimum and limit theorems then apply.

## Subinterval coherence and convexity

[`PTGCoherence.lean`](../src/III/02/PTGCoherence.lean) imports the core. Restrict the comparison to the slices at $a\le b$, using delay $b-a$. Interpolating this pair at local time $u-a$ recovers the original slice at $u$. The two input corners cover the original source, and together the output projections detect both components. [`Arc.sub_block`](../src/III/02/PTGCoherence.lean) identifies the new block with this surjection followed by this injection. `Arc.recover` is a natural isomorphism. [`Arc.recover_move`](../src/III/02/PTGCoherence.lean) proves compatibility with every allowed cross-time arrow.

For $a\le u,v\le b$ and $u+v=a+b$, [`profile_pair`](../src/III/02/PTGCoherence.lean) gives

$$
 m(P_u)+m(P_v)\le m(P_a)+m(P_b).
$$

The midpoint case and the global mass bound yield [`profile_convex`](../src/III/02/PTGCoherence.lean). Reflecting the nearer endpoint across an interior point at least doubles any positive deviation of the mass above its chord. The supremum of the bounded deviations must therefore be nonpositive.

## R1 interoperability

[`PTGBridge.lean`](../src/III/02/PTGBridge.lean) imports the core and [`Bridge`](../src/I/Bridge.lean). Its `R1.Regular` predicate imposes only the grid and support conditions on R1's pointwise finite diagrams. The two conversions round-trip definitionally. [`R1.step_iff`](../src/III/02/PTGBridge.lean) uses the existing `TensorTDA.Interleaved` and `TensorTDA.diagonal`. [`R1.interpolate`](../src/III/02/PTGBridge.lean) and [`R1.auxCost_refines`](../src/III/02/PTGBridge.lean) state the results directly for those diagrams. [`R1.distance_eq`](../src/III/02/PTGBridge.lean) identifies the R1 extended nonnegative distance with the real R2 raw distance after embedding. Enlarging a zero-delay comparison by any positive amount handles the difference in conventions.

## Scope

The construction requires no input interpolation, path comparison rule, rank integrability, auxiliary existence, division law or cost inequality. The proof uses R2's block calculation, sampling lemma and analytic results as explicit dependencies. It does not establish metric separation by Hom tests, scalar-extension descent or the arbitrary-path variational formula. The R1 adapter concerns vector-space diagrams. Compatibility of an additional multilinear operation along the interpolating path lies outside this result.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/02
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 5 source files, including any shared local dependencies.
