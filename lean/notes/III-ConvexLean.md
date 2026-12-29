# Planar counterexamples with geometrically convex intervals

> [Proof group III/ConvexLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

## The claim checked

For every field and every positive odd integer `c`, there exist two pointwise finite-dimensional persistence modules on the product-ordered real plane. Each is a finite direct sum of interval modules. They admit an actual interleaving at scale one. Every interleaving scale is at least one. A partial matching of any two of their barcodes exists exactly at real scales at least `c + 2`. Thus the interleaving distance is 1 and the bottleneck distance is exactly `c + 2`. Both are attained. One construction uses closed convex upsets. A second construction has compact convex supports, with the very same two thresholds.

The resulting Lean theorem `TDA.ConvexPlanar.botnan_lesnick_9_2_false` refutes the dimension-two instance of [Botnan and Lesnick, Conjecture 9.2, p. 3200](https://msp.org/agt/2018/18-6/agt-v18-n6-p01-s.pdf#page=68). The published conjecture asks for a constant in every dimension. Failure in dimension two suffices. See also [arXiv v3, §§2.1–2.3 and 9](https://arxiv.org/pdf/1604.00655v3#page=48) for the interval, interleaving and barcode conventions.

Here finiteness means a finite barcode and a finite family of defining half-planes per support. The geometric shape predicates in the final theorem signatures require closed convex upper sets or compact convex sets. The finite half-plane descriptions are explicit in the constructions. No claim of finite generation or finite presentation of the persistence modules as graded modules is made. The sloping boundaries of these upsets need not have finitely many minimal points.

## Formalization

All names below are in `TDA.ConvexPlanar`.

* `ConvexEmbedding.lean` proves `convex_realization`. A bounded directed real pseudometric on a finite set has a realization by closed convex upsets of the real plane. Both shifted inclusion and membership along specified diagonal lines recover the directed costs, for every real shift.
* `ConvexGraph.lean` proves `graph_covers`, `of_deficit` and `thresholds`. Truncating the graph distance at `C = c + 2` preserves the directed triangle inequality. A walk crossing the bipartition has odd length. Therefore any such walk shorter than `C` has length at most `c`. A matching below `C` contradicts the strict neighborhood deficit. At `C` every pair passes both inclusion tests.
* `ConvexBarcodes.lean` defines `IsInterval`, `IntervalCoordinates`, `Presentation`, `barcodeDist` and `Conjecture92Plane`. Order-convexity, nonemptiness and connectivity by a finite chain of comparable points are explicit. Geometric convexity uses Mathlib's `Convex ℝ`. The scalar coordinates identify every live fiber with the field and every exterior fiber with zero. The structure maps are identities in these coordinates on the interval. The theorem `IntervalCoordinates.scalar` proves that a single scalar represents an endomorphism on the whole bar. Consequently `Presentation.barcode` proves indecomposability for every interval decomposition in this encoding.
* `ConvexStability.lean` proves `closed_convex_examples`, `exact_convex_gap` and `botnan_lesnick_9_2_false`. The first two theorems give closed convex upper supports. The property `Example.pair` is quantified over every choice of two decompositions into nonzero indecomposable diagrams. The index types are arbitrary small types, with no finiteness assumption. `Example.on_presentations` applies in particular to every pair of interval decompositions. `Example.matching` and `Example.bottleneck` additionally allow free choice of the two barcodes. The formulation `Conjecture92Plane` uses the actual barcodes and their distance, with no a priori pointwise finite-dimensional hypothesis.
* `ConvexTruncate.lean` proves `Corner.cut_inter`. Cutting all diagrams at the same upper corner preserves an interleaving at any nonnegative scale.
* `ConvexExtension.lean` proves `Corner.extend_barcode` and `Corner.reflect_iso`. For diagrams vanishing outside the lower cone of the upper corner `b`, pulling back along `p ↦ p ⊓ b` preserves indecomposability and reflects natural isomorphisms.
* `ConvexWindow.lean` proves `Corner.cut_barcode`, `Corner.cut_recovery` and `box_bar`. A clipped family extends to an upset family. The public recovery theorem applies there, giving an actual bijection of labels and isomorphisms after restriction. Each clipped indicator has its own scalar coordinates and the required order, connectivity, compactness and convexity proofs.
* `ConvexProbes.lean` proves `Box.live` and `Box.reaches`. At every scale through the cap, a chosen nonzero coordinate survives the double shift. Every interleaving must pass through a nonzero target fiber. A matched partner must satisfy the corresponding directed cost bound and an unmatched bar is impossible in this range.
* `ConvexCompact.lean` proves `Box.lift_thresholds`, `compact_convex_examples`, `exact_compact_gap` and `no_compact_bound`. Thus the failure holds even for finite sums of compact convex interval modules. As in the unbounded case, the result covers all barcodes and gives the exact distances for both bottleneck conventions.

The diagrams are indexed by `ℝ × ℝ`. The field and the diagram fibers share a universe, arbitrary in the theorem. The public library uses `Type` for labels, including arbitrary infinite index types. Repeated bars have distinct labels. The maps and direct sums in the proof are linear maps between the individual fibers, with all naturality and composition conditions. The test on an unmatched label is an interleaving with zero, equivalent in this convention to vanishing of the double-shift structure map. All distances use extended nonnegative real infima.

## Geometry

Number the vertices from 1 through `N`. Write `D = N + 1` and `T = C + 1`. For the row indexed by `j`, use the affine function

```
L_j(x,y) = j x + (D - j) y + D T j².
p_i = (T(i² - 2 D i), T i²).
L_j(p_i + (t,t)) = D(T(i - j)² + t).
```

The support for the vertex `v` is the intersection of the inequalities `D d(j,v) ≤ L_j(x,y)`. Both coordinate coefficients are positive integers. The formula avoids division by multiplying the rows by the common positive denominator. The entry at `i` determines membership along the entire line through `p_i`. Every other row has at least a unit of spare capacity whenever the entry at `i` passes. The triangle inequality then shows that the whole translated support is included exactly when `d(v,w) ≤ t`.

For the compact result, the single common rectangle contains the test grades `p_i` and their translates up to `p_i + (2C,2C)`. The common upper corner belongs to every clipped support and gives a path of length two in its comparability graph. The lower and upper bounds are proved separately. The original matrices and permutations give the upper bounds after both cuts. In the reverse direction the nonzero test fibers enforce the necessary lower bounds. No equality of distances under arbitrary truncation is used.

## Dependency boundary

The inverse-matrix obstruction is existing work by Jiaxuan Ren in the [public library at commit 1e698aad2cc4253c87d641ed9b58f96c757203c2](https://github.com/Jiaxuanren030125/no-uniform-weakening-lean/tree/1e698aad2cc4253c87d641ed9b58f96c757203c2). This development applies the imported theorem `TDA.inverse_counterexample` to obtain a strict neighborhood deficit for the support graph of inverse matrices over the given field. The supporting walk API, natural-map comparison, barcode recovery for separated upset sums, and conversion to partial matchings also come from that dependency. The new geometric construction, arbitrary interval-coordinate interface, truncation analysis and bridges to the persistence statements are in this directory. The compact proof instantiates the same public matrix theorem directly to retain its witness grades.

No claim is made here about priority, peer review or formalization of external papers. The mathematical statement is encoded by the definitions and theorem signatures in the listed source files.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/ConvexLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 9 source files, including any shared local dependencies.
