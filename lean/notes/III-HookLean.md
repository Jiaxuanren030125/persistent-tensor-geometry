# Hook interleavings descend to rectangles

> [Proof group III/HookLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

29 December 2026 · Internal research note · Lean namespace `HookDescent`

Five-page proof · LaTeX source · Lean modules · Build and replay · Verification record

## Decision

**The reverse implication is true without a length hypothesis.** The forward assertion of Lemma 4.6 in [Botnan, Oppermann, Oudot and Scoccola, arXiv:2208.00300v3, pp. 15–16](https://arxiv.org/pdf/2208.00300v3#page=15) fails, even for three congruent squares on each side over every field. The planar sharpness application following its proof still holds by a direct argument.

The construction also gives **unbounded hook distance at fixed rectangle distance**. For every field and integer $m\ge3$, there are two three-dimensional families of $3m+1$ boxes with $d_I(R_A,R_B)=2$ and $d_I(H_A,H_B)=m$. Every nonzero direct summand of either rectangle sum fails to be 2-interleaved with zero. The family sizes and the third side length grow with $m$.

| Result | Lean declaration in the namespace above |
|---|---|
| A single shifted map descends uniquely | [`descend` and `descend_unique`](../src/III/HookLean/HookDescent/Core.lean) |
| Interleavings and extended distance for explicit sums | [`hooks_to_rectangles` and `distance_le`](../src/III/HookLean/HookDescent/Core.lean) |
| The same result for diagrams specified up to natural isomorphism | [`Diagram.hooks_to_rectangles` and `Diagram.distance_le`](../src/III/HookLean/HookDescent/Diagrams.lean) |
| Intrinsic quotient on arbitrary diagrams | [`Diagram.quotientIso`](../src/III/HookLean/HookDescent/Diagrams.lean) and [`Diagram.quotient_distance`](../src/III/HookLean/HookDescent/Diagrams.lean) |
| Three squares per side, distances $2,5/2$ | [`Gap.Planar.counterexample` and `Gap.Planar.distances`](../src/III/HookLean/HookDescent/Examples.lean) |
| Three cubes per side, distances $1,2$ | [`Gap.Spatial.distances`](../src/III/HookLean/HookDescent/Examples.lean) |
| Three squares against one over $\mathbb F_2$ | [`Example.counterexample`](../src/III/HookLean/HookDescent/Examples.lean) |
| All nonzero retracts are long in the two three-by-three examples | [`Diagram.counterexample`](../src/III/HookLean/HookDescent/Summands.lean) applied to `Gap.Planar.exampleData` or `Gap.Spatial.exampleData` |
| Arbitrary gap with all nonzero retracts long | [`Diagram.exact_unbounded_family` and `Diagram.family_card`](../src/III/HookLean/HookDescent/Family.lean) |
| Direct proof of the planar sharpness example | [`Sharp.sharpness`](../src/III/HookLean/HookDescent/Sharpness.lean) |

## Why descent works

For real corners with every $a_i<b_i$, the hook is the indicator of $p\ge a,\ b\nleq p$, and the rectangle is the indicator of $\prod_i[a_i,b_i)$. The quotient $\pi$ keeps exactly those hook coordinates still in the rectangle.

For a nonzero component $H(a,b)\to H(c,e)[t]$, naturality at the source generator and relation forces $c\le a+t$ and $e\le b+t$. A source kernel coordinate at $p$ has $p_i\ge b_i$ for some $i$, so $p_i+t\ge e_i$. This kills the target rectangle coordinate. [`entry_endpoints`](../src/III/HookLean/HookDescent/Core.lean) and `kernel_preserved` implement this argument. Surjectivity gives a unique quotient map. The pointwise linear section used to construct it need not be natural. The descended maps respect translated composition and the canonical translations, so both return laws descend.

The proof uses mathlib's algebraic direct sum of the actual indicator fibers. Distinct indices can have equal endpoints. It works for arbitrary label types, with no finiteness assumption on the number of summands, and any nonempty set of axes. The grading is the full real product. The field universe is arbitrary. No common region, regularity, or attainment of an infimum is assumed.

A second proof uses the category of functors from the product preorder to `ModuleCat`. It sets

$$
 K_p(M)=\sum_{\substack{q\ge p\\q_i=p_i\ \text{for some }i}}\ker(M_p\to M_q),
 \qquad Q(M)_p=M_p/K_p(M).
$$

The join $q\vee r$ shows that an image at $r\ge p$ is still killed with the same coordinate fixed. The quotient is an endofunctor commuting with translations up to canonical isomorphism. It preserves pointwise finite dimensionality. On hook sums this kernel is exactly the kernel of $\pi$, giving $Q(H_A)\cong R_A$ for any indicated decomposition. On bounded rectangle sums $Q(R_A)=0$ in dimension at least two. The zero result limits any interpretation of $Q$ as a projection onto rectangles.

The two directions of an interleaving may use different nondecreasing, extensive coordinatewise reindexings. Ordinary diagonal translations by a common nonnegative real are a specialization. [`Diagram.sum_iff`](../src/III/HookLean/HookDescent/Summands.lean) identifies the two formal presentations for direct sums.

## Why lifting fails

For the planar example use squares of side 5 born at $(s,-s)$, with $s=-2,-1,2$ on the left and $s=0,2,3$ on the right. Take delay 2. The entrywise products of the two arrow coefficients, in source-row order, are

$$
 P=\begin{pmatrix}1&0&0\\1&0&0\\-1&1&1\end{pmatrix}.
$$

On each nonzero entry use coefficient 1 forward and the indicated coefficient backward. All row and column sums are one. At the return shift 4, different same-side labels have disjoint source and final supports in some axis. Only diagonal returns are tested. A hook return may still be visible after crossing one upper face. At $(-1,2)$, two left hook coordinates survive every return below delay $5/2$, through at most one possible right coordinate. This rules out every lift and every alternative hook interleaving at 2.

For the growing family, use common sides $(5,5,2m)$ and births $(s,-s,0)$. The [signed matrix](../src/III/HookLean/HookDescent/Paths.lean) adds successive paths to a base diagonal. It has unit row and column sums in every characteristic. At $(m,0,0)$ the third coordinate keeps $m+1$ left hook coordinates alive through all delays below $m$. Only $m$ right labels can have been born. [`rank_bound`](../src/III/HookLean/HookDescent/Paths.lean) formalizes the resulting dimension obstruction. The exact version moves the first right position from 0 to 3, leaving the matrix valid by the cancellation of the original diagonal entry. The unmodified family is also proved, with rectangle distance at most 2. The proof that all nonzero summands satisfy the length hypothesis uses arbitrary split inclusions and retractions, independently of decomposition uniqueness.

## Scope of the literature comparison

The source PDF is arXiv:2208.00300v3 dated 30 August 2024, SHA-256 `b55dad0d49f9bc75db1adf4038f66cd182720515ff1610d3fadd1199c9d7ffda`. Sections 2.3, 2.5–2.10 and 4.2 set the conventions. The question appears immediately after Lemma 4.6. The proof above addresses that version. It makes no assumption about corrections in other editions.

[Bjerkevik, arXiv:1609.02086v3, Examples 5.1 and 5.2, pp. 16–17](https://arxiv.org/pdf/1609.02086v3#page=16) gives the earlier rectangle mechanism and the six corner pairs with matrices in equation (15). Example 5.1 includes a side length 2 at delay 1. The all-long examples above do not use that short summand. For the sharpness application the code evaluates the six corner pairs directly as hook data. It proves both inverse equations, admissibility, $d_I=1$ and $d_B=3$ over every field. The matching relation enforces injectivity in both directions, while unmatched labels must interleave with zero at the tested delay. This supplies the sharpness witness independently of the printed lifting assertion. It does not reprove the general matching upper bound.

The paper's pointwise finite dimensional setting follows by restricting the general construction. The Lean files do not identify arbitrary indecomposables by a classification theorem or prove uniqueness of barcode decompositions. The sharpness result uses the displayed indexed hook barcodes. The mathematical results require no OpenAI manuscript, so the manuscript ledger is empty. Targeted searches for the reverse comparison and corrections located the cited version and related work. They do not establish priority or exclude other solutions. Nothing has been submitted for external review.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/HookLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 9 source files, including any shared local dependencies.
