# Finite-field rank completeness for thin sums

> [Proof group III/ThinLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

**Result.** [ThinSplit.lean](../src/III/ThinLean/ThinSplit.lean) proves `TensorTDA.Thin.Diagram.rank_complete_all` for every finite poset $P$, every finite field $K$ with $q=|K|>2$, and any two finite families of thin diagrams. The inputs may be disconnected or zero. Repeated summands and unequal index sets are allowed.

For each vertex take one copy of its space in the source and one in the target. Assign a scalar $Y_e\in K$ to each identity and cover. In the sum $X$ the resulting linear map is

$$
  (\Psi_Y x)_q=\sum_{\operatorname{target}(e)=q}
  Y_e X[\operatorname{source}(e),q]\,x_{\operatorname{source}(e)} .
$$

Lean proves that equality of all ranks of these maps is **equivalent to natural linear isomorphism of the two sums**. The theorem covers the finite-field case with $q>2$ of the separation theorem in [Trees.tex, Section 5](../../preprints/III/42-Trees/paper.tex). The signatures give the exact hypotheses.

## What is represented

A [Diagram](../src/III/ThinLean/ThinPosets.lean) stores an occupied set and the scalar of each structure map after choosing a basis at each occupied vertex. Values at incomparable pairs are unused. A diagonal entry is one at an occupied point and zero elsewhere. The composition law is required for all $p\le q\le r$. It forces all maps involving absent endpoints to vanish.

For a family $a_i$, the space at $p$ is a function space on exactly the labels $i$ occupied at $p$. [ThinNatural.lean](../src/III/ThinLean/ThinNatural.lean) proves identity and composition for the direct sum transports. A natural isomorphism in this development is an arbitrary linear equivalence at each vertex commuting with every comparable transport. [ThinComplete.lean](../src/III/ThinLean/ThinComplete.lean) proves the displayed probe formula and invariance under such equivalences. These equivalences may mix summands.

The input starts in thin coordinates. The choice of bases for an abstract category-theoretic diagram and a translation to a separate persistence library are outside this development. No regularity, realization or stabilization theorem is used here.

## The counting identity

Let $G=(R,C,E)$ be a finite connected bipartite incidence graph with an edge, with $h_e\ne0$ on every edge. Allow arbitrary coefficients $a_e$, including zeros. The tested matrix acts by

$$
  (A_a(Y)x)_i=\sum_{e\text{ in row }i} a_e Y_e x_{\operatorname{col}(e)}.
$$

The formula permits parallel edges. Write $h\sim a$ if there are invertible row and column scalings carrying $a$ to $h$. Put

$$
 w_h(Y)=\mathbf1_{\sum h_eY_e=0}-\mathbf1_{\sum h_eY_e=1},
 \qquad d_Y=\dim_K\ker A_a(Y),\qquad
 [d]_q=\sum_{0\le i<d}q^i .
$$

[ThinTransform.lean](../src/III/ThinLean/ThinTransform.lean) proves the stronger integer equation

$$
 \boxed{\displaystyle\sum_Y w_h(Y)[d_Y]_q =
        \mathbf1_{h\sim a}\,q^{|E|-|R|}} .
$$

The declaration `Pattern.projective_count` uses the geometric sum directly. The proof counts kernel vectors. For fixed $x$, write $B_xY=A_a(Y)x$. Translation by a kernel vector carrying the form $\sum h_eY_e$ to one cancels the two slices whenever that form is nonzero on $\ker B_x$. Otherwise the contribution is the cardinality of the kernel. Factoring the form through $B_x$ is equivalent to $h_e=u_{\operatorname{row}(e)}a_ex_{\operatorname{col}(e)}$.

Any solution has nonzero factors throughout. Connectivity propagates the ratio of two solutions. When solutions exist, exactly $q-1$ distinct column vectors contribute. For each one, $B_x$ is onto by testing a single edge at each row, so each kernel has size $q^{|E|-|R|}$. The zero vector terms cancel in the total signed count. Dividing by $q-1$ in the integers gives the boxed equation.

Since $[d]_q\equiv d\pmod{q-1}$, the declarations `Pattern.nullity_transform` and `Pattern.rank_defect_transform` prove

$$
 \sum_Y w_h(Y)\bigl(|C|-\operatorname{rank} A_a(Y)\bigr)
 \equiv\mathbf1_{h\sim a}\pmod{q-1}.
$$

The constant vanishes, so negating the rank gives the same result. The exact equation includes $q=2$. At $q=2$ the congruence is modulo one and cannot separate the cases. The geometric sum is nonlinear in nullity and does not itself give an additive detector on sums.

## From one pattern to all sums

| Files | Verified step |
|---|---|
| [ThinSlice](../src/III/ThinLean/ThinSlice.lean), [ThinPattern](../src/III/ThinLean/ThinPattern.lean), [ThinLinear](../src/III/ThinLean/ThinLinear.lean), [ThinTransform](../src/III/ThinLean/ThinTransform.lean) | Slice cancellation, dual factorization, uniqueness up to scaling, exact and modular counts |
| [ThinRestriction](../src/III/ThinLean/ThinRestriction.lean), [ThinSupport](../src/III/ThinLean/ThinSupport.lean) | Zero extension of a probe preserves its restricted rank. A matching array contains the target edges. At equal support sizes the scalings extend to the whole graph. |
| [ThinInteger](../src/III/ThinLean/ThinInteger.lean), [ThinSeparation](../src/III/ThinLean/ThinSeparation.lean) | Integer independence of the rank functions of distinct connected active arrays modulo scaling |
| [ThinScalings](../src/III/ThinLean/ThinScalings.lean), [ThinBlocks](../src/III/ThinLean/ThinBlocks.lean), [ThinOrbits](../src/III/ThinLean/ThinOrbits.lean) | Scaling invariance, rank additivity for the actual block map, matching of repeated summands by finite fibres |
| [ThinQuiver](../src/III/ThinLean/ThinQuiver.lean), [ThinVertices](../src/III/ThinLean/ThinVertices.lean), [ThinPosets](../src/III/ThinLean/ThinPosets.lean) | Identity edges force reciprocal scalings. Removing padding preserves rank. Cover intertwiners extend to all comparabilities. |
| [ThinNatural](../src/III/ThinLean/ThinNatural.lean), [ThinComplete](../src/III/ThinLean/ThinComplete.lean) | Natural equivalences of sums, the structure-map formula and rank completeness for connected summands |
| [ThinParts](../src/III/ThinLean/ThinParts.lean), [ThinPaths](../src/III/ThinLean/ThinPaths.lean), [ThinSplit](../src/III/ThinLean/ThinSplit.lean) | Decomposition along nonzero covers, connectivity of each doubled component and the final unrestricted finite-family theorem |

The integer argument uses the full modulus $m=q-1$. If any coefficient of a rank relation is not divisible by $m$, choose one with maximal support size among them. Its probe reduces to that coefficient modulo $m$, a contradiction. Thus every coefficient is divisible by $m$. Division gives another integer relation, so all powers of $m$ divide every coefficient. For $m>1$ the relation vanishes. No primality assumption on $m$ or upper bound on multiplicities enters the argument.

The component construction uses only classes meeting the occupied set. At each vertex the original occupied labels are in bijection with the unique component labels containing that vertex. The bijections commute with structure maps because every nonzero transport follows a chain of nonzero covers. An empty diagram contributes no components.

This directory addresses the finite-field separation argument. The infinite-field argument, scalar extension in the binary case, probe-complexity results and metric consequences lie outside its claims.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/ThinLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 19 source files, including any shared local dependencies.
