# A cellular proof of the planar cubic estimate in Lean

> [Proof group III/CellularLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

The planar construction no longer assumes an ordinary resolution of the intersection diagram, its length or its cost. [CellGrowth.lean](../src/III/CellularLean/CellGrowth.lean) supplies all three inputs to `TensorTDA.Cubic.finite_source_growth` at $d=2$. [Bridge/BOOS.lean](../src/III/CellularLean/Bridge/BOOS.lean) continues to real grades and proves a comparison with every resolution by right-minimal hook covers.

## Main result

Import `Cover.Rank` for all results or `Bridge.BOOS` for the main comparison. The names below are relative to `TensorTDA.Cell`. The field is arbitrary. Write $g,r$ for the ordinary presentation label counts, $N=g+r$, and $B$ for the sum of ordinary label counts over any finite set of degrees containing 0 and 1. The proofs give

$$
 b^{\rm rk}(M) \le (4N^2+2)g \le 6 B^3
$$

in the concrete presentation model described below. Empty lists, ties, redundant columns, arbitrary characteristic and nonminimal ordinary presentations are allowed. No homological concentration, degree bound or count bound on the comparison resolution is an assumption.

- `FreePresentation.construct` constructs a rank-exact resolution by hooks on the ambient plane, of length at most two and size at most $(4N^2+2)g$. It needs no rank-exact resolution as input.
- `FreePresentation.compare` bounds every resolution by right-minimal covers by the same number. All nonzero hook labels vanish in degrees at least three.
- `cubic_comparison` proves that the maximum of the counts over all finite sets of degrees is attained on $\{0,1,2\}$, and that this maximum is at most $6B^3$. It uses the ordinary lists in degrees 0 and 1, their differential and augmentation, and the right-minimal hook resolution being measured. The remaining ordinary terms enter through their nonnegative counts alone.
- `real_cubic` in [CellResult.lean](../src/III/CellularLean/CellResult.lean) gives a direct version for a homogeneous matrix. Its size parameter is any integer at least $g+r$.

## Model and exact scope

The grade poset is `WithTop (ℝ × ℝ)`. The new top is one formal greatest point where the target module and all hooks have zero value. On the real plane an infinite death gives a principal hook. For label $(u,v)$ the support is $u\le x,\ v\nleq x$, so its effective death is $u\vee v$. The count includes each label having nonempty support once, regardless of repeated endpoints. Zero summands cost nothing. The adjoined point contributes no support.

The target module is the quotient of nested monotone subspaces of a common module as in [CubicLean/KernelLift.lean](../src/III/CubicLean/KernelLift.lean). [Bridge/CellPresentation.lean](../src/III/CellularLean/Bridge/CellPresentation.lean) uses a standard free presentation. Its differential between the active coordinate spaces is natural and exact at the generator term on every real grade. The augmentation is a natural surjection, extended by zero at the formal top. The columns are extracted by evaluating the differential at the relation births. Lean proves the span formula, an isomorphism between the resulting quotient and the given target, and the natural inverse. [Bridge/ChangeTarget.lean](../src/III/CellularLean/Bridge/ChangeTarget.lean) transports a hook resolution through that isomorphism and verifies all the ranks.

A `HookResolution` records actual natural maps, pointwise exactness, a surjective augmentation lifting transport kernels, and rank additivity for every short syzygy sequence. [Cover/Rank.lean](../src/III/CellularLean/Cover/Rank.lean) proves `rank_lifts_iff`, showing that the kernel-lifting field follows from the augmentation rank identity and pointwise surjectivity. For a surjection $A\to M$ with kernel $S$, the dimension of the image on transport kernels is $\dim\ker A_{pq}-\dim\ker S_{pq}=\dim\ker M_{pq}$ by the two rank identities at the source and on the arrow. The higher-step lifting argument uses `rank_add_iff_lift` in Lean. `ByCovers` requires right minimality of the augmentation and each differential onto its image. An endomorphism over the map has to be bijective at every fibre. A natural inverse is constructed in [CellCompare.lean](../src/III/CellularLean/CellCompare.lean). `cover_iff` verifies the two-sided-inverse formulation of this condition.

The reference is [Botnan, Oppermann, Oudot and Scoccola, arXiv 2208.00300v3](https://arxiv.org/pdf/2208.00300v3), Sections 2.11–2.14 on pp. 9–10 and Conjecture 5.30 on p. 24. The local text was checked against the version in the catalogue. The local PDF has SHA256 `b55dad0d49f9bc75db1adf4038f66cd182720515ff1610d3fadd1199c9d7ffda`.

For the conventional Betti-number statement one takes the first two terms of an ordinary minimal resolution, and the rank-exact minimal resolution supplied by BOOS Theorem 2.7. Zero terms may be added to the ordinary degree list. These categorical existence and classification results remain external. The files use concrete presentations, hook coordinates and maps. They do not construct a comparison functor from a separate library of arbitrary functor-category objects, prove the existence of minimal covers, or identify the abstract barcode invariant of that library. The numerical comparison and the small resolution itself are proved here. The higher-dimensional upper bound, matching lower families and exact planar maximum in [Cubic.tex](../../preprints/III/01-Cubic/paper.tex) are outside this development.

## Construction

1. [CellLine.lean](../src/III/CellularLean/CellLine.lean) proves the one-axis statement over an arbitrary ring. Chains are arrays on the full finite axis. An entry at $i$ is zero unless its head $i+r$ is at most the cutoff, with $r=0$ for vertices and $r=1$ for forward edges. The edge boundary is the previous entry minus the current one. Negative prefix sums invert it on arrays of sum zero, with the right support and submodule membership.
2. [CellGrid.lean](../src/III/CellularLean/CellGrid.lean) applies this twice. Write $D_x,D_y$ for the two differences. The maps are $w\mapsto(-D_yw,D_xw)$, $(u,v)\mapsto D_xu+D_yv$, and total summation. A vertex cycle is first summed horizontally. Solve the resulting vertical equation on the last column and subtract it before solving horizontally. For an edge cycle, horizontal summation and injectivity of $D_y$ give zero horizontal sum of its vertical component. Solve for the square coefficient horizontally. Injectivity of $D_x$ determines the remaining component.
3. [CellTop.lean](../src/III/CellularLean/CellTop.lean) adds a vertex at infinity and an edge from the finite maximum to infinity. On that edge a coefficient $w$ contributes $-w$ at the old maximum and $w$ at infinity. `cellular_exact` proves injectivity, both exactness statements and surjectivity at every target. [CellNatural.lean](../src/III/CellularLean/CellNatural.lean) proves naturality for every ambient linear map preserving the diagram, simultaneously with any increase of the target. No finite-dimensional hypothesis is used here.
4. [CellFrame.lean](../src/III/CellularLean/CellFrame.lean), [CellBasis.lean](../src/III/CellularLean/CellBasis.lean) and [CellBudget.lean](../src/III/CellularLean/CellBudget.lean) convert the actual submodules into labelled principal sums. Each cell uses the coefficient space of its lower corner and enters the complex at its upper corner. Source splittings may be chosen independently. At the terminal source fibre equality of dimensions forces injectivity of the assembled realization. Unsupported cells are zero.
5. [CellMap.lean](../src/III/CellularLean/CellMap.lean), [CellSeries.lean](../src/III/CellularLean/CellSeries.lean) and [CellResolution.lean](../src/III/CellularLean/CellResolution.lean) conjugate the differentials by these common linear realizations and continue the complex by empty labels. For $L(x,b)=U_x\cap D_b$ and finite maximum $m_*$, the actual pre-quotient count is bounded by

$$
 4\sum_{b\text{ finite}}\dim L(m_*,b)
 + \dim L(m_*,\infty) + \dim L(m_*,m_*).
$$

[CellGrowth.lean](../src/III/CellularLean/CellGrowth.lean) checks both the weighted bound required by the earlier proof and the direct area estimate.
6. [CellAxes.lean](../src/III/CellularLean/CellAxes.lean) sorts the distinct input coordinates. [CellFloor.lean](../src/III/CellularLean/CellFloor.lean) and [CellSample.lean](../src/III/CellularLean/CellSample.lean) extend ordinary maps by restriction from the largest pair. A missing floor forces zero. [CellPlane.lean](../src/III/CellularLean/CellPlane.lean) performs the diagonal quotient on the ambient lattice and obtains the explicit area and cubic bounds.
7. [CellCompare.lean](../src/III/CellularLean/CellCompare.lean) lifts a retraction one term at a time by projectivity of hooks on transport kernels and right minimality. [CellCount.lean](../src/III/CellularLean/CellCount.lean) proves the separate multiplicity step. At each grade projection onto coordinates born there kills all strictly earlier images. Under a pointwise surjection the surviving target coordinate vectors therefore lie in the span of one vector per surviving source label. This gives degreewise comparison, including multiplicities, before any alternating sum.

## Imports

The only direct import of another research package is `import CubicBound` in [CellFrame.lean](../src/III/CellularLean/CellFrame.lean). This imports the existing 24-module [CubicLean](III-CubicLean.md) development transitively. The remaining external imports are mathlib modules. The proof uses Lean 4.32.0 and mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/CellularLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 46 source files, including any shared local dependencies.
