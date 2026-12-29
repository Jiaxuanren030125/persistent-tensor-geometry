# Free slices and the diagonal quotient in Lean

> [Proof group III/CubicLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)
>
> The later [cellular development](III-CellularLean.md) supplies the previously missing planar input. The general-dimensional argument remains separate.

The **two-free-coordinate lemma** and the diagonal quotient construction in [Cubic.tex](../../preprints/III/01-Cubic/paper.tex) have machine-checked proofs in this directory. [CubicBound.lean](../src/III/CubicLean/CubicBound.lean) combines them with an explicit **conditional** polynomial estimate. Lean still requires an ordinary resolution with a specified length and cost. The full conjecture and its sharpness remain outside this formalization.

All names below are relative to `TensorTDA.Cubic`. The field is arbitrary. Distinct labels count separately, including when their grades agree.

## What is proved

### A common decomposition on the whole grid

For finite linear orders $I,J$ and subspaces $W_p$ of a common vector space, assume monotonicity and

$$
 W_{i,j'}\cap W_{i',j}=W_{i,j}
 \qquad (i\lessdot i',\ j\lessdot j').
$$

Here $\lessdot$ denotes a cover. In [LocalSquares.lean](../src/III/CubicLean/LocalSquares.lean), `ExactSquares.meet` extends the condition from adjacent squares to all rectangles. The theorem `two_free_coordinates` produces one family $X_q$ with

$$
 W_p=\bigoplus_{q\le p}X_q,\qquad
 \sum_q\dim X_q=\dim W_\top.
$$

The count assumes finite ambient dimension. The splitting itself works without it. Empty predecessor sums are zero.

[GridSplit.lean](../src/III/CubicLean/GridSplit.lean) proves global independence of **every** choice of local complements. At $p$ let $D$ be the sum of all strict predecessors and $A$ the sum of every entry in earlier rows, including later columns. Those rows are directed, so $A\cap W_p\subseteq D$ follows by taking the meet with a single earlier entry. The modular law gives $(D+A)\cap W_p=D$. Every earlier term in lexicographic order belongs to $D+A$. Removing the lexicographic maximum of a finite set proves independence against the sum of all other pieces. Well-founded induction gives generation. `split_flags` handles the intersections of two unrelated increasing flags.

[GridFree.lean](../src/III/CubicLean/GridFree.lean) constructs the actual linear equivalences `Splitting.realize` by addition of components. `Splitting.extend` is the inclusion of the old summands into the larger direct sum. `Splitting.natural` checks the commuting square for every comparison. `Splitting.multiplicity`, `rectangle_count` and `total_count` give the local, rectangular and full-grid counts.

[Coordinates.lean](../src/III/CubicLean/Coordinates.lean) uses the standard basis of $k^G$, with $U_a$ spanned by all generator labels born by $a$. The statements `active_inf`, `cut_inf`, `split_slice` and `coordinate_count` apply to $V\cap U_a$, including restrictions by meet-preserving maps. In particular the full two-coordinate count is $\dim V$. The general frozen-slice count is the dimension of its own top fibre, at most $\#G$.

### From an intersection resolution to hooks

A `Presentation` consists of nested monotone families $D_p\subseteq U_p$ in a common ambient space. The module is the actual quotient $U_p/D_p$. In the manuscript $D_p=V_p$. The lifted diagram is $L(a,b)=D_b\cap U_a$. For $a\le b$ there is a natural short exact sequence

$$
 0\longrightarrow D_a\longrightarrow L(a,b)
 \longrightarrow \ker(M_a\to M_b)\longrightarrow 0.
$$

[KernelLift.lean](../src/III/CubicLean/KernelLift.lean) proves this and both naturality squares. [KernelGrid.lean](../src/III/CubicLean/KernelGrid.lean) constructs natural free covers after clamping the source, with kernel given by the old source relations. `Presentation.planar_count` counts exactly $\dim D_b$ generators in this cover.

The main conversion is `FiniteSource.Resolution.transfer` in [FiniteSource.lean](../src/III/CubicLean/FiniteSource.lean). Let $Q$ be a lattice with a terminal zero fibre, $m$ its chosen greatest finite grade, and $s_i\le m$ every generator grade. The input is an ordinary exact augmented complex of labelled principal sums on ${\downarrow}m\times Q$ resolving $L$, with the first endpoint of every label at most $m$. The input specifies actual linear maps, naturality, surjectivity at the augmentation and exactness in every degree. Extension by $x\mapsto x\wedge m$ preserves all these data. The output is a `HookResolution` on $Q$ with the same labels, pointwise exactness, surjectivity on structure-map kernels at the augmentation and rank additivity on every syzygy. Any finite set of degrees has at most as many surviving hook labels as input principals there.

| Proof stage | Lean entry points |
|---|---|
| Restrict the full product to comparable pairs | [ProductInput.lean](../src/III/CubicLean/ProductInput.lean), `ProductResolution.restrict` |
| Identify quotient by the diagonal with the kernel diagram | [WindowQuotient.lean](../src/III/CubicLean/WindowQuotient.lean), `Presentation.kernelEquiv_natural` |
| Principal at $(u,v)$ produces the hook at $(u,u\vee v)$, zero when $v\le u$ | [Hooks.lean](../src/III/CubicLean/Hooks.lean), `Hooks.principal_eq`, `diagonal_eq`, `basis_survives`, `basis_dies`, `kernel_count` |
| Maps out of hook sums and lifting under surjectivity on kernels | [HookProjective.lean](../src/III/CubicLean/HookProjective.lean), `Hooks.homEquiv`, `Hooks.projective` |
| Quotient differentials and correct cycles by diagonal preimages | [Diagonal.lean](../src/III/CubicLean/Diagonal.lean), [DiagonalExact.lean](../src/III/CubicLean/DiagonalExact.lean), `LiftMap.quotient_exact_of_lifts` |
| Recover the maps on the original grades from the terminal windows | [WindowMaps.lean](../src/III/CubicLean/WindowMaps.lean), `WindowMap.atGrade_kernel`, `lift_kernel` |
| Equivalence of the kernel lifting criterion and rank additivity | [RankExact.lean](../src/III/CubicLean/RankExact.lean), `rank_add_iff_lift`, `WindowMap.rank_exact` |
| Surjectivity and rank additivity at the last term | [Endpoint.lean](../src/III/CubicLean/Endpoint.lean), `WindowMap.recover_lifts`, `rank_terminal` |
| All degrees when the target already is the kernel diagram | [Resolution.lean](../src/III/CubicLean/Resolution.lean), `RestrictedResolution.convert` |
| All degrees when the target is the unquotiented $L$ | [ProductResolution.lean](../src/III/CubicLean/ProductResolution.lean), `IntersectionResolution.convert` |

### Conditional size estimate

[SliceCost.lean](../src/III/CubicLean/SliceCost.lean) and [CubicBound.lean](../src/III/CubicLean/CubicBound.lean) give `finite_source_growth`. For two free coordinates, let $S$ index the remaining source coordinates and $Y$ index the targets. The theorem assumes $|S|\le N^{d-2}$, $|Y|\le N^d+1$, costs $c_z\le 2^{2d-2}$, $d\ge2$, $g=\#G\le B$, $N\le B$, and $B>0$. Each source slice preserves meets. The unproved gluing input is exposed as three arguments.

- `R` is the ordinary resolution of $L$ on the product with finite sources.
- `hstop` requires empty label sets above degree $2d-2$.
- `hcost` bounds its total labels by $\sum_{z\in S\times Y}c_z\dim L_z(\top)$.

From these inputs Lean constructs the free splittings and a rank-exact hook resolution. For **any** finite set of degrees, its count including multiplicities satisfies

$$
 \#\text{surviving labels}
 \le 2^{2d-2}gN^{d-2}(N^d+1)
 \le 2^{2d-1} B^{2d-1}.
$$

For $d=2$ this gives $4g(N^2+1)\le8B^3$. The theorem quantifies the sizes of the supplied grades and slice indexing sets explicitly. It does not derive these cardinality assumptions from a real-graded presentation.

### A separate lower certificate in degree zero

[Births.lean](../src/III/CubicLean/Births.lean) and [BirthBudget.lean](../src/III/CubicLean/BirthBudget.lean) show that for any finite list of distinct windows the sum of the kernel dimensions modulo the images of all earlier windows is bounded by the number of nonzero labels in degree zero. This holds for any natural map out of a hook sum surjective on all kernels. `Morphism.forced_multiplicity` gives the bound at an individual pair with exact effective endpoints. `HookResolution.exposed_lower` covers pairs with no source relations, nonzero lifted intersection and every nonzero vector requiring both endpoints.

[GoodPairs.lean](../src/III/CubicLean/GoodPairs.lean) applies this test to a presentation with injective relation matrix and all generators preceding all relations. Excess active dimension gives a nonzero intersection. Boundary coordinates on each axis in both generator vectors and relation coefficients ensure that each endpoint is necessary. [FullMinors.lean](../src/III/CubicLean/FullMinors.lean) proves this boundary condition under the stated square-submatrix injectivity hypothesis and active counts summing to $g+1$. These are alternative sufficient criteria for degree zero. They do not supply matrices or prove the polynomial-flag construction in the current manuscript.

## Relation to the planar proof

This group supplies the splitting and quotient steps. The finite-source bound takes a resolution budget as a hypothesis. The later [cellular argument](III-CellularLean.md) supplies this input in the plane and handles extension to the real grid and minimal covers. General sharpness and the exact extremal formula remain paper arguments. See [the published question](https://arxiv.org/pdf/2208.00300v3#page=24).

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/CubicLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 24 source files, including any shared local dependencies.
