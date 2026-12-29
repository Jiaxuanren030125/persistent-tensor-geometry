# Tight windows in Lean

> [Proof group III/TightLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

The core file [TightWindows.lean](../src/III/TightLean/TightWindows.lean) checks the extended pseudometric, the inequalities in both directions, separation on finite grids, the finite quiver reduction, and the exact candidate delays. The two additional files [Scalar.lean](../src/III/TightLean/Scalar.lean) and [Powers.lean](../src/III/TightLean/Powers.lean) prove invariance on all pointwise finite-dimensional diagrams. The examples are [Flags.lean](../src/III/TightLean/Flags.lean), [LocalExample.lean](../src/III/TightLean/LocalExample.lean), [Stairs.lean](../src/III/TightLean/Stairs.lean), and [Third.lean](../src/III/TightLean/Third.lean). The comparison and distances are in `PTG.TightWindows`. The manuscript uses $d_{\mathrm{eq}}$ where the code uses `dW`.

## Scope of the verified statements

Each diagram is an actual functor in elementwise form with linear maps, identity and composition over all grades in $\mathbb R^d$. Fibre dimensions are finite pointwise. The field and its spaces live in a common universe. There is no field cardinality restriction. Each window is an arbitrary ordered pair of grades, with the diagonal included. `Tight` stores a pair of windows, exact alignment in either orientation, and rank equality. It identifies coincident orientations, including at zero. The order increases all four endpoints. `ImageIso` is one family of linear equivalences on the whole tight poset. `Interleaved` uses shifted linear natural transformations and the usual two return equations.

| Result | Lean entry points |
|---|---|
| Full comparison under an interleaving, including both mixed squares | `RoundTrip.factor`, `Interleaved.windows` |
| Composition without assuming composability of witnesses | `Window.Between.mono`, `Ranks.interpolate`, `W.trans` |
| Extended pseudometric, erosion lower bound, interleaving upper bound and variation in both inputs | `dW_self`, `dW_comm`, `dW_triangle`, `dR_le_dW`, `dW_le_dI`, `dW_stable` |
| One-sided inverse for rank at radius $a$ bounded by $s$ | `W.adaptive`, `dI_adaptive` give $d_I\le 2a+(3s+1+(s\bmod 2))d_W$ |
| One-sided uniform dimension bound | `W.interleave`, `dI_le_factor_dW` |
| Injective arrows on both sides, or surjective arrows on both sides | `W.of_injective`, `W.of_surjective`, `dI_le_oddFactor` give $2\lfloor (s-1)/2\rfloor+1$ for $s\ge1$ |
| Exact zero-scale comparison and grid separation | `W_zero_iff`, `W.small_iso`, `dW_zero_iff_iso` |
| Quotient metric | `isoClass_eq_iff`, `isoClass_edist`, `componentMetric` |
| Local inverse when only the first diagram has a grid with minimum per-axis spacing $\gamma$ | `dI_local_three` gives $d_I\le3d_W$ for $d_W<\gamma/4$. `dI_local_five` gives $d_I\le5d_W$ for $d_W<\gamma/2$ |
| Exact threshold and attainment | `W.transfer`, `W_iff_le`, `dW_critical`, `dW_finite_test` |
| Reduction to finite ranks and one finite quiver isomorphism | `Records.quiver_iff`, `Records.test_iff`, `Records.finite_test` |
| Exact scalar tests using finite lists of lower and upper cuts, including unbounded ends | `Records.feasible_iff`, `Records.order_iff`, `Records.edge_iff` |
| Sizes and finite-distance components | `Records.vertex_count`, `Records.rank_record_count`, `Records.critical_count`, `Records.dim_bound`, `Records.finite_iff` |
| Scalar extension over any field extension in the same universe | `Scalar.W_extend_iff`, `Scalar.dW_extend` |
| Simultaneous replication by any positive integer | `Replication.poset_cancel`, `Replication.W_power_iff`, `Replication.dW_power` |
| Sharpness on finite grids of inclusions at every positive rank budget | `Flags.sharp`, with $d_R=d_W=1$ and $d_I=2\lfloor (r-1)/2\rfloor+1$ over every field |
| Sharp local constant for a fixed base diagram | `LocalExample.base_grid`, `LocalExample.erosion_value`, `LocalExample.sharp` give $d_R=d_W=h$ and $d_I=3h$ when $4h<L$, over every field |
| One-sided planar distortion, for all positive odd $r$ | `Stairs.odd_lower` gives exact maxima $r,r+2$ and distances $d_W=1,d_I=2r+3$. `Stairs.rank_one` attains five. |
| Two-sided planar lower bound without a field restriction | `Stairs.two_sided` yields the ratio $2r-3+2(r\bmod 2)$ at budget $r\ge 3$. |
| Strict separation and a necessary third denominator | `Third.grids`, `Third.separation`, `Third.no_half` prove $d_R=1$, $d_W=5/3$, $d_I=2$ on the indicated integral grids over every field. |

A finite grid has left-closed, right-open cells and unbounded tails. Structure maps in a cell may be arbitrary linear isomorphisms. The code does not assume they are literal identities. Two different grids are allowed. On their isomorphism classes the distance is an extended metric, with an ordinary metric on every finite-distance component. Distinct constant modules of different dimensions illustrate why infinite values matter.

## Proof details useful for review

The interpolation proof expands the inner window by the first or second delay according to orientation. In a mixed comparison, the inequalities for the two interpolated endpoints follow from opposite sides. The rank sandwich is applied before restricting the two witnesses.

For local recovery with only one gridded side, use asymmetric windows. On each axis take

$$
 x(p)=\max(\{p\}\cup\{c+2h: c\le p\}),\qquad
 y(p)=\max(\{x(p)\}\cup\{c: c\le x(p)+2h\}).
$$

Here $c$ ranges over the cuts of that axis. With gaps greater than $2h$ the maps from $x-2h$ to $x$ and from $y$ to $y+2h$ stay inside cells. The two rank inequalities force equality for the chosen inner and outer windows. Both endpoint functions are monotone. In general $y\le p+4h$. With gaps greater than $4h$, $y\le p+2h$. The forward map uses the pair at $p$, and the reverse uses the pair at $p+h$.

The critical-delay argument treats each cut with offsets $-1,0,1$. An arrow between orientations contributes one extra unit. Thus the only positive coefficients in the relevant strict comparisons are $1,2,3$. Raising the second projected window by a componentwise maximum realizes a mixed arrow. This canonical comparison plus change of representative suffices for naturality. No global monotone choice of representatives across orientations is assumed. The exact finite positive values lie among positive differences of cuts on the same axis divided by one, two or three. The finite quiver has at most $2n_X^2n_Y^2$ vertices, counting all cells of each grid.

The scalar application identifies the actual extended images with the tensor extensions of the original images by natural linear equivalences. It then invokes `TensorTDA.R3.FieldReflection.poset_reflection` on the entire tight poset. The power application adapts the detector and improvement argument of [thread 03](../src/III/03/FieldReflection.lean) to invertible block matrices. The component repair uses the imported stabilization, partial inverse and gluing lemmas. These arguments require neither grids nor a uniform dimension bound.

The third-denominator example uses the rectangle intervals $[0,4)\oplus[2,5)$ and $[1,6)$, each multiplied by $[0,5)$ on the second axis. The mixed arrow with inner points $(h,h)$ and $(4,2h)$ witnesses failure throughout $1\le h<5/3$. The interleaving lower bound is direct. The first return forces a nonzero image at $(h,h)$. Naturality from $(h,0)$ to both $(h,h)$ and $(4-h,0)$ then contradicts the second return. This avoids an external barcode isometry dependency.

## Limits

The finite reduction is mathematical. It uses classical representatives and proves independence of choices. It does not implement matrix isomorphism, prove a bit-complexity bound for Brooksbank–Luks, or certify an external algorithm. The cyclic-extension distortion construction and the analytic Hölder conversion of the adaptive bound are outside these seven files. The flag lower bound is for the injective case. Priority and external review are outside these checks.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/TightLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 8 source files, including any shared local dependencies.
