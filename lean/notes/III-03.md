# Field reflection and q-tame switch elimination

> [Proof group III/03](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

[Main proof](../src/III/03/FieldReflection.lean) · [R2 application](../src/III/03/FieldGapApplication.lean) · [Log](../../evidence/lean/III/03/FieldReflection.log)

Let $k\to K$ be any extension of fields. For q-tame $k$-diagrams $X,Y$ on a real product with diagonal shifts, Lean proves

$$
  \inf_{\text{finite walks }X\leadsto Y}
     \sum_{\text{paid edges }U\to V} d_I^k(U,V)
   = d_I^k(X,Y).
$$

A free edge is an isomorphism $K\otimes_k U\simeq K\otimes_k V$. Intermediate diagrams can have arbitrary dimensions and deaths. Both sides take values in $[0,\infty]$. Every walk uses a fixed universe of fibre spaces. Only the two endpoints must be q-tame, meaning that an arrow increasing every coordinate strictly has finite rank.

This closes the algebraic part of the q-tame comparison in R2. It also proves reflection of isomorphisms for all pointwise finite-dimensional quiver representations. The geometric specialization has explicit inputs below. In particular, ordinary interleaving distance over $K$ may still decrease.

## Checked statements

All names in the first table are relative to `TensorTDA.R3.FieldReflection`. The main file imports only mathlib. The entries refer to R2 [Windows](../../preprints/II/04-Windows/paper.tex) and [Universality](../../preprints/II/03-Universality/paper.tex). The main proof assumes no manuscript results.

| R2 location | Lean entry point | Scope |
| --- | --- | --- |
| Windows, `lem:reflect`, lines 150–157. Universality, `lem:form`, lines 110–117 | `System.finite_descent`, `Diagram.reflect`, `poset_reflection` | Finite descent and arbitrary small quivers or preorders. No uniform dimension bound, cardinality restriction on the field, or bound on the extension degree. |
| Universality, `lem:observed`, lines 143–154 | `Diagram.finite_rank_gluing`, `Diagram.observed_switch` | One family of mutually inverse image maps on any collection of finite-rank arrows. Every finite selection is realized by one pair of actual natural transformations. A single pair in the two algebraic double duals induces every selected component. |
| Coherence of image maps | `Persistence.coherent_switch` | Rectangles commute and consecutive selected intervals have both return identities. Only source-side ranks need be supplied. |
| Universality, `lem:switch`, lines 156–172 | `Paths.Path.eliminate`, `Paths.Path.eliminate_qtame` | A finite path of actual interleavings and switches of total delay $d$ gives delay $d$ for pointwise finite endpoints and every $e>d$ for q-tame endpoints. |
| Universality, `prop:quotient` and `thm:qtame`, lines 103–108 and 174–184 | `Paths.quotient_eq_feasible`, `Paths.qtame_quotient`, `Paths.qtame_form_independence` | Paid edges may cost unattained infima. The value is independent of the endpoint forms. Finiteness transfers to alternative forms. |
| Extremal interpretation | `Paths.algebraic_envelope`, `Paths.sublevel_stability`, `Paths.sublevel_envelope` | Competing extended pseudometrics are defined on **all** extension-field isomorphism classes. The algebraic equality is unconditional. The sublevel theorem uses the stated sample and lift data. |

## Proof route

### Descent over finite and infinite fields

For one observation write $H,J$ for the two spaces of available components. They are closed under alternating triple compositions. The witness is an isomorphism $\Phi$ of tensor extensions whose coefficient contractions, and those of its inverse, lie in $H,J$. For an actual switch, the contraction uses $x\mapsto 1\otimes x$ followed by the switch and a $k$-linear functional on $K$. Naturality survives. The proof checks this also for maps on arrow images.

Maximize the fixed subspace of $gf$ under any already prescribed inverse components. A polynomial in $gf$ produces a partial inverse pair with $fgf=f$ and $gfg=g$. An extra scalar coordinate in the generated algebra forces the polynomial multiplier to take value one at one, preserving previous assignments.

Write $e=1-gf$ and $d=1-fg$. The key step `detect` shows that if $ex\ne0$, some $a\in H,b\in J$ satisfy $ebdax\ne0$. Otherwise, after scalar extension, put

$$
 S=\Phi g_K,\quad T=f_K\Phi^{-1},\quad E=e_K\Phi^{-1},\quad
 U=(Hx)_K,\quad N=\{y:\ \forall b\in J,\ e b y=0\}_K .
$$

Then $SU\subset U$, $TN\subset N$, $EN=ES=0$, and $(1-TS)U\subset N$. Hence $ET^mS^m y=Ey$ on $U$. Stabilization of $S^mU$ forces $EU=0$, contradicting evaluation at $\Phi(1\otimes x)$.

Choose a minimal nonzero space $eJy$ and a nonzero $x$ in it. The preceding step gives a nonzero $eJdax\subseteq eJy$. Equality supplies a single $b$ with $ebdax=x$. Replacing $f,g$ by $f+dae,g+ebd$ strictly enlarges the fixed subspace. Maximality forces $gf=1$. The tensor isomorphism gives equal finite dimensions, hence $fg=1$ too.

For gluing, take a maximal partial assignment of component pairs that is realizable on every finite subset. At an unassigned observation, the possible values subject to each finite set of old constraints form a nonempty affine image. Choose one with minimal direction subspace. Passing to unions shows that it is contained in every other such image. The repair lemma supplies an inverse pair there without changing the imposed values. This extends the assignment. On a quiver, realizing the two ends of each arrow simultaneously gives naturality. This proof uses neither Krull–Schmidt cancellation nor an assumed Noether–Deuring theorem.

### Paths through arbitrary objects

The key strengthening is `Paths.Mixed`. For $p+d\le q\le r$ and $r+d\le s$, if $Y[q,r]$ has finite rank, then on a common tail of finite observation sets **independent** reverse and forward indices $i,j$ satisfy

$$
  g_i[r,s]\,Y[q,r]\,f_j[p,q]=X[p,s].
$$

Here $f_j[p,q]$ means the comparison at $p$ followed by transport from $p+d$ to $q$. The common tail can depend on the four grades and is uniform in the input vector. The opposite identity is required too. Gluing supplies this for a switch. In concatenation the inner return factors through the given finite-rank arrow, so the next intervening arrow has finite rank. The two finite requirements are combined by union.

A linear functional on scalar nets extends eventual constant values. For endpoint delay $e\ge d$, it suffices that the images of both endpoint arrows $[p+d,p+e]$ be finite dimensional for every $p$. The limits lie in these images. Taking the two limits separately preserves the mixed returns. There is no assumption that the functional preserves products or that arbitrary double-dual evaluations commute. Taking infima in the extended nonnegative reals completes the equality.

## Geometric inputs and boundary

`Paths.Sample` contains two functions on a common space, two functors on subset inclusions, and a natural tensor base-change isomorphism on all subsets. The cost is the supremum over points and coordinates of absolute differences. `Paths.sublevel_stability` proves the bound from the two sublevel inclusions, including infinite cost.

`Paths.GeometricLift S` requires every actual base-field interleaving, in the fixed universe and at its specified delay, to have a sample in $S$ with the two prescribed extended classes and no larger cost. `Paths.sublevel_envelope` proves the result for any such family. The lower-bound competitor chooses one base form per represented class, assigning an arbitrary default form outside the image.

For positive-degree singular homology over a prime base field, the remaining inputs are the actual inclusion functors, natural coefficient change on homology and the geometric lift for the chosen degree and spaces. R2 Universality identifies these with equation `eq:flat` and Lesnick, Proposition 5.8. Their topological constructions have not been formalized here. The same interface permits a family testing all degrees if the family contains the required lifts. The result makes no claim of an unconditional positive-degree topological formalization or a degree-zero lift.

## Concrete R2 check

`r2/FieldGapApplication.lean` imports `FieldReflection` and the unmodified [FieldGap](../src/II/FieldGap.lean). The application uses a base field and labels in Lean's `Type 0` and allows the extension field in any universe. It reindexes real pairs by two Boolean coordinates, proves equivalence of feasible delays in both directions, and uses `ScalarExtension.tensorIso_natural` to identify the actual extended classes. Its tests use the class pairs of all base-field interleavings with their delays.

| Application theorem | Conditions | Algebraic envelope | Ordinary $d_I^K$ |
| --- | --- | --- | --- |
| `binary_gap` | $k=\mathbf F_2$, a $k$-algebra field $K$ containing an element different from zero and one | 3 | 1 |
| `primitive_gap` | R2 `HasIntegerSlopes k` and a nonsurjective $k\to K$ | 3 | 1 |
| `rational_gap` | Every proper extension of $\mathbb Q$ | 3 | 1 |

The application uses R2 `binary_separation.three`, `seven_feasible`, `seven_extension_tensor`, `primitive_least`, `universal_tensor_gap`, `rational_slopes` and the corresponding monotonicity and pointwise finiteness theorems. `primitive_geometric_gap` transfers the last construction to a supplied sublevel family satisfying `GeometricLift`.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/03
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 3 source files, including any shared local dependencies.
