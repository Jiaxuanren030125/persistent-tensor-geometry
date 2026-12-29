# An exact field-extension gap for real bipersistence

> [Proof group II](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

**Formal companion.** [FieldGap.lean](../src/II/FieldGap.lean) is a standalone Lean module in `TensorTDA.R2.FieldGap`. The finite example uses seven anchors and an ambient vector space of dimension five. A second, pointwise finite-dimensional example uses the same list of primitive integer pairs in every characteristic.

## Main conclusions

Write $d$ for the infimum of the feasible nonnegative diagonal shifts. The infima below are attained. Each short interleaving consists of two natural families of linear maps satisfying both return identities at **every real grade**.

| Result | Hypotheses and conclusion | Lean entry points |
|---|---|---|
| Seven anchors | $d=3$ over $\mathbf F_2$ and $d=1$ over every field with more than two elements. The change from $\mathbf F_2$ to a proper extension preserves the measured ranks of each endpoint. | `seven_feasible`, `seven_distance`, `seven_dim`, `binary_profile_gap` |
| Finite base | One finitely presented pair over a finite field $k$ has $d_k=3$ and $d_K=1$ after every proper extension $K/k$. | `finite_gap_tensor`, `model_presentation` |
| Countable base | One pointwise finite-dimensional pair over each countable field has the same gap for every proper extension. | `countable_gap_tensor`, `local_pfd` |
| Uniform integer directions | A fixed countable list and placement give $d=3$ precisely over prime fields and $d=1$ over nonprime fields. Both endpoints have the asserted tensor base changes. | `primitive_charP`, `primitive_charZero`, `universal_profile_gap` |
| Observation obstruction | Over $\mathbf Q$ the global distance is three, yet every upper set bounded below in the second coordinate admits shift one after extension by zero. | `rational_obstruction`, `cut_exact` |
| Same-field comparison | Two sources with all generalized ranks and all Koszul square dimensions equal have distances three and one to a common reference and distance two to each other. | `binary_separation`, `finite_separation`, `countable_separation`, `Separation.distances` |
| Metric on sources | For the finite construction, the distance between two sources is zero exactly for labelled projective equivalence and two otherwise. Fixing three labelled directions produces an equilateral family indexed by $K^m$. | `cross_distance`, `calibrated_equivalence`, `equilateral` |

A field extending the binary field has characteristic two. The same seven formulas can also be evaluated in other characteristics. Those evaluations give a cross-characteristic comparison of formulas.

## 1. Geometry and interleaving classification

Let $I$ be a finite nonempty index set and let $u_i\in K^2$. In
$V=K^2\oplus K^I$ write $f_i$ for the private coordinate vectors. For $m=|I|$ assign the $1+2m$ labels distinct indices $j=0,\ldots,2m$ and anchors

$$
a_j=(4j,4(2m-j)).
$$

At $p\in\mathbf R^2$, the active anchors are those below $p$ in the product order. Both diagrams are zero when there is no active anchor and equal to $V$ when there are at least two. On a single arm put $t=\min_\ell(p_\ell-a_{j,\ell})$. Both diagrams equal $V$ at $t\ge3$. The values for $0\le t<3$ are as follows.

| Arm | $M(u)$ | $N$ |
|---|---|---|
| Central marker | $K^2$ | $K^2$ |
| Private marker $i$ | $K f_i$ | $K f_i$ |
| Test $i$ | $K(u_i+f_i)$ until time two, then $V$ | Zero until time one, then $\{(x,y,z):x=z_i\}$ |

All structure maps are inclusions. The code uses `false` for $M$ and `true` for $N$. The theorem `target_independent` confirms that $N$ is independent of the choices $u_i$.

For $1\le s<3$, `classification` gives a bijection

$$
\operatorname{Int}_s(M(u),N)
\;\simeq\;
\{A\in\mathrm{GL}_2(K): (Au_i)_1\ne0 \text{ for every }i\}.
$$

In the finite case, naturality against a common upper bound extends a comparison to its terminal matrix. The return equations make the two matrices inverses. The markers force the forward matrix to be $\operatorname{diag}(A,(c_i)_i)$. Incidence at test $i$ forces $c_i=(Au_i)_1$. Conversely these scalars give the forward matrix and its inverse. The reverse inclusion at a test uses the time-one start of the target wall and the time-two start of the full source. A nonzero test vector rules out $s<1$. At $s\ge3$ the identity always works. Theorems `feasible_iff` and `least_shift` give the exact feasible set and its least element.

In the seven-arm example $u_i=(1,0),(0,1),(1,1)$. The first row $(a,b)$ must have $a,b,a+b\ne0$. Over $\mathbf F_2$ this is impossible. Over a larger field choose $t\notin\{0,1\}$ and use $(x,y)\mapsto(y-tx,x)$.

## 2. Missing slopes and exact counts

For $f:J\to K$, use the direction at infinity $(0,1)$ and the directions $(1,f(j))$. The theorem `avoid_iff` says precisely that a short interleaving exists if $f$ misses a field element. Every admissible plane matrix has unique coordinates

$$
 A(x,y)=\bigl(b(y-tx),\,vx+d(y-tx)\bigr),
 \quad t\notin f(J),\quad b,v\in K^\times,\quad d\in K.
$$

This is a bijection of actual interleavings with the parameter space (`lineClassification`). For injective $f$ over a finite field of order $q$, `count` gives

$$
 \#\operatorname{Int}_s=(q-|J|)(q-1)^2q,\qquad 1\le s<3.
$$

Taking $J=k$ and the inclusion $k\hookrightarrow K$ gives the finite-base result. The signs and multiplicities also hold in characteristic two.

## 3. The countable model and exact scalar extension

Choose an injection $n:I\hookrightarrow\mathbf N$. Put the central marker at index zero, and the marker and gate for $i$ at indices $1+2n(i)$ and $2+2n(i)$, with anchor $(4j,-4j)$. Intersect every plane value with the prefix space

$$
 \{(x,y,z):z_i=0\ \text{if}\ p_1<4(1+2n(i))\}.
$$

The ambient product is a convenient way of writing vectors. Only finitely many private coordinates can occur in a given fibre. For infinite $I$, fibre dimensions can grow without bound, and there is no common full fibre.

The proof of `localClassification` compares occurrences of a vector or a sum at the coordinatewise join of the relevant grades (`coincide`, `coincide_add`). The two core actions are inverse by the return equations. The private markers and tests recover all the private scalars. A finite-support expansion in each individual fibre identifies every forward component with the restriction of the block map. The return component is unique. This proves the same classification without a terminal fibre.

**Actual base change.** Given $k\hookrightarrow K$, the map $X_p\to Y_p$ is coordinatewise extension. The theorem `base_of_returns` proves the universal property `IsBaseChange` for the relevant fibres. Each $k$-linear functional $K\to k$, applied coordinatewise, sends $Y_p$ back into $X_p$. A basis of $K$ over $k$ gives a finite expansion of each vector because the active coordinates are finite. This proves uniqueness of the lifted linear map. Existence follows by extending from a finite coordinate subspace using a linear left inverse. The resulting $K$-linear equivalences

$$
 K\otimes_k X_p \simeq Y_p
$$

commute with all structure maps by `ScalarExtension.tensorIso_natural`. No commutation of tensor product with an unrestricted infinite product is assumed.

**One list for all characteristics.** Use every coprime pair of integers $(a,b)$, reducing the entries in the chosen field. Bézout's identity ensures the resulting vector is nonzero. The pair $(0,1)$ supplies the vertical test. A field has every slope represented exactly when its prime subfield maps onto it. Rational slopes use a reduced numerator and denominator. In characteristic $p$, use representatives $(1,j)$ for residues $j$. Conversely a represented slope is a ratio of images of integers with nonzero denominator. This proves `primitive_charZero` and `primitive_charP`. The parameter `array` is a fixed, noncomputably chosen injection of the same countable index set into the natural numbers.

## 4. A local-to-global obstruction

Let $S$ be an upper set in the product order, with $p_2\ge r$ for every $p\in S$. Keep the module on $S$ and extend by zero elsewhere. A gate $i$ can appear on its own inside $S$ only if

$$
 4(1+2n(i)) \le -r.
$$

Indeed the paired marker is strictly to the left of the gate. If its second coordinate were also below the grade, there would be two active anchors. There are finitely many possible indices. Over an infinite field one can avoid their slopes, so the two cut diagrams admit shift one. If $S$ contains any gate anchor, that shift is least. The global rational pair nevertheless requires shift three.

Theorem `countable_obstruction` gives the analogous example over every countably infinite field using all slopes of that field. In particular, every fixed finite set of observations lies inside some such upper set. The witnesses on different upper sets need not be compatible. The result concerns this specified truncation by upper sets.

**Direct topological consequence.** Set $S_n=\{p:p_2\ge -n\}$ for integers $n\ge0$. At each fixed grade the two cut diagrams eventually equal the original ones. The same is true on any finite set of grades, including all arrows among them. For all sufficiently large $n$, the vertical gate belongs to $S_n$, hence the cut distance is exactly one. The limiting pair has distance three. On this fixed ambient space the interleaving distance therefore fails lower semicontinuity for the product topology with discrete values at individual grades. This statement about pointwise convergence is compatible with stability in the interleaving metric.

## 5. Finite presentations

For a finite list, use the four offsets $0,1,2,3$ of every anchor and the joins of all pairs of anchors. Every nonzero fibre is already attained at an earlier grade in this finite family (`model_cover`). Write the family as $a_j$. Give $M(a_j)$ as a generator space at $a_j$. At $a_i\vee a_j$, impose the differences of the two inclusions of $M(a_i)\cap M(a_j)$ into the corresponding summands. At every grade $p$, the evaluation map sends the active generator space $G_p$ onto $M(p)$, and

$$
 G_p\cap\ker(\mathrm{eval})=R_p
$$

for the active relation space $R_p$. These are `generated_image` and `generated_kernel`. Reduction to any earlier summand attaining the fibre proves the kernel identity. Both families are nested, and one fixed evaluation map works at all grades. Choosing bases gives an ordinary finite presentation. Minimality is not asserted.

## 6. What generalized ranks and square homology miss

The concrete limit consists of compatible sections. The colimit is the direct sum modulo the comparable-pair relations. On any nonempty zigzag-connected set of grades, the map from the limit to the colimit is injective and its rank is the dimension of the intersection of the fibres (`generalizedRank_eq`).

Vary the nonzero directions $u_i$ with the placement fixed. If an intersection involves a test line, the intersection lies in that line. Its generator cannot lie in the central marker, a private marker, or a different test line. The private coordinate controls membership in the prefix space. Thus its membership in every fibre is independent of the chosen nonzero directions. Without a test line all relevant fibres already agree. This proves agreement of all generalized ranks and of the ordinary ranks. The two-variable Koszul differentials also give, for every square with lower corner $T$, middle fibres $Y,Z$, and upper corner $X$,

$$
 (\beta_0,\beta_1,\beta_2)=
 \left(\dim X+\dim(Y\cap Z)-\dim Y-\dim Z,\
       \dim(Y\cap Z)-\dim T,\ 0\right).
$$

The code computes the dimensions of the three homology groups directly. Both square and rank comparisons are packaged by `SameProfile`. For scalar extension, `BaseProfile` additionally certifies the tensor-product equivalences. Even for an infinite nonempty intersection, one chosen grade bounds its support, which suffices for `common_base_dim`.

For the seven-arm source $M$, replace all three directions by $(0,1)$ to obtain $W$, and keep the common $N$. The distances are

| Coefficients | $d(M,N)$ | $d(W,N)$ | $d(M,W)$ |
|---|---:|---:|---:|
| $\mathbf F_2$ | 3 | 1 | 2 |
| Any proper extension | 1 | 1 | 2 |

Here $M$ and $W$ have identical generalized ranks and square homology dimensions over each field. Every endpoint also preserves those dimensions under extension. The first row is `binary_separation`. The second follows from `seven_triangle`, `seven_small` and `target_independent`. The sharp difference of distances to $N$ in the first row equals $d(M,W)$.

More generally, any interleaving of two sources at shift $s<2$ forces $A u_i=c_i v_i$ for some $A\in\mathrm{GL}_2(K)$ and nonzero scalars $c_i$. Conversely that condition gives a shift-zero isomorphism. At shift two the identity always works. Fix the first three directions as in the seven-arm example and append the directions $(1,t_j)$. Fixing the three labelled projective points forces the matrix $A$ to be scalar. Hence distinct vectors $t\in K^m$ give distance two with the same profile. With $m=1$ over $\mathbf R$, this yields a continuum of pairwise separated, finitely presented modules in ambient dimension six. This last specialization is a direct consequence of `equilateral`.

## 7. Independent finite checks and a failed simplification

Enumeration code and recorded output provide separate computational evidence. For each field the script enumerates all invertible two-by-two matrices, every subset of affine slopes, and all marker-preserving automorphisms in the seven-arm test. The private scalars are enumerated independently of the wall equations. For each field it also checks all 128 subsets of the seven proper initial spaces for the two sources.

| $q$ | Marker-preserving automorphisms | Surviving short interleavings |
|---:|---:|---:|
| 2 | 6 | 0 |
| 3 | 384 | 12 |
| 4 | 4,860 | 72 |
| 5 | 30,720 | 240 |
| 7 | 435,456 | 1,260 |
| 8 | 1,210,104 | 2,352 |

Dropping the third fixed direction in the equilateral family fails over fields with more than two elements. For example, over $\mathbf F_3$ the diagonal matrix $\operatorname{diag}(1,2)$ fixes the first two coordinate lines and sends $(1,1)$ to $(1,2)$. This gives distinct parameters at distance zero by `cross_distance`. More generally, a diagonal rescaling carries any nonzero slope to any other nonzero slope in the one-variable family with only two fixed directions.

## 8. Stability and the optimal prediction error

For fixed reference $N$, let $R_N(X)=d(X,N)$ on inputs at finite interleaving distance from $N$. This is the ordinary distance to a reference. Its stability is a standard consequence of the triangle inequality, proved here directly on the inclusion diagrams. If $X,Y$ admit shift $s$, then

$$
 |R_N(X)-R_N(Y)|\le s.
$$

The Lean proof `radius_stability` uses infima without requiring optimal interleavings. It assumes a nonempty feasible set for $Y,N$ and obtains a nonempty feasible set for $X,N$ by composition. Shift zero gives isomorphism invariance (`radius_iso`). The examples in `Separation` attain equality (`Separation.sharp`). If $M,W$ move to $X,Y$ by shifts $s,t$, respectively, then

$$
 R_N(X)-R_N(Y)\ge 2-s-t
$$

by `Separation.robust`. Hence the difference remains positive for $s+t<2$. The stability statements quantify over inclusion diagrams in a common ambient space. They make no assertion that rank equality itself persists after perturbation.

A predictor $P$ of $R_N$ which takes equal values on sources with `SameProfile` must satisfy

$$
 \max\{|P(M)-R_N(M)|,\ |P(W)-R_N(W)|\}\ge1.
$$

The constant prediction two attains this worst-case error on the two inputs (`Separation.profile_error` and `Separation.error_attained`). This bound rules out exact recovery using the specified ranks and square homology dimensions alone.

**Direct multiplicative consequence.** A common value $p$ approximating both distances within a two-sided factor $C\ge1$ must satisfy $3/C\le p\le C$. Hence $C\ge\sqrt{3}$, attained by $p=\sqrt{3}$. For a one-sided estimate $R_N\le P\le C R_N$ the corresponding sharp factor on these two sources is three.

## 9. Proof status and limits

* **Adapted arguments.** The anchor geometry, terminal reduction, limit and colimit constructions, and Koszul computations use the earlier [R1 Lean file](../src/I/ShortInverse.lean). The family of primitive directions agrees with the monic construction discussed in the R2 universality audit. No earlier project module is required for recompilation.
* **Independent formal derivations.** The Lean file checks the field obstruction, exact real-shift feasibility and cardinality, countable support, maps induced by tensor extension, compatibility with all real structure arrows, bounded-below observations, finite presentations, the metric on the sources and the profile comparisons.
* **Direct consequences.** The specialization to a continuum over the reals, the affine rescaling counterexample with two fixed points and the restriction of the square calculation to lattice Betti numbers use the indicated formulas. No classification of arbitrary persistence modules is needed.
* **Computational evidence.** The small-field enumerations are independent finite checks of the matrix and incidence calculations. They do not enumerate a continuum of real grades.
* **Outside the formal proof.** Homological realizations, a stable envelope on all persistence modules, a solution to any named conjecture, and literature priority require separate arguments. This file establishes a concrete algebraic obstruction and its metric consequences. The countable construction has pointwise finite-dimensional fibres with no uniform bound. The formal scalar-extension result is between fields. A diagram over the integers with all integral flatness and realization properties has not been formalized here.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py II
~~~

This note concerns one file of the Volume II group. The command checks the six files together in the published order. See the [formalization guide](../SCOPES.md) for the boundary of each argument.
