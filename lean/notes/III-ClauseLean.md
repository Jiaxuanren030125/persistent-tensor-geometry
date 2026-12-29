# Exact clause masks and signed inverse matrices

> [Proof group III/ClauseLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

29 December 2026. The Lean namespace is `PTG.Clause`.

## Result

[ClauseInverse.lean](../src/III/ClauseLean/ClauseInverse.lean) proves `inversePair_iff` over every field $K$. For the two prescribed masks there are matrices $A,B$ with **both** $AB=I$ and $BA=I$ exactly when the clause incidence is satisfiable.

The result holds for every finite variable set $V$, every finite linearly ordered set $C$ of clauses and every incidence relation $F\subseteq C\times(V\times\{\mathtt{false},\mathtt{true}\})$. A sign is true when it equals the assigned Boolean value of its variable. Empty clauses, absent signs, repeated clauses, tautologies, the empty formula and empty variable sets are allowed. Multiple occurrences of one sign in a clause have the same incidence.

The following refinements are also proved.

| Result | Lean declaration |
|---|---|
| The rectangular problem with $AB=I$ is already equivalent to satisfiability. | [`rectangular_iff`](../src/III/ClauseLean/ClauseInverse.lean) |
| Any given rectangular right inverse over a field extends to a square pair with every old entry on both sides unchanged. | [`complete_inverse` and `padding_iff`](../src/III/ClauseLean/ClauseCompletion.lean) |
| The same yes instances occur over every nontrivial commutative ring, including rings with zero divisors. | [`commRing_iff`](../src/III/ClauseLean/ClauseIntegral.lean) |
| There is a **single integral pair** with $A$ signed and $B$ binary. It specializes to a solution over every unital ring. | [`Ternary.simultaneous_binary_iff`](../src/III/ClauseLean/ClauseBinary.lean) |
| For contiguous incidence, one may instead take $A$ binary and $B$ signed. Both orientations are available, generally with different pairs. | [`Intervals.simultaneous_forward_iff` and `Intervals.inverse_orientation_iff`](../src/III/ClauseLean/ClauseOriented.lean) |
| Allowing at most two arbitrary values per matrix, independently on the two sides, works exactly for satisfiable instances with $1+1=0$ over a nontrivial commutative ring. | [`Ternary.two_values_iff`](../src/III/ClauseLean/ClauseValues.lean) |

Here signed means entries in $\{0,1,-1\}$, and binary means entries in $\{0,1\}$. Over a field of characteristic different from two, the two-value obstruction makes the $(3,2)$ bound optimal when the reverse matrix is required to be binary. For contiguous incidence the analogous $(2,3)$ bound is optimal as well. In characteristic two the signed and binary alphabets coincide.

## Exact interface

[ClauseMasks.lean](../src/III/ClauseLean/ClauseMasks.lean) gives the two explicit inductive index sets and masks. Each predicate is applied to the outer index $y$ first and the inner index $x$ second. The entries are $A_{yx}$ and $B_{xy}$. An allowed entry may vanish. The theorem's field interface unfolds to


$$
 \exists A\in K^{Y\times X},\ B\in K^{X\times Y},\quad
 AB=I_Y,\quad BA=I_X,\quad
 A_{yx}\ne0\Rightarrow L(y,x),\quad B_{xy}\ne0\Rightarrow U(y,x)
$$

with both entry conditions quantified over every $y,x$.

Write $a_u$ for the slot of the signed literal $u$, $b_i$ for the middle slot of variable $i$, and $r_c,s_c$ for the pre- and post-slots of clause $c$. The special slots are $e,f,d$. The old outer labels are $0,\star$, one label per signed literal and one per clause. Let $\mathcal A$ denote the literal slots, $\mathcal B$ the middle slots and $\mathcal A_c$ the literal slots occurring in clause $c$.

| Outer label | Allowed row of $A$ | Allowed column of $B$ |
|---|---|---|
| $0$ | $e,d,\mathcal A$ | $e,f$ |
| $\star$ | $e,f$ | $e,d,\mathcal B,\{s_i\}$ |
| $u=(i,\sigma)$ | All | $a_u,b_i$ |
| $C_c$ | $d,r_c,s_c$ | $d,f,\mathcal B,\mathcal A_c,\{r_i\mid i>c\},\{s_i\mid i<c\}$ |
| Each new label | All | All |

With $n=|V|,m=|C|$, [ClauseCounts.lean](../src/III/ClauseLean/ClauseCounts.lean) checks $|X|=|Y|=3n+2m+3$, the old count $2n+m+2$, and the extra count $n+m+1$. The extra labels form the disjoint sum of a singleton, $V$ and $C$. Slots and labels are distinct even if the corresponding geometric coordinates happen to agree.

## Proof of the equivalence

**Decoding.** [ClauseDecode.lean](../src/III/ClauseLean/ClauseDecode.lean) uses only $AB=I$ on the old labels. The two special diagonals each have $e$ as their only possible contribution. The $(0,\star)$ entry therefore needs a second contribution, which can only be at $d$. Thus $A_{0d}\ne0$.

If $A_{0,a_u}\ne0$, orthogonality of row zero to the sign column forces that column onto $b_i$. The columns for the two opposite signs cannot both be supported there. Their two diagonals would force a nonzero off-diagonal product. This proof even works over a nontrivial semiring without zero divisors.

Each clause diagonal uses only $d$, because the two corrections there have strict inequalities in the reverse mask. Hence the $(0,C_c)$ entry needs a literal of $c$ with nonzero coefficient in row zero. The decoder sets variable $i$ true exactly when its positive coefficient is nonzero. Exclusivity proves correctness even if both signs vanish at an unused variable.

**Construction.** Write $t_i$ for the true literal slot of variable $i$ and $p(c)$ for any chosen true slot of clause $c$. [ClauseEncode.lean](../src/III/ClauseLean/ClauseEncode.lean) implements the following old rows and columns over an arbitrary ring.


$$
\begin{aligned}
 A_0&=e+d+\sum_i t_i, & B_0&=e-f,\\
 A_\star&=e+f, & B_\star&=e-d+\sum_i s_i,\\
 A_{C_i}&=d+r_i+s_i, & B_{C_c}&=d-p(c)-\sum_{i>c}r_i-\sum_{i<c}s_i .
\end{aligned}
$$


Each true sign uses its middle slot on both sides and each false sign uses its own literal slot. The sign pivots are injective. The clause product is $1-\mathbf1_{i>c}-\mathbf1_{i<c}$. The proof checks every remaining entry, including the cross terms. It checks both masks separately.

**Padding.** For arbitrary rectangular witnesses over a field, $A$ is surjective. Rank-nullity identifies $\ker A$ with the coordinate space of the new labels. Use this identification to read $I-BA$ in kernel coordinates, giving the new rows $P$. Its inverse followed by inclusion gives the new columns $W$. Thus $BA+WP=I_X$. Equality of cardinalities gives the other identity for the stacked matrices. Conversely the old block of any completed $AB$ is formed by summing over **all** inner slots, so restriction loses no summand.

## Signed and binary completions

The explicit constructions below use the same old witnesses. They also avoid a basis search. Indices in these displays are numbered $1,\ldots,m$. Empty sums vanish.

### One binary reverse matrix for every incidence

[ClauseTernary.lean](../src/III/ClauseLean/ClauseTernary.lean) and [ClauseBounds.lean](../src/III/ClauseLean/ClauseBounds.lean) construct a signed square pair. For $m>0$, use the following added rows $Q$ and columns $W$.

| Extra label | $Q$ | $W$ |
|---|---|---|
| Base | $-r_1$ | $d-e+f-\sum_j r_j$ |
| Clause $j<m$ | $s_j+d+r_{j+1}$ | $s_j-B_{C_j}$ |
| Last clause | $s_m-e-f$ | $s_m-B_{C_m}$ |
| Variable $i$ | $t_i+\sum_{p(c)=t_i}(A_{C_c}-Q_c)$ | $t_i-e+f$ |

Here $Q_c$ is the added clause row. If $m=0$, use $d+e+f$ as the base row. At each pre-slot the sum in a variable row is a difference of two indicators. Only the last clause can contribute at $d,e,f$. This proves the signed bound even if one literal is selected many times in separate runs.

[ClauseBinary.lean](../src/III/ClauseLean/ClauseBinary.lean) replaces each added variable column by its difference with the base column and replaces the base row by $A_0+f$. Negate the inner axes $f,d$ and the outer axes of the old clauses and the added base. Each sign change acts on a paired row and column. The new reverse columns become


$$
 d+e+f+\sum_j r_j,\qquad
 d+t_i+\sum_j r_j,\qquad
 d+p(c)+\sum_{j>c}r_j+\sum_{j\le c}s_j
$$


for the base, variable and clause respectively. The old reverse columns now also have only binary entries. The forward matrix is still signed. The integer identities specialize to every ring. Conversely, given a solution over a nontrivial commutative ring, reduce its entries modulo a maximal ideal. Zeros and both matrix identities are preserved. Decoding over the quotient gives satisfiability. This last implication does not assert a converse for arbitrary noncommutative rings.

### Binary forward matrices for contiguous incidence

[ClauseSelection.lean](../src/III/ClauseLean/ClauseSelection.lean) proves that a satisfying choice can be made in runs if each signed literal occurs on an interval. In every clause choose a true literal with earliest occurrence among all true literals of that clause. Break ties by one fixed order on the signed literals. If $a\le b\le c$ and the choices at $a,c$ coincide, that literal occurs at $b$. The choice at $b$ begins no later and therefore also occurs at $a$. Minimality and the common tie order force equality.

For a variable $i$, the selected clauses are now either empty or one interval $[a,b]$. For $m>0$, [ClauseForward.lean](../src/III/ClauseLean/ClauseForward.lean) uses these new rows and columns, leaving all old entries unchanged.

| Extra label | Forward row | Reverse column |
|---|---|---|
| Base | $r_1$ | $\sum_j(r_j-s_j)$ |
| Variable $i$ with run $[a,b]$ | $t_i+d+r_a+s_b$ | $t_i-d+\sum_j s_j$ |
| Unselected variable $i$ | $t_i$ | $t_i-d+\sum_j s_j$ |
| Clause $j<m$ inside a run | $s_j+d+r_{j+1}$ | $s_j-B_{C_j}$ |
| Clause $j<m$ ending a run | $s_j+d+r_{j+1}$ | $\sum_{k>j}(r_k-s_k)$ |
| Last clause | $A_0+f$ | $d-e+f-\sum_j s_j$ |

When $m=0$ the base uses the last row and column of this table. The run row on $B_{C_c}$ gives $1-\mathbf1_{a\le c\le b}-\mathbf1_{c<a}-\mathbf1_{b<c}=0$. On $s_j-B_{C_j}$ it gives $\mathbf1_{j=b}$. Exactly at that boundary the construction subtracts the corresponding variable column. The formal proof also checks the first and last positions, all unused variables and every other entry. [ClauseOriented.lean](../src/III/ClauseLean/ClauseOriented.lean) proves the coefficient bounds and the two orientations.

### Why two values on both sides fail outside characteristic two

Both masks force a zero. If each matrix had at most two scalar values, all nonzeros of $A$ would be one scalar $a$, and likewise one scalar $b$ for $B$. The $(0,0)$ diagonal gives $ab=1$, and the $(\star,\star)$ diagonal forces the reverse $e$ factor in column $\star$ to be nonzero. The $(0,\star)$ equation then reads $1+1=0$, since its only other term must also be nonzero. [ClauseValues.lean](../src/III/ClauseLean/ClauseValues.lean) proves this necessity even over a nontrivial semiring. The signed witnesses supply the converse over nontrivial commutative rings.

## Interpretation

The algebraic support table is recorded in [the box calculation](../../supplements/Boxes.md). The [four-coordinate paper](../../preprints/III/30-FourBox/paper.tex) uses another choice of coordinates in the signed completion lemma.

This directory proves the scalar matrix assertions. The transformation of 3-CNF to contiguous incidence, realization of the masks by coordinates, category-theoretic interleavings, metric gaps, common multiplicities, complexity classes and priority claims lie outside these files.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/ClauseLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 14 source files, including any shared local dependencies.
