# Formal audit of orbit rank tests

> [Proof group III/OrbitLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

29 December 2026. The source is `OrbitBound.lean` in the namespace `PTG.OrbitBound`. The proof starts with matrices of multivariate polynomials. The main results include adaptive recovery from ranks of block diagonal matrices. The two labelled recovery results are `irreducible_arbitrary_lower` and `irreducible_ground_lower`. The single-tuple statements are `exists_orbit_bound` and `sum_orbit_defect`. The passage from a specific persistence category to the block model is a separate mathematical obligation.

## Core theorem

Write $q\ge 2$, $n,k>0$, $g=\lceil n/k\rceil$, $M=n-g$ and $K=\mathbb F_{q^n}$. Tuples $e\in\{0,\dots,n-1\}^k$ are ordered. Their coordinates may coincide. In fact the proof never requires $k\le n$. Choose a common rotation $r$ with all $b_j=(e_j+r)\bmod n\le M$. The Lean proof injects the set of bad rotations into $k$ copies of the last $g-1$ residues by choosing a violating coordinate. There are fewer than $n$ codes.

For a matrix $A$ over $K[Z_1,\ldots,Z_k]$ with entry degrees at most $d$, set

$$
 A_r(Y)=A(Y^{q^{b_1}},\ldots,Y^{q^{b_k}}),\qquad
 A_e(x)=A(x^{q^{e_1}},\ldots,x^{q^{e_k}}).
$$

Every entry of $A_r$ has degree at most $d q^M$. At $Y=x^{q^{n-r}}$ it evaluates to $A_e(x)$. This substitution is injective on the field, including zero. Set $\rho=\operatorname{rank}_{K(Y)} A_r$. Lean extracts a nonvanishing $\rho$-minor by selecting independent columns and then rows over the fraction field. Specialization never raises rank. For any nonzero $m$-minor the failure count below rank $m$ is at most $m d q^M$. For $m=\rho$ the stronger multiplicity inequality is

$$
 \#\{x\in K:\operatorname{rank}A_e(x)<\rho\}
 \ \le\ \sum_{x\in K}\bigl(\rho-\operatorname{rank} A_e(x)\bigr)
 \ \le\ \rho d q^M.
$$

For multi-affine entries one may take $d=k$. Rectangular matrices, rank zero and the empty minor are included. The ambient-field variant permits arbitrary field coefficients and any finite injective list of parameters fixed by the power $q^n$. For multiplicity, constant invertible row and column operations expose zero columns after specialization. Every Leibniz product then contains a factor $Y-y$ for each zero column.

The order of the two operations matters. For $q=2,n=5,e=(0,4)$, take the matrix with rows $(Z_1,Z_0)$ and $(1,Z_1)$. The unrotated determinant is $X^{32}-X$, with generic rank two and rank one at all 32 points. A bound of 16 using that reference fails. Rotation by one yields zero determinant as a formal polynomial and generic rank one. Lean checks all claims in this example.

## Counting the optimally rotated tuples

Let $w(e)=\min_r\max_j b_j$, $C_k=k^{2(k-1)}(k-1)!2^k$ and $G_{n,k}=\min(n^{k-1},C_k)$. This proof uses a direct coding argument and an elementary finite binomial sum. The following bounds hold for every positive $n,k$.

$$
 \#\{e:M-w(e)=t\}\le n(k^2)^{k-1}(t+1)^{k-1},\qquad
 \sum_e q^{w(e)}\le nG_{n,k}q^M.
$$

For $L=g+t$, every interval of length $L$ must meet the tuple. Anchor the first coordinate at zero. If $a$ is another coordinate and $b$ counts coordinates strictly below $a$, the lengths of the two half-open arcs give $a\le bL$ and $n-a\le(k-b)L$. The proof obtains these inequalities by induction on the interval endpoint. Thus $a$ is determined by $b<k$ and $0\le bL-a\le kL-n<k(t+1)$. Use one pair per remaining coordinate, retaining the initial anchor. In the degree sum apply

$$
 (t+1)^d\le d!\binom{t+d}{d},\qquad
 \sum_{t=0}^{M}\binom{t+d}{d}q^{M-t}\le 2^{d+1}q^M,\quad d=k-1.
$$

Pascal's identity proves the second inequality by induction. This constant was chosen for a finite proof. It is coarse when the arity grows.

## What a split query must supply

An order-$j$ query assigns every ordered $j$-tuple to a block. The block has a representative tuple equal to a permutation of each assigned tuple. The assignment respects simultaneous cyclic translation. For a block $i$, let $s_i$ count assigned tuples and let its matrix have $r_i$ rows and $c_i$ columns. The query interface requires entry total degrees at most $j$ and

$$
 (r_i+c_i)n^j\le W s_i,
$$

where $W$ is the charged cost. Translating a block by $r$ at $x$ must give the same rank as evaluating the original block at $x^{q^r}$ whenever $x^{q^n}=x$. The query returns one integer, the actual matrix rank of the block diagonal. The equality with the sum of the constituent ranks is proved via a linear equivalence of ranges. In the plain case the file builds one block per ordered tuple from a single polynomial matrix of entry degree at most its arity, proves translation compatibility, and charges $n^j(r+c)$.

Let the input set have one representative from each of a family of disjoint full orbits. Put $Q_j=q^{\lceil n/j\rceil}$. The baseline $R_0$ sums the generic ranks of the individually optimized blocks. Lean proves

$$
 2n^j Q_j\sum_a(R_0-R(a))\le WjG_{n,j}q^n.
$$

This bounds the number of exceptional representatives as well. For matrices over the finite base field, $R_*$ denotes the largest realized answer, and the stronger bound is

$$
 2n^{j+1}Q_j\,\#\{a:R(a)\ne R_*\}\le Wj^2G_{n,j}q^n.
$$

A rank loss against a better realized answer in one block repeats on every simultaneous shift. At most $j$ shifts can hit the same block, by recording the position of one chosen coordinate. This argument tolerates translation stabilizers and makes no assumption that generic ranks associated with different tie-breaking choices agree.

## Recovery theorem

Let $F$ be a finite base field, $q=|F|$, $K/F$ a finite extension of cardinality $q^n$, and $K\to L$ an $F$-algebra embedding. The ambient field $L$ can be infinite. For every monic irreducible $f\in F[X]$ of degree $n$, Lean constructs a root in $K$ by embedding its root extension. The distinct Frobenius powers already act distinctly on the generating root. Different labels have disjoint orbits. Conversely, a full orbit labels a degree-$n$ monic irreducible, and the file proves the root multiset identity. Counting representatives of full orbits gives at least three labels and $q^n\le 2nN$ for $n\ge10$, where $N$ is the number of labels.

The strategy is a well-founded decision tree. A query sees only the integer matrix rank at the input. The next query may depend on the entire history and the random seed. The seed set is finite, nonempty and uniform. Every actual execution on every input costs at most $B$, with success probability at least $2/3$ on each input. Fix a maximum order $k\ge1$ and require

$$
 n\ge10,\qquad n> k^2(2+16k^2).
$$

The second condition ensures $n^kQ_k\le n^jQ_j$ for every $1\le j\le k$. The formal inequalities are

$$
 \begin{aligned}
 n^{k-1}Q_k &\le 3 B k C_k &&\text{for arbitrary coefficients in }L,\\
 n^k Q_k &\le 3 B k^2 C_k &&\text{for coefficients from }F.
 \end{aligned}
$$

The proof first shows that if every query of cost $W$ satisfies $H\#E\le DW$, the number of successes on a given input subset satisfies $H\#\mathrm{successes}\le H+BD$. The induction restricts to inputs giving the reference response. Budgets on impossible histories are unnecessary. Summing the inequality over seeds and using the label count yields the displayed bounds. The split-probe and decision-tree constructions supply the individual certificates from the polynomial matrices.

## Scope

The theorem starts after a simultaneous block decomposition has been specified. The block rank compatibility assumption is `SplitProbe.Covariant`. The strategy definition `RankTree` asks for the structural hypotheses at each node. There is no exceptional-set bound in that strategy definition. Applying it to a concrete tensor-persistence family still requires constructing that decomposition, its permutation and translation compatibility, its degree bound and its cost identity, and proving equivalence between the desired isomorphism labels and the stated input labels. The formalization includes neither the construction of that persistence module nor an upper-bound algorithm. It does not prove manuscript claims for arbitrary probability spaces, expected costs or the sharper variable-order gap coefficient. The coefficient $C_k$ here is explicit and sufficient for fixed orders. No priority or independent peer-review claim is made.

## Where to check the statements

| Subject | Public names in `PTG.OrbitBound` |
|---|---|
| Cyclic interval | `exists_rotation_mod`, `width_le`, `card_width_ge`, `width_layer_card`, `sum_width_bound`, `sum_width_min` |
| Degrees | `totalDegree_le_of_multiaffine`, `natDegree_substitute`, `natDegree_rotatedMatrix`, `natDegree_rotated_minor` |
| Generic rank | `exists_rank_minor`, `rank_map_le_of_injective`, `exists_generic_minor`, `exists_certificate` |
| Field and minor | `undo_rotation`, `eval_rotatedMatrix`, `orbit_minor_bound`, `orbit_exception_bound`, `multiaffine_orbit_bound` |
| Multiplicity | `pow_rankDefect_dvd_det`, `defect_le_rootMultiplicity`, `sum_orbit_defect_over`, `sum_orbit_defect` |
| Plain per-tuple tests | `sum_totalDefect_le_width`, `width_tail_bound`, `base_field_exponential_bound`, `polynomial_weight_collision`, `galoisField_collision` |
| Split model | `SplitProbe`, `SplitProbe.Covariant`, `RankTest.plain`, `RankTest.plain_covariant`, `rank_blockDiagonal` |
| Summed answer | `SplitProbe.total_loss_le`, `SplitProbe.sum_loss_reps`, `SplitProbe.exception_arbitrary`, `SplitProbe.exception_ground` |
| Labels | `root_of_irreducible`, `full_orbit_label`, `irreducible_orbit_inputs`, `irreducible_count`, `rootsFor_label` |
| Adaptive | `Strategy.success_bound`, `Strategy.randomized_bound`, `order_comparison`, `RankTree`, `RankTree.arbitrary_lower`, `RankTree.ground_lower` |
| Final labelled conclusions | `irreducible_arbitrary_lower`, `irreducible_ground_lower` |
| False reference rank | `RotationExample.unrotated_fails` |

## Source scope

The formal dependencies are exactly the imported libraries in the root Lean environment. The proof uses mathlib's dimension, determinant, rank normal form, polynomial degree, root multiplicity, finite field, adjoined root and Frobenius results. The summed-query interface is related to [III.14, Section 2](../../preprints/III/14-OrbitGrowth/paper.tex). The finite coding bound in this file has its own constant and proof. No external manuscript is used as an axiom.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/OrbitLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 1 source file.
