# From one Frobenius difference to two quiver matrix ranks

> [Proof group III/JoinedLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

**Scope.** This directory joins the cyclic tensor construction in [thread 07](../src/III/07/Cyclic.lean) and the finite-algebra and splitting results in [thread 08](../src/III/08/Radical.lean). It formalizes the joint comparison of Sections 1–4 in [the research note](../../preprints/III/25-Radical/paper.tex) with the modifications described below. Neither input file was edited.

## Main results

Fix a finite field $K$ of size $q$. The input is any finite quiver, two arbitrary finite sets of basis labels $n_i,m_i$ at each vertex, and matrices $a_t,b_t$ for every labelled arrow $t:i\to j$, with target rows and source columns. The vertex sets, fibres and edge sets may be empty. Loops and parallel edges are allowed. No path bound is required. Restricting the input arrays to those satisfying specified relations preserves the same isomorphism test.

The main namespace is `PTG.Joined.Arrays`. The [query](../src/III/JoinedLean/Arrays.lean) is evaluated twice with the same inputs to form


$$
P_+=\mathrm{query}\ \mathrm{true}\ a\ b,\qquad
P_-=\mathrm{query}\ \mathrm{false}\ a\ b.
$$


The following statements refer to this same pair of matrices.

| Declaration | Result |
|---|---|
| [query_iff](../src/III/JoinedLean/Arrays.lean) | Rank equality is equivalent to a family of invertible vertex maps $c_i$ with $c_j a_t x=b_t c_i x$ for every edge and every vector. |
| [query_affine](../src/III/JoinedLean/Arrays.lean) | Each whole matrix is a fixed matrix plus a linear function of both input arrays jointly. |
| [query_delta](../src/III/JoinedLean/Multiplicity.lean) | A single complete list of indecomposable summand types of the joint diagram works for every pair of finite splittings of the input diagrams in the formula below. |
| [input_splitting](../src/III/JoinedLean/Multiplicity.lean) | Such a splitting exists for each input, including zero. |
| [query_dimensions](../src/III/JoinedLean/Sizes.lean), [query_bound](../src/III/JoinedLean/Sizes.lean) | Exact row and column counts and explicit polynomial bounds at fixed $q$. |

For $A,B$ the two representations, the integer equality is


$$
\operatorname{rank}P_+-\operatorname{rank}P_-
=\sum_T \dim_K\!\left(\operatorname{End}(T)/\operatorname{Jac}\operatorname{End}(T)\right)
       \left(m_T(A)-m_T(B)\right)^2.
$$


A [Piece](../src/III/JoinedLean/Summands.lean) is an actual indecomposable object with split inclusion and retraction. A splitting is a finite family of such pieces whose projections are pairwise orthogonal and sum to the identity. The [multiplicity](../src/III/JoinedLean/Summands.lean) is the cardinality of the subtype of indices whose objects are isomorphic to $T$. The representatives in `query_delta` include exactly one isomorphism class for each indecomposable piece of the joint diagram. Neither a splitting nor a choice of representatives occurs in the matrices.

## The one-step proof

Write $C$ for the linear span of additive commutators in a finite-dimensional unital associative $K$-algebra $E$. Let $Q:E\to E/C$, $F(Qx)=Q(x^q)$, and $H=Q^{-1}\operatorname{im}(F-1)$. All quotients by $C$ are vector-space quotients. [OneStep.lean](../src/III/JoinedLean/OneStep.lean) proves


$$
 x\in\operatorname{Jac}E\quad\Longleftrightarrow\quad
 \forall y\in E,\ xy\in H.
$$


1. Every nilpotent $a$ lies in $H$. Some $a^{q^n}$ vanishes. Each difference $a^{q^{i+1}}-a^{q^i}$ lies in $H$, so descending induction gives $a\in H$. The exponent appears only in this argument.
2. A surjection with nil kernel pulls $H$ back exactly. Lift the representative of a power difference and then a commutator correction. The remaining error is nilpotent. This is [mem_H_map](../src/III/JoinedLean/OneStep.lean).
3. For an arbitrary reduced block decomposition $E/\operatorname{Jac}E\simeq\prod_i M_{d_i}(F_i)$, [mem_H_factors](../src/III/JoinedLean/OneStep.lean) identifies $H$ by requiring $\operatorname{tr}(x_i)=t_i^q-t_i$ for some $t_i\in F_i$ in every block. This uses the ordinary matrix traces and the imported commutator and trace-of-power results.
4. A nonzero block admits a right multiplier with nonzero matrix trace of the product. Scaling that multiplier by all elements of the block field realizes every trace. The function $t\mapsto t^q-t$ fails to be surjective on that finite field because it identifies $0$ and $1$. Surjectivity of the quotient map lifts every test. This proves [radical_iff](../src/III/JoinedLean/OneStep.lean) without a separability calculation, division by a block size or division by an extension degree.
5. [multiplier_radical](../src/III/JoinedLean/OneStep.lean) identifies the projected kernel of the actual cyclic tensor and multiplier equations with the embedded Jacobson radical. [multiplier_radical_prime](../src/III/JoinedLean/OneStep.lean) also covers the prime-arity test when the original algebra is retained under scalar restriction. The final raw-array query uses $q$ slots.

## Assembly and dimensions

[QuiverSystem.lean](../src/III/JoinedLean/QuiverSystem.lean) proves that the image of the joint natural endomorphism algebra in the product $R$ of the vertex endomorphism spaces is the kernel of the raw edge operator $L$. Naturality on original arrows extends to all paths by induction. The supplied arrows enter $L$ linearly, and the two joint projectors $e,f$ depend only on the vertex spaces.

The cyclic lift in thread 07 realizes the *whole* product coset $x^q+C$. The separate commutator variable in the manuscript can therefore be dropped. Let $D$ be the full multiplier system obtained from this lift. Its columns split into a tested element of $R$ and auxiliary variables. For idempotents $p,t$ use $z\mapsto pzt$ to parameterize the corner on the main columns. This keeps the entire ambient source on both sides, with redundant or zero columns allowed. Denote the resulting systems by $D_{pt}$ and $L_{pt}$. The auxiliary restriction $D'$ is identical for all four corners.

[rank_identity](../src/III/JoinedLean/RankSystem.lean) uses rank-nullity for the projection of a kernel and for a preimage. The kernel of the common corner parameterization cancels. Together with [test_corner](../src/III/JoinedLean/Comparison.lean) this gives


$$
\dim_K \bar p(E/\operatorname{Jac}E)\bar t
=\operatorname{rank}D_{pt}-\operatorname{rank}D'-\operatorname{rank}L_{pt}.
$$


The two matrices are coordinate forms of


$$
\begin{aligned}
P_+&=D_{ee}\oplus D_{ff}\oplus L_{ef}\oplus L_{fe},\\
P_-&=D_{ef}\oplus D_{fe}\oplus L_{ee}\oplus L_{ff}.
\end{aligned}
$$


Thus the four auxiliary ranks cancel. [Matrices.lean](../src/III/JoinedLean/Matrices.lean) constructs the row and column bases explicitly from finite sums, products, tagged unions and words of length $q$. [Arrays.lean](../src/III/JoinedLean/Arrays.lean) instantiates the ambient bases by the actual vertex and edge matrix units.

For $r=\sum_i(|n_i|+|m_i|)^2$ and $s=\sum_{t:i\to j}(|n_i|+|m_i|)(|n_j|+|m_j|)$ put


$$
h=s+q(r+s)^q+r^q+r,\quad
u=(r+2r^q)r+hs,\qquad v=s+hr.
$$


Each matrix has $2v+2s$ rows and $2(r+u)+2r$ columns. With $b=1+r+s$ the respective upper bounds are $(2q+10)b^{q+1}$ and $(2q+16)b^{q+1}$.

## Identifying the weights

[Weights.lean](../src/III/JoinedLean/Weights.lean) proves that a multiplicative linear injection onto an idempotent corner pulls the radical back to the radical of the smaller algebra. Its proof tests nilpotence of every right multiple, using only positive powers because the inclusion need not preserve the unit. Extending a summand endomorphism by zero is such an injection. Consequently the dimension of its residue algebra is the reduced corner dimension. A primitive projection has rank one in its unique supporting block. The corner dimension is therefore the degree of that block field, as proved by [primitive_weight](../src/III/JoinedLean/Weights.lean).

[Summands.lean](../src/III/JoinedLean/Summands.lean) uses the imported primitive splitting theorem and the categorical splitting of idempotents. It proves existence and completeness of the block representatives, equality of the block counts with categorical multiplicities, and equality of the two weights. [Multiplicity.lean](../src/III/JoinedLean/Multiplicity.lean) then removes the auxiliary algebraic hypotheses of [query_copies](../src/III/JoinedLean/Arrays.lean) in the actual diagram category.

## Basis relabelling and scope

The following entrywise relabelling argument is **outside the Lean statements**. A permutation of the supplied bases gives permutations of vertex and edge matrix units and preserves the two summand tags. Matrix-unit multiplication is preserved. On words the induced permutation acts in every slot, so it commutes with rotation, the constant-word diagonal and multiplication. On map spaces it acts on the source and target labels together. All displayed equations and the corner routing therefore transform by permutations of row and column labels. This argument concerns basis permutations. A general linear basis change need not preserve the constant-word diagonal as a map of tensor spaces.

The matrix definitions are mathematical Lean definitions. There is no compiled efficient matrix generator or machine-checked bit-complexity analysis. The dimension bound and affine dependence are formal results. The results here do not cover the later image-diagram application, the interleaving factor, or the external choiceless-computation lower bound. No external novelty or priority claim follows from these checks.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/JoinedLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 13 source files, including any shared local dependencies.
