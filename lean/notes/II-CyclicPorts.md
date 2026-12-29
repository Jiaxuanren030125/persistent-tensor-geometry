# Cyclic ports and the bounded-dimensional gap

> [Proof group II](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

[Lean source](../src/II/CyclicPorts.lean) · [English paper](../../preprints/II/13-LocalGaps/paper.tex) · Namespace **TensorTDA.R2.CyclicPorts**

This file checks the algebraic gap and the linear equations on the rows, columns, moving flags and adjacent squares in the local construction. It treats the two-modulus construction over all fields. The geometry relating those equations to every grade of the real plane is a paper proof. This distinction matters in using any complexity consequence.

## Principal statements

For odd $c\ge1$ the two cyclic orders are $3c$ and $3c+2$. The graph has a nonempty ordered vertex set and no loops. Input edges are recorded by two functions from the edge index type to the vertex type. Multiple edges are harmless, and the two orientations of an undirected edge use the same type of test. There is no connectedness assumption. The parameter $w$ counts the links between consecutive sites. There are $w+1$ sites per square. Matrix feasibility at level $s\le c$ tests each common marker and all moving-flag inclusions surviving through that shift.

* **matrix_gap** proves that level zero is infeasible, a graph mapping to $C_{3c+2}$ gives feasible level one, and a solution at any level through $c$ forces a three-colouring. Witnesses are inverse pairs of linear maps on each full ambient space. The two crossing identities are imposed at each adjacent pair of squares. The maps may contain off-diagonal shears invisible on the observed quotients.
* **matrix_exact** strengthens the negative implication outside characteristics dividing $3c+2$. If $1\le s\le c$ and $3c+2\ne0$ in the field, matrix feasibility is equivalent to a graph map to the cyclic graph on $\mathbb Z/(3c+2)$ with all odd steps of absolute value at most $s$. In particular **matrix_one_iff_cycle** gives equivalence at level one. No such equivalence is claimed in an excluded characteristic.
* **ring_algebra_gap** proves the corresponding implication over any nonzero commutative ring for the equations on the multipliers, both moving flags and all port values. The positive witnesses are monomials. The negative direction specializes to an algebraic closure of a residue field. This theorem does not extend the full geometric construction to arbitrary rings.
* **ambient_dim** gives the exact dimension of one full square, independent of the number of graph vertices,

$$
        4(w+1)\big((3c)^2+(3c+2)^2\big)+4(6c+2).
$$

  The two copies of each of the two cyclic algebras have already been counted. **ambient_finite** verifies finite dimensionality separately.

The single-modulus version in fixed positive characteristic in the paper uses different coefficient data. The dimension estimate in that version remains a separate argument.

## How the verification is organized

The two one-variable cyclic group rings are nested. In the notation of the article, **RingT** models $k[T]/(T^m-1)$, **RingB** models the cyclic ring in $t$ over **RingT**, and **PairB** contains two copies of this last ring. **Core** in the Lean file denotes the product algebra $B$ of the paper. **Sites** is the larger direct sum called $C$ in the paper. The full vector space **Ambient** lists the sites first, then the two input signals and the two output signals. This is a coordinate permutation of the article's order.

| Entry points | Property proved |
|---|---|
| **support_card_one**, **lift_supported**, **reflect_product_one** | The preliminary Laurent argument, adapted from R1's ShortInverse.lean, with no import of the earlier module. |
| **parity_no_wrap**, **parity_short_inverse** | The reduction of the even product support is injective when $m$ is odd and $2s<m$. The inverse equation then holds in the ordinary Laurent algebra, forcing singleton support. |
| **short_ports**, **primitive_ratio** | Specialization commutes with both port evaluations. Only the specialized element must be a monomial. The ratio of evaluations is $\zeta^d$ for a permitted odd step $d$. |
| **orbit_coordinates**, **ratios_to_hom**, **hom_three_colour** | One coordinate choice on each nonzero orbit produces a consistent cyclic colouring. Using even representatives in $[0,2m)$, three bands of length at most $m-s$ suffice when $3s\le m$. |
| **choose_modulus**, **two_moduli_force_three**, **cycle_supplies_tiles** | At least one order is nonzero in the test field, including characteristic two. The other ring component may be nonreduced. Folding one backtrack supplies the positive witnesses for both orders. |
| **FullMask.mul**, **Moves.short**, **moves_of_short** | Multiplication preserves the parity and support bounds. The scalar line is shared across all factors at level zero. The first flag test forces the support of both the element and its inverse. |
| **regular_core**, **Keeps.regular**, **keeps_iff** | The four projection graphs and both translation graphs force multiplication by one product-algebra element. Marker conditions with individual sites and consecutive-site links repeat the same multiplication in every copy. |
| **operator_iff**, **matrix_iff** | Three equivalent tests use multipliers with common evaluations, core operators with common row and column maps, and ambient operators with only adjacent crossing identities. Both constructions of inverse witnesses are checked. |
| **invisible_involution**, **Invisible.flags**, **Invisible.links** | Among the $w$ consecutive-site comparisons and the one moving arm, any at most $w$ observed tests allow a common involution. It fixes site zero, respects the port graphs, and exchanges the moving flags whenever this arm is observed. |
| **common_shear**, **Shear.zero_product**, **idempotent_dichotomy** | A family of local endomorphism matrices satisfying the static tests, a preserved initial scalar line and adjacent crossings is one global scalar plus shears from output to input ports. The product of any two shear parts is zero. Idempotents are either zero everywhere or identity everywhere. |
| **fold_walk**, **fold_hom** | The shorter cycle is obtained from the longer one by folding its last two steps. A walk of odd length remains an odd walk of that length after folding, so the endpoint step remains permitted even after cancellations. |

## Interface to the geometric proof

**MatrixPass** tests the four coordinate slots on the ambient space, including the two allowed shears, the six types of algebra generators, the static links to the port maps, the moving flags and the two local return identities. **Shape** states the permitted matrix pattern. **Static** spells out what the common-marker and observed quotient conditions say on these linear operators. **Crosses** uses the actual horizontal and vertical projections between adjacent squares. **two_crossings** verifies that any composite of two such projections is zero.

The implication from an arbitrary real-delay interleaving of the article's diagrams to those tests uses naturality on the full plateaux, the chosen separated anchors and the coordinate-space probes. Its converse restricts witnessing matrices to the specified spaces on the plane and then shifts. These passages, the lifetime and bit-length bounds, and generalized ranks and Betti data over all subposets are not formalized here. The bounded-width lemma in Lean addresses the omitted local test, with the geometric width argument in the article. The global scalar and shear result concerns the tested operators, with their identification with actual endomorphisms likewise supplied by the article.

The promise colouring theorem used to infer NP-hardness is external, [Krokhin and Opršal, Theorem 3.1](https://arxiv.org/pdf/1904.03214v2#page=9). This file proves implications between mathematical feasibility statements and graph colourings. It does not prove a computational lower bound in Lean.

## One prime cycle also works in its own characteristic

There is a useful strengthening of the angular argument. For every odd prime $m$, every $1\le s$ with $2s<m$, and every field $k$, **prime_tiles_iff** proves that one modulus alone suffices for the algebraic test **Tiles**. Feasibility is equivalent to a map into the cyclic graph with all odd steps of absolute value at most $s$. In particular the pair of moduli in the main article has an exact characterization over every field whenever its larger modulus $3c+2$ is prime, by **prime_matrix_exact**.

Here is the extra step in the proof. When the field has characteristic $m$, the multiplicative character of order $m$ used elsewhere does not exist. On $R=k[\mathbb Z/m]$, write

$$
   A(a)=\sum_i a_i,\qquad D(a)=\sum_i a_i\bar i,
   \qquad \ell(a)=D(a)/A(a)\quad\text{if }A(a)\ne0 ,
$$

where $\bar i$ is the image in the prime subfield. This first moment is well defined precisely because $m=0$ in $k$. If $F=\sum_i a_i t^i$, let $F_0=\sum_i A(a_i)t^i$ be the polynomial after specializing $T$ to one. The two port evaluations satisfy

$$
  D(\beta(F))-D(\alpha(F))=D(F_0), \qquad
  A(\alpha(F))=A(\beta(F))=A(F_0).
$$

The first identity, **moment_ports**, follows directly from $D(aT^j)=D(a)+\bar j A(a)$. The short inverse test gives $F_0=b t^d$, where $b\ne0$ and $d$ is an allowed step. Hence

$$
                \ell(\beta(F))-\ell(\alpha(F))=\bar d .
$$

This is **moment_step**. Choosing one origin in each additive coset of the prime subfield identifies every edge difference with an allowed step in $\mathbb Z/m$. The proof does not presume semisimplicity. For other characteristics the multiplicative proof applies. The Lean statement for a single modulus concerns the equations on the algebra entries. The full tested matrices are formalized for the two moduli used in the main article.

**Paper consequence.** Fix $c\ge1$. By Bertrand's postulate choose a prime $m$ with $3c<m\le6c$. This is odd. Use a single cyclic order, retain the two independent copies in the square, and use the promise graph $C_m$. A map into $C_m$ supplies level one. Every feasible level $1\le s\le c$ supplies a map to the graph of odd steps of length at most $s$, hence a three-colouring. No characteristic exception remains. The one-order layout would have full dimension $4(w+1)m^2+4m$. This dimension and the transfer to the modified layout are paper deductions, with **prime_tiles_iff** and **hom_three_colour** as checked inputs. The original two-order choice uses smaller guaranteed periods and needs no prime search.

## Testing the parity hypothesis

The additional **Boundary.parity_no_wrap_iff** gives the exact injectivity condition for the even product window at odd order $m$. If $m\le2s$, the two even integers $1-m$ and $1+m$ give a collision. The assertion concerns this window, rather than a classification of every tuple that might still be invertible with a short inverse.

A collision alone might conceivably be harmless. **Boundary.obstruction** checks an actual failure at $m=5,\ s=3$ over $\mathbb F_{11}$. In the ordered list of odd exponents $(-3,-1,1,3)$, use coefficients

$$
                 f=(1,7,9,6),\qquad g=(8,4,10,1).
$$

Their cyclic product is exactly one, and $3\in\mathbb F_{11}$ is a primitive fifth root. Yet $f(1)=1$, $f(3)=6$ and $6^5=10\ne1$. Thus the evaluation ratio can lie outside the whole orbit of the fifth root when the no-wrap hypothesis is relaxed. The check uses ordinary kernel reduction. The paper's reduction always has $m\ge3c$, so this example lies strictly outside its valid range.

**Exact support threshold over algebraically closed fields, independent paper proof.** Take odd $m\ge3$, an integer $1\le s<m$, and let $r$ be the largest odd integer at most $s$. Every inverse pair supported on the reductions of the odd exponents in $[-s,s]$ consists of monomials if and only if $2r<m$. For sufficiency apply **parity_short_inverse** at radius $r$, since the support mask is unchanged.

For necessity suppose $2r\ge m$. Over any algebraically closed coefficient field factor

$$
         u^m+u^r-1=P_1(u)P_2(u),\qquad
         \deg P_1=r,\quad\deg P_2=m-r .
$$

Both factors have nonzero constant term, and both degrees lie between $1$ and $r$. In the cyclic algebra put $F=t^{-r}P_1(t^2)$, $G=t^{-r}P_2(t^2)$. Their product is one since $t^m=1$. All exponents are odd, with absolute value at most $r$. No two exponents $2i-r$ in either factor coincide modulo $m$, because $m$ is odd and $0\le i\le r<m$. Each factor therefore retains at least its two nonzero extreme coefficients. This proves failure of monomial rigidity throughout the complementary range. The factorization argument is outside the Lean file.

**The same threshold is sharp for the ratio, independent paper proof.** Suppose in addition that the characteristic does not divide $m$, and fix a primitive $m$-th root $\zeta$ in the algebraically closed field. In the complementary range $2r\ge m$, one can force $F(\zeta)/F(1)$ to lie outside the entire group $\mu_m$. Hence merely testing whether that ratio is cyclic has the same exact radius of validity.

To see this, vary $\lambda\ne0$ in

$$
                P_\lambda(u)=u^r+\lambda(u^m-1).
$$

For all but finitely many choices it has $m$ distinct roots $a_1,\ldots,a_m$. Indeed a multiple root $a$ must be nonzero, must have $a^m\ne1$, and elimination of $\lambda$ from the polynomial and its derivative gives $(r-m)a^m=r$. This has only finitely many solutions since the two coefficients cannot vanish simultaneously. Each solution determines at most one parameter. None of the roots is $1$ or $z=\zeta^2$. Put $b_i=(z-a_i)/(1-a_i)$. These $m$ values are nonzero and distinct, since $z\ne1$.

Choose any subset $S$ of $r$ roots, factor $P_\lambda=P_1P_2$ with $P_1$ monic on these roots, and use the preceding construction. The specialization ratio of $F$ equals $\zeta^{-r}\prod_{i\in S}b_i$. If every such ratio belonged to $\mu_m$, comparing two subsets that differ by exchanging $i$ and $j$ would imply $b_i/b_j\in\mu_m$ for every pair. Since $1\le r<m$, these subsets always exist. The $b_i$ would then form one complete multiplicative coset of $\mu_m$. Their degree-$m$ polynomial would have zero coefficient at degree $m-1$.

On the other hand these are the roots of

$$
   (z-w)^r(1-w)^{m-r}
       +\lambda\big((z-w)^m-(1-w)^m\big).
$$

The leading coefficient is $(-1)^m$, and the coefficient of $w^{m-1}$ has slope $m(-1)^{m-1}(z-1)\ne0$ as a function of $\lambda$. Excluding one further parameter therefore rules out the coset equality. At least one subset gives the claimed failure. All these exclusions can be made since an algebraically closed field is infinite. This is a statement about the short cyclic inverse lemma in isolation. The prescribed gap construction uses periods safely inside its validity range.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py II
~~~

This note concerns one file of the Volume II group. The command checks the six files together in the published order. See the [formalization guide](../SCOPES.md) for the boundary of each argument.
