# From tensor geometry to persistence
## Source guide and transfer checks

**Reading question.** When several observations of a filtration agree, can the same maps explain all of them? For example, a change of basis that works for one multiplication table might fail for the next table at a shared grade. The distinction between separate and simultaneous choices drives the main comparisons below.

The citations refer to the [fixed OpenAI mathematics snapshot](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). The eight PDFs total 2,513 pages. File hashes were compared with the [manifest](indexed.json). The cited statements and their page locations were checked in the source texts. The checks concern the dependencies used here. They do not certify the complete proofs of the eight manuscripts or establish priority for any transfer.

| Source | What the TDA argument retains | Status of the transfer |
|---|---|---|
| [Euclidean tensor geometry](#1-euclidean-tensor-geometry) | Compatible spectral values, wires, shared labels | Direct external input for spectral interpretations |
| [Arithmetic tensor geometry](#2-arithmetic-tensor-geometry) | Gaussian cut formula for finite abelian codes | Direct external input on the stated tensor class |
| [Adelic comparison](#3-adelic-comparison-for-tensors-and-hodge-filtrations) | Local norm constraints | Direct matrix consequence and a basis-dependence obstruction |
| [Simultaneous adelic comparison](#4-simultaneous-adelic-comparison) | Finite-place matrix formula at every scale | Exact conversion to Smith data by elementary algebra |
| [SAC I](#5-sac-i-joint-vanishing) | Intersections of kernels and lengths of relations | Finite-dimensional construction proved separately |
| [SAC II](#6-sac-ii-recovering-arrows-and-complexes) | Projective probes and precomposition | Direct reuse of the test category, new finite detection argument |
| [SAC III](#7-sac-iii-relative-determinants) | Comparisons in one determinant line | Finite-dimensional specialization of the cancellation rule |
| [SAC IV](#8-sac-iv-local-operators-and-nilpotent-information) | Local cokernel with the action of its parameter | Ordinary matrix model proved separately |

**Conventions.** A persistence module is a covariant diagram on a poset. For cohomology of inclusions, reverse the order first. On $\mathbb R^d$, a shift by $\epsilon$ moves every coordinate by $\epsilon$. An interleaving uses natural maps in both directions with composite equal to the prescribed $2\epsilon$ shift on each side. A tensor placement, in contrast, assigns auxiliary Euclidean sites to a fixed list of tensor legs. The listed assumptions suffice for each stated use. Their logical minimality is a separate question.

## 1. Euclidean tensor geometry

[Euclidean geometry in the asymptotic spectrum of tensors][etg] · F379-01 · 86 pages

**Source.** Sections 2.1–2.2, pp. 7–9, fix a field and finitely many sites with finite-dimensional spaces. A restriction applies a linear map at each site, grouping all legs at that site. Products group factors site by site. A direct sum uses disjoint blocks at **every** site. A spectral point preserves zero and one, is monotone under restriction, additive on these direct sums and multiplicative on products.

Theorems 1.1–1.2, pp. 2–3, give compatible prices on Euclidean spaces. For a finite placement $p$ of positive diameter, a standard Gaussian $g$ and the diagonal tensor sharing a $q$-valued label on $S$, write

$$
W_S=\sqrt{2\pi}\,\mathbb E\max_{i\in S}\langle g,p_i\rangle,
\qquad H(\Delta_S(q))=W_S\log_2 q,
\qquad H(T)=W_{\rm all}\log_2 F_p(T).
$$

Here $T\ne0$ in the logarithmic formula. On enlarging the site set it is $H$ that is compatible. Theorem 5.3, p. 25, assumes an isometrically embedded Euclidean flat. Proposition 5.2, p. 23, bounds the price of copying a label already shared in the specified bases. Lemma 2.2, p. 9, requires strict comparison at **every** spectral point for its uniform restriction conclusion.

**Transfer.** In [Recovery, §§2–3](../preprints/I/05-Recovery/paper.tex), multilinear operations commute with the structure maps. A window consists of input grades $a_i$ and a common output grade $c\ge a_i$. If $a_i+\epsilon\le b_i\le e$ and $e+\epsilon\le c$, an interleaving transports each input from $a_i$ to $b_i$ and the output from $e$ back to $c$. The outer tensor is a restriction of the inner tensor by naturality and the return equations. This proves the erosion inequality. The source's placement estimate (2.2), p. 8, keeps the tensor fixed and by itself gives no bound for a changing filtered object.

A single linear map is mutually restrictable with an identity of its rank. Separate two-leg measurements thus recover ordinary ranks. The extra information in [Recovery, §6](../preprints/I/05-Recovery/paper.tex) comes from a jointly transported cup product on several inputs.

## 2. Arithmetic tensor geometry

[Arithmetic tensor geometry][atg] · F382-01 · 104 pages

**Source.** Appendix A, Theorem A.1, p. 92, concerns the indicator tensor $T_B$ of a subgroup or coset $B$ of a product of finite abelian groups, over any field. Use an ordinary spectral system on a whole Euclidean flat. For a cut $C=A\mid A^c$, put $r_C=|\pi_A B|\,|\pi_{A^c}B|/|B|$. At a nonconstant placement, let $\omega_C$ be the expected length of Gaussian projection thresholds giving $C$, divided by the expected total projection range. Then

$$
F_p(T_B)=\exp\left(\sum_C \omega_C\log r_C\right).
$$

Lemma A.2, p. 93, treats segment extrusion. Lemma A.4 and Proposition A.5, pp. 94–95, use successive independent digits and projection order. Equations (A.6)–(A.7), pp. 95–96, convert these increments to logarithmic cut ranks. Nonzero rows in a cut matrix have identical or disjoint supports, so the rank calculation works in every characteristic.

**Transfer.** For the graph of a homomorphism $A$ between finite direct sums of finite abelian groups, split source and target labels into two sides $I',J'$ and $I'',J''$. The projection counts give

$$
r_C=|\operatorname{im}A_{J',I''}|\,|\operatorname{im}A_{J'',I'}|.
$$

[SharedTests, §6](../preprints/I/07-SharedTests/paper.tex) uses this formula separately for each graph. [Recovery, §3](../preprints/I/05-Recovery/paper.tex) then uses additivity across blocks and proves a separate inverse theorem. Applying the exponential formula directly to the cut ranks of an arbitrary block sum would change the measurement.

**Limit.** Definition 5.1 and Lemma 5.2, p. 12, instead concern dyadic tensor powers with controlled map heights, subexponential copy count and two simultaneous coefficient errors. Theorem 8.1 and Lemma 8.2, p. 27, use a supremum over flat values and auxiliary wires. These error bounds do not supply natural comparison maps of filtered objects.

## 3. Adelic comparison for tensors and Hodge filtrations

[Adelic comparison for tensors and Hodge filtrations][adl] · F382-02 · 218 pages

**Source.** Section A1 and Theorem A.1, pp. 5–7, take a totally imaginary number field $K$, based finite-dimensional tensor spaces in the plane, one embedding per archimedean place, and local weights $n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$. Use natural logarithms. The coefficient norm $F_v$ is Euclidean at infinity and the maximum norm at finite places. A global geometric functional $H$ and laws of local functionals $P_v$ for each $\lambda>0$ satisfy, for nonzero global $T$,

$$
P_v(T)\le H(T)+\lambda\log F_v(T),\qquad
\sum_v n_v\bigl(\mathbb E P_v(T)-H(T)\bigr)\ge0.
$$

The first bound holds on the support of each law. Local restrictions require operator norm at most one. The direct-sum rule is log-sum-exp with scale $W$ at finite places and $W+\lambda/2$ at infinity. Lemma A.6, p. 12, excludes simultaneous decompositions with a strict geometric drop and strictly negative weighted residual norm bounds.

**Transfer and obstruction.** At distance one, singular value decomposition gives the archimedean value $(1+\lambda/2)\log\sum_i\sigma_i^{\lambda/(1+\lambda/2)}$ for a nonzero matrix. A unimodular shear with upper entry $m$ is integrally equivalent to the identity, yet its largest singular value grows without bound. Hence this fixed-coordinate reading fails isomorphism invariance on unmarked integral diagrams. Definition B.3, p. 29, supplies a useful constrained presentation $Rx=0,\ Sx=y$ with independent relation rows and surjective output on the kernel. The arithmetic transport theorem H.1, p. 182, needs the extra Hodge, monodromy, size and simultaneous selection hypotheses on pp. 180–182. Arbitrary filtrations have no such data.

## 4. Simultaneous adelic comparison

[Simultaneous adelic comparison and arithmetic tensor geometry][sim] · F385-03 · 162 pages

**Source.** Definitions 1.1–1.2, p. 2, impose monotonicity under integral maps. Theorem 1.3, p. 3, chooses one geometric functional over $\overline{\mathbb Q}$ and one probability law at each prime on a place and its scale-one local functional. The same sample gives $P_\lambda(T,x)=\lambda P_1(T,x/\lambda)$ at every positive scale. For nonzero tensors with algebraic integer entries the expected finite-place losses sum to at most $\lambda h_\infty(T)$, where $h_\infty$ averages the logarithmic Frobenius norm over complex embeddings. Corollary 2.2, p. 14, controls first-order loss.

**Transfer.** Given an integer matrix $A$ with positive Smith factors $d_i$, set $a_i=v_p(d_i)$ and $L_n=\log_p |\operatorname{im}(A\bmod p^n)|$. At unit separation the matrix calculation on p. 3 and a geometric series give, for $z=p^{-\lambda}$,

$$
 L_n=\sum_i(n-a_i)_+,\qquad
 e^{P_{p,\lambda}(A)}=\sum_i z^{a_i}
          =(1-z)^2\sum_{n\ge1} L_n z^{n-1}.
$$

Thus the full scale profile of one matrix encodes its local Smith data. The differences $L_n-L_{n-1}$ count $a_i<n$. The independent arithmetic argument uses all weighted blocks of arrows, with repeats and identity tests, to recover each entire $\mathbb Z_p$-diagram for pointwise finite free integral modules. It allows a different isomorphism at each prime. [Arithmetic, §§4–5](../preprints/I/08-Arithmetic/paper.tex) explains the remaining obstruction to a common integral comparison. The rescaled-limit and independent-variable assumptions of Theorem 13.7, p. 131, rule out applying its polynomial window formula directly to a single finite-field cup table.

Reconstruction of values does not imply preservation of inequalities. For the two lists of valuations $(1,1,1,1,3,3,3,3)$ and $(0,2,2,2,2,2,2,4)$, the second polynomial minus the first is $(1-z)^4\ge0$, yet the second image length at $n=2$ is $2$ and the first is $4$.

**A check on the quantifiers.** Compare the two chains $\mathbb Z\xrightarrow{e_1}\mathbb Z^2\xrightarrow{(5,r)}\mathbb Z$ for $r=1,2$. Keep the end maps of the putative isomorphism equal to the identity. At $p=5$ use the middle matrix $\operatorname{diag}(1,1/2)$. At all other primes use the upper unitriangular matrix with top-right entry $-1/5$. These identify the whole chains locally. Over $\mathbb Z$ even allowing signs on the ends cannot work. The middle matrix would have first column $(\epsilon,0)^t$, second column $(b,\eta)^t$ with $\epsilon,\eta=\pm1$, and $5b+2\eta=\epsilon$, impossible modulo five.

## 5. SAC I. Joint vanishing

[Synthetic arithmetic cohomology I. Construction and Riemann–Roch][s1] · F387-02 · 441 pages

**Source.** Definition 2.1, p. 8, uses an abelian category with a faithful, nonnegative finite real length, invariant under isomorphism and additive on short exact sequences. Rank is the length of the image. Theorem 2.9, p. 12, supplies an exact tensor product in each variable, multiplicative length and a complete subobject metric. Definitions 2.2–2.6, pp. 8–9, use finite totally imaginary Galois levels, pole bounds on cells, signed seams between axes and spectral energies.

For two axes and a compactly supported effective seam, Theorem 2.8, p. 10, identifies the joint vanishing object with the corresponding degree-zero cohomology. The determinant formula for the Euler characteristic requires a forest of nonzero-energy edges. Theorem 13.17, pp. 108–110, uses the frame axioms, the prescribed length and the rectangle normalization to obtain the weighted matching recurrence. The system is assembled on pp. 418–419. The existence of complexes in the cyclic case alone does not imply the same determinant formula.

**Transfer.** Definition 2.5 first adds two subspaces, then intersects over tests. For a finite family of maps $f_i:V\to V_i$ and $g_i:W\to W_i$ over a field, the surviving linear-algebra identity is

$$
\ker\!\begin{bmatrix}f_1\otimes g_1\\ \vdots\\ f_m\otimes g_m\end{bmatrix}
=\bigcap_i\bigl(\ker f_i\otimes W+V\otimes\ker g_i\bigr).
$$

Factor each map through the quotient by its kernel and use exactness of tensoring over a field. Taking $f_i=M[x,x+a_i]$ with fixed nonnegative offsets and $g_i$ fixed gives a functor commuting with diagonal shifts. Its kernel diagram inherits the original interleaving. A fixed fibre dimension need not be continuous. Definition 8.5 and Lemma 8.6, p. 43, motivate the linear relation tests in [SharedTests, §6](../preprints/I/07-SharedTests/paper.tex). The finite proof uses neither arithmetic vanishing nor an assumed realization of arbitrary persistence tests by seams.

## 6. SAC II. Recovering arrows and complexes

[Synthetic arithmetic cohomology II. Comparison to Galois cohomology][s2] · F387-03 · 546 pages

**Source.** Definition 1.1, p. 1, uses a number field $k$, a finite set $S$ containing $2,\infty$ and the ramified rational primes, and a finite continuous $G_{k,S}$-module whose order has prime divisors in $S$. The compactly supported complex is the homotopy fibre of the map from global cochains to the direct sum of local cochains. For an arrow $f:X^\bullet\to Y^\bullet$ the differential on the fibre is $(x,y)\mapsto(dx,fx-dy)$, with $y$ one degree lower. Definition 1.3, p. 2, uses labelled partitions in a Boolean algebra sheaf to encode finite values. Ordinary tensoring of rational sections with a finite group would give zero.

On a positive rectangle with $r$ active axes, Theorem 1.5, p. 3, and Theorem 23.4, p. 158, give isomorphisms for $0\le j<r$ and a monomorphism at $r$. Proposition 23.15, p. 171, shows the top cokernel can have quotients of arbitrarily large length for nonzero coefficients. The two-axis recovery in Theorems 52.10 and 52.13, pp. 350 and 355, uses auxiliary coefficients and finite cyclotomic layers. The number of active axes has no prescribed relation to the dimension of the TDA parameter poset.

**Transfer.** Definition 52.14 and Lemma 52.15, p. 356, directly apply to a finite category $I$, including a finite grid, for $R=\mathbb Z,\mathbb Z/e$ or $\mathbb Z_p$. Take complexes of diagrams and form their derived category. Test with bounded complexes $P$ of finite sums of representable projectives $P_x(y)=R[\operatorname{Hom}_I(x,y)]$. Retain

$$
 h_X(P)=\operatorname{Hom}_{D}(P,X),\qquad h_X(v)(f)=f\circ v.
$$

The source proves full faithfulness when cohomology is finite in each degree at each vertex, or finitely generated for $\mathbb Z_p$. Corollary 52.16, pp. 357–358, already uses truncated projective approximations and inclusion-exclusion for joint kernel counts. [ProjectiveTests, §§1–4](../preprints/I/15-ProjectiveTests/paper.tex) separately derives those counts from individual Hom orders by a cone recurrence for $\mathbb Z/e$, gives a test-size bound and studies sharp degree length. Exact derived interleavings use the precomposition data recovered in this process. A bare list of pointwise cohomology groups loses extension information. The resulting comparison concerns derived diagrams, with no general identification with strict space interleavings.

## 7. SAC III. Relative determinants

[Synthetic arithmetic cohomology III. Periods, heights and regulators][s3] · F387-04 · 641 pages

**Source.** Theorem 1.1, p. 3, compares two finite lists of abelian varieties over $\mathbb Q$, allowing repetitions. The products must be geometrically isogenous with equal total rational Mordell–Weil rank. Use one common realization and initial place set as in Proposition 87.1, pp. 615–616, including the isogeny, an integral multiple of its inverse and the indicated conjugates. The restored potential is $P_A=\tfrac12\Phi_{A,S}-\log|D_{A,S}|$, where $D_{A,S}$ is the product of omitted inverse Euler factors. The difference of the sums of these potentials tends to the log ratio of predicted volumes **in planar density**. A harmonic representative on a punctured disc gives the stronger removable-singularity conclusion.

Proposition 2.5, p. 15, calculates the marked period determinant. Definition 4.3, p. 23, keeps the local primitive in the strict Selmer fibre. Theorem 5.3, p. 29, brings in integral indices at finite places. Definition 6.1, p. 31, compares two paths with the same endpoints. Definition 86.3, p. 612, forms the alternating logarithmic determinant of the square blocks, and Theorem 89.1, pp. 621–624, performs the relative comparison.

**Transfer.** For a square family $D(x):E\to F$ with $D(0)$ invertible, use $\det(D(0)^{-1}D(x))$. Simultaneous basis changes act by similarity. Compatible short exact sequences multiply these normalized determinants by block triangularity. A fixed finite poset with only strictly forward arrows gives a strictly triangular aggregate $U$ and $\det(I-xU)=1$. Thus meaningful probes require additional relations. This elementary calculation needs neither a height pairing nor a Hodge realization. Independent determinant values without a shared identification depend on the chosen bases.

## 8. SAC IV. Local operators and nilpotent information

[Synthetic arithmetic cohomology IV. L-functions of abelian varieties][s4] · F387-06 · 315 pages

**Source.** Definition 6.7 and Proposition 6.8, p. 26, use a common arithmetic system as the puncture set varies. Theorem 8.1, p. 29, identifies the potential change on opening $p\notin S$ with $2\log|P_p(p^{-z})|$ in local $L^1$. Proposition 10.2, p. 40, uses a two-term complex with differential $1-p^{-z}F$. Proposition 10.3, pp. 40–41, requires a tame automorphism of a finite complex Banach object annihilated by a nonzero polynomial, a closed disc of positive radius and a precision ultrafilter. The local cokernel retains a nilpotent parameter action, including boundary contributions.

Theorem 1.4, p. 5, identifies an Euler-product logarithm in its absolute convergence region. Theorems 1.2–1.3, p. 3, concern the central order and leading modulus under the specified continuation. Real-axis positivity has further continuation hypotheses. The arithmetic analytic rank here is the order of a zero. Tensor analytic rank in [SharedTests, §1](../preprints/I/07-SharedTests/paper.tex) measures a finite-field character bias.

**Transfer.** For an ordinary complex invertible matrix $F$ with eigenvalue $p^a$, take germs at $z=a$. On that generalized eigenspace write $u=z-a$ and $N=\log(p^{-a}F)/\log p$. The finite nilpotent logarithm gives $I-p^{-z}F=(uI-N)g(uI-N)$ with $g(0)=\log p\ne0$. The cokernel records $u$ acting by $N$. Truncation at $u^s$ detects $\sum_j\min(s,e_j)$ in complex dimension, where $e_j$ are Jordan block sizes. A determinant alone misses the partition. For instance $J_2(\lambda)$ and $\lambda I_2$ with $\lambda\ne0,1$ have identical characteristic polynomials and different eigenspace dimensions. The finite four-subspace test uses a graph of an operator and a kernel over a truncated polynomial ring. No Frobenius action is assumed for a generic persistence arrow.

## Verification boundary

The [family 379 scope](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/379.md) describes finite-dimensional Euclidean prices and a mean-width theorem under explicit geometric assumptions. The infinite-dimensional extension is outside that formalization. The [family 382 scope](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md) excludes the general tensor bounds and Hodge filtration comparison. The [family 385 scope](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/385.md) excludes the main simultaneous comparison result. The [family 387 scope](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) lists specific arithmetic theorems. An entry there alone does not establish that any particular internal lemma was checked. No upstream Lean library was replayed for this guide.

The project uses the pinned manuscripts as external references. Each TDA statement needs its own comparison of objects, map directions, coefficient conventions, shift compatibility and quantifiers. The [project's local Lean logs](../lean/README.md) concern the individual statements identified in those files.

[etg]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf
[atg]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
[adl]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf
[sim]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf
[s1]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf
[s2]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf
[s3]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf
[s4]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf
