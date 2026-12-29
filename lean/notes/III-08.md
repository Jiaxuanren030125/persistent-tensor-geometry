# Radical and corner tests

> [Proof group III/08](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

**Verdict.** The finite-field algebra criterion in the plan holds. [Radical.lean](../src/III/08/Radical.lean) proves it in namespace `PTG08`. For diagrams, the exponent bound can be reduced to the largest joint vertex dimension. verify.log records the root-project run, main signatures and kernel dependencies.

## Statement to use

Let $K=\mathbf F_q$, let $A$ be a finite-dimensional associative unital $K$-algebra, and put

$$
C=\operatorname{span}_K\{xy-yx:x,y\in A\},\qquad J=\operatorname{Jac}(A),\qquad Q:A\to A/C.
$$

There is a $K$-linear endomorphism $F$ of $A/C$ with $F(Qx)=Q(x^q)$. Write $N=q^a$ for $a\in\mathbb N$. If $N\ge\dim_K A$, then

$$
\ker F^a=Q(J),\quad Q^{-1}(\ker F^a)=J+C,\quad
J=\{x\in A:\forall y\in A,\ F^a Q(xy)=0\}.
$$

An injective linear map $A\to W$ allows the sufficient bound $N\ge\dim_K W$. The proofs are `frob_pow_mk`, `kernel_frob_pow`, `preimage_kernel`, `radical_criterion_pow` and `radical_criterion_ambient`.

Define $R_a=\bigcap_{y\in A}\ker(x\mapsto F^a Q(xy))$ and

$$
b_a(e,f)=\dim_K(eAf)-\dim_K(eAf\cap R_a).
$$

For **any** idempotents $e,f$, `power_corner_test` proves

$$
\Delta=b_a(e,e)+b_a(f,f)-2b_a(e,f)=0
\iff \exists u,v\in A,\ uv=e,\ vu=f.
$$

The three dimension differences are combined in $\mathbb Z$. The test only needs $A$, its two marked idempotents and $a$. No basis of $A$, block decomposition or precomputed radical appears in the test.

## Sharper bound and diagram application

If algebra maps $\rho_i:A\to\operatorname{End}_K(X_i)$ are jointly injective, it suffices that $\dim_K X_i\le N$ for every $i$. Each radical element acts nilpotently on each $X_i$. Stabilization of the kernels of powers gives $\rho_i(x)^N=0$, and joint injectivity gives $x^N=0$. This elementwise bound suffices even without a bound on products of distinct radical elements. See `rad_pow_zero_family`, `preimage_kernel_of_kill`, `detected_eq_rad_family` and `power_corner_family`.

`diagram_radical` and `diagram_test` specialize to functors into `ModuleCat K` on a category with finitely many objects. The hom sets may be infinite. For pointwise finite-dimensional $U,V$, the file constructs their pointwise direct sum $W$, the two splittings, and the jointly injective evaluation maps of $A=\operatorname{End}(W)$. It derives finite dimensionality of $A$. With the corresponding projectors $e,f$, the integer $b_a(e,e)+b_a(f,f)-2b_a(e,f)$ vanishes exactly when $U\cong V$, assuming only

$$
\forall i,\quad \dim_K U(i)+\dim_K V(i)\le q^a.
$$

One may therefore choose $a$ using the maximum joint vertex dimension, omitting the sum of the squares. The statement also allows $a=0$ whenever the bound holds. The general split-object version is `isomorphic_iff_test`.

## Proof and edge cases

1. **Cyclic powers.** For $p=\operatorname{char} K$, take $P=x+yT\in A[T]$ with central variable $T$. For a cyclic linear map $L$ (so $L(xy)=L(yx)$), applying $L$ to a fixed polynomial coefficient preserves cyclicity. The product rule and cyclicity give $L((P^p)')=pL(P'P^{p-1})=0$ coefficientwise. Thus $kL([T^k]P^p)=0$ for $0<k<p$, and evaluation at $T=1$ proves additivity after $L$. For $L=Q$, cyclicity gives $Q((xy)^p)=Q((yx)^p)$. Span induction gives independence of representatives. Iteration and $c^q=c$ on $K$ give the required linear map. See `cyclic_add_pow`, `mk_add_pow_iter` and `frob`. The proof uses only the vector-space structure on $A/C$.
2. **Block traces.** Every cyclic linear map on $M_d(D)$ factors through the ordinary $D$-valued matrix trace by testing matrix units. In particular $X$ and $E_{11}\operatorname{tr}X$ agree modulo commutators. Applying the power map to these representatives gives $\operatorname{tr}(X^N)=(\operatorname{tr}X)^N$, even when $D$ properly extends $K$. On a product of blocks the full tuple of traces detects the commutator span. Right multiplication by a matrix unit detects any chosen entry. See `cyclic_matrix`, `trace_pow_base`, `mem_comm_blocks` and `blocks_pairing`. There is no division by $d$ and no field trace down to $K$.
3. **Reduction.** A surjective algebra map carries the commutator span onto that of the target. In $A/J$ the traces above detect whether a power is in that span. Pullback gives the inclusion of the kernel preimage in $J+C$. Radical nilpotence and the exponent bound give the other inclusion. Applying the trace pairings to all right multiples gives $R_a=J$.
4. **Corners and lifting.** In one block the corner represents all linear maps from the image of $f$ to that of $e$. Its $K$-dimension is $[D:K]\operatorname{rank}_D e\operatorname{rank}_D f$. Rank-nullity gives `corner_dim_reduction`. Equal ranks in each block give mutually inverse maps on the images. The lemma `matched_lift` lifts the two product equations through a surjection with nil kernel. After cutting one lift to $u=euf$, the errors $e-uv$ and $f-vu$ are nilpotent. Inverting one minus each error corrects the inverses. This route proves the comparison without requiring an indecomposable decomposition.
5. **Multiplicity interpretation.** `exists_primitive_split` includes the empty decomposition of zero. Primitive idempotents descend through nil kernels by lifting a sub-idempotent orthogonally to $1-e$. Each has rank one in a unique block and vanishes in the others. Orthogonal sums add ranks. By `same_block_iff` the common block is exactly the equivalence class of a primitive summand. In an idempotent-complete preadditive category with binary biproducts, `primitive_split_iff`, `primitive_represents` and `indecomposable_same_block` identify these classes with isomorphism types of indecomposable summands. Under the algebra dimension bound, `observed_counts` and `delta_counts` prove the following identities for any two finite orthogonal primitive splittings of $e$ and $f$.

$$
b_a(e,f)=\sum_i [D_i:K]m_i(e)m_i(f),\qquad
\Delta=\sum_i [D_i:K]\bigl(m_i(e)-m_i(f)\bigr)^2.
$$

Here $m_i$ counts summands with nonzero component in block $i$. The positive weights apply also when a block size or multiplicity vanishes as a scalar in $K$.

**Sanity check.** `char_two_check` proves that the identity of $M_2(\mathbf F_2)$ has every power in $C$ and lies outside $J$. Right multiplication by $E_{11}$ detects it at every positive exponent. This rules out replacing the universal quantifier by $y=1$.

The file uses the project mathlib directly. The structure inputs are discharged by `IsArtinianRing.of_finite`, the semiprimary instance for Artinian rings, `IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite` and `littleWedderburn`. Theorems `exists_blocks` and `exists_primitive_split` supply the data quantified in the count formulas. The comparison and diagram theorems have no decomposition hypotheses. The categorical interpretation of primitive terms uses idempotent completeness and binary biproducts. The direct categorical comparison uses only two splittings in a linear category with finite-dimensional ambient endomorphism algebra.

The diagram theorem starts with functors and natural transformations. To use it on an arrow presentation, interpret the arrows via their path category. Converting raw arrow arrays into functors, the tensor lift, elimination of the universal multiplier, rank-system construction and complexity estimates are outside this file.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/08
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 1 source file.
