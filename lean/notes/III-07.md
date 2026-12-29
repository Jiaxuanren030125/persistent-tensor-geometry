# Cyclic linearization

> [Proof group III/07](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

**The diagonal lift works for every subspace over every finite field.** If the small space is a unital associative algebra, the products of all admissible lifts fill the entire coset $x^q+[E,E]$. This removes the extra commutator variable in the radical plan. The single-step $F-I$ construction also works with just $p$ tensor factors after restricting scalars to the prime field, provided one takes the full multiplier test.

## Which result to use

| Need | Lean declaration |
|---|---|
| Direct binary proof with ordinary tensor products | [PTG.Square.diagonal_eq_square](../src/III/07/Square.lean), [subspace_lifts](../src/III/07/Square.lean), [product_ambiguity](../src/III/07/Square.lean) |
| Cyclic quotient and exact output for every finite field | [PTG.Cyclic.diagonal_eq_power](../src/III/07/Cyclic.lean), [subspace_lifts](../src/III/07/Cyclic.lean), [product_iff](../src/III/07/Cyclic.lean) |
| Arbitrary characteristic-$p$ fields, including infinite fields | [twisted_coordinates](../src/III/07/Cyclic.lean), [twisted_product_iff](../src/III/07/Cyclic.lean), [twistedEnd_apply](../src/III/07/Cyclic.lean) |
| Compute $H$ by one ambient linear system | [slots_iff](../src/III/07/Cyclic.lean), [step_iff](../src/III/07/Cyclic.lean), [hMap_iff](../src/III/07/Cyclic.lean) |
| Replace all multipliers by a map identity | [forall_kernel_iff](../src/III/07/Cyclic.lean), [multiplier_H_iff](../src/III/07/Cyclic.lean), [multiplier_H_affine](../src/III/07/Cyclic.lean) |
| Reduce the multiplier test to arity $p$ | [mem_H_iff_all_smul](../src/III/07/Cyclic.lean), [multiplier_prime_iff](../src/III/07/Cyclic.lean) |

Both files are standalone. The remaining names below are in `PTG.Cyclic`.

## The lift and its ambiguity

Let $K=\mathbb F_q$, $j:E\hookrightarrow W$ be linear, and $b=(b_i)$ any basis of $W$. Write $D_n=1-\rho$, where $\rho$ moves the first tensor factor to the end. The quotient is by $\operatorname{im} D_n$, equivalently the span of pure rotation differences (`range_diff`). For $w=\sum_i w_i b_i$, put $\Delta_b(w)=\sum_i w_i b_i^{\otimes q}$.

For every $x\in E$ and $t\in E^{\otimes q}$, `isLift_iff` gives

$$
 j^{\otimes q}t-\Delta_b(jx)\in\operatorname{im}D_q^W
 \quad\Longleftrightarrow\quad
 t-x^{\otimes q}\in\operatorname{im}D_q^E .
$$

Thus $x^{\otimes q}$ is a witness. Any two witnesses differ by an **internal** rotation difference. A linear retraction of $j$ proves reflection (`reflect_eq`) and is absent from the system. This part needs no multiplication, dimension bounds or basis of $E$.

In the binary proof the mixed term is the swap difference of $x\otimes y$. In general, `sum_words` decomposes rotation into actual cycles. Each nonconstant word has period $p^i>1$ dividing $q$, including words of shorter period. Its orbit sum vanishes. In characteristic $p$ at arity $n=p^k$, the scalar law is $c\mapsto c^n$. The coordinate formula uses $w_i^n$. At $n=q$ over $\mathbb F_q$ these coefficients equal $w_i$.

Now give $E$ a unital associative $K$-algebra structure. Put $C=[E,E]=\operatorname{span}_K\{uv-vu\}$, and let $\mu_n$ be ordered multiplication. A pure rotation difference multiplies to a commutator. Conversely $u,v,1,\ldots,1$ realizes $uv-vu$ for every $n\ge2$ (`image_diff`). This proves the exact coset statement. The binary proof even permits nonunital, nonassociative bilinear multiplication. The quotient $E/C$ is used only as a vector space. The identity $(uv)^n-(vu)^n\in C$ proves descent of powering.

## Single-step system

For this application $W$ is an ambient unital associative algebra, $j$ an injective algebra homomorphism, and $\operatorname{im}j=\ker L$ for a linear map $L:W\to U$. Write $\pi:E\to E/C$, $F(\pi x)=\pi(x^q)$ and $H_K=\pi^{-1}(\operatorname{im}(F-I))$. Use `hMap b L` with tested vector $d$ and witnesses $x,t,z$. Its kernel equations are

$$
 Lx=0,\qquad S_i(L)t=0\ (\forall i),\qquad
 t-\Delta_b(x)=D_q^W z,\qquad \mu_q(t)=x+d .
$$

Here $S_i(L)$ inserts $L$ in slot $i$ and the identity elsewhere, using the two inclusions into $W\oplus U$. Their common kernel is exactly $j^{\otimes q}(E^{\otimes q})$. Projecting onto $d$ gives exactly $j(H_K)$. The earlier iterated formulation is also available in `qEnd_pow_ker` and `steps_zero_iff` for positive chain lengths.

Write $G$ for `hMap b L`. The kernel of `multiplierMap L G` on $(v,P,B)$ imposes

$$
 Lv=0,\qquad G(vy,Py)=B(Ly)\quad\text{as maps on }W .
$$

Its projection onto $v$ is $j\{a\in E:\forall y\in E,\ ay\in H_K\}$. A linear choice of witnesses on a range and extension to the codomain prove the reverse implication. The whole operator depends affinely on $L$ for fixed ambient spaces, multiplication and basis.

## Why prime arity suffices

For finite fields with $|K|=s^d$ and smaller scalar field of size $s$, write $H_s$ for the smaller-field construction. The commutator span has the same underlying set (`comm_change_iff`). For $H$ the precise statement is

$$
 a\in H_K \quad\Longleftrightarrow\quad
 \forall c\in K,\ ca\in H_s .
$$

Telescoping gives $H_K\subseteq H_s$ and sends $b\in H_s$ to $\sum_{i<d}b^{s^i}\in H_K$. Apply the latter to $b=ca$. Summing with weights $c^{-1}$ over $K^\times$ returns $-a$ (`weighted_sum`), since every exponent $s^i-1$ with $0<i<d$ lies strictly between $0$ and $|K|-1$. This works even when $p\mid d$. The condition on all $ay$ absorbs the scalar through $a(cy)$. Taking $s=p$ proves the prime-field version using a prime-field ambient basis.

**Boundary.** This proves the linear construction through the multiplier condition. Its identification with the Jacobson radical, the quiver encoding, rank counts and the final isomorphism test require separate arguments.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/07
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 2 source files, including any shared local dependencies.
