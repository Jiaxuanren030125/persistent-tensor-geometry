# Signed matching from lower-orthant counts

> [Proof group III/SignedLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

[SignedParity.lean](../src/III/SignedLean/SignedParity.lean) proves **`TensorTDA.Signed.list_bound`**. For all $d,K\in\mathbb N$, take $A,B:\mathrm{Fin}(K)\to\mathbb R^d$ and $h\ge0$. Write $C_A(p)=\#\{i:A_i\le p\}$ in coordinate order. If every $p$ satisfies

$$
 C_A(p)\le C_B(p+h\mathbf1), \qquad C_B(p)\le C_A(p+h\mathbf1),
$$

then there exists a permutation $\sigma$ with

$$
 \forall i,\qquad \|A_i-B_{\sigma(i)}\|_\infty\le (2K-1)h.
$$

Each index is matched once. Duplicate grades keep their multiplicity. The metric is Lean's finite product metric, with the main inequality proved using `dist_pi_le_iff`. For $K=0$ the conclusion is vacuous. The general theorem `match_of_countShift` in [SignedMatching.lean](../src/III/SignedLean/SignedMatching.lean) allows two different finite index types. It produces an equivalence between them and thus proves equality of their sizes.

This directory formalizes finite-list estimates and numerical lemmas associated with [Signed.tex](../../preprints/III/03-Signed/paper.tex). The recorded signatures give the exact inputs and conclusions.

## Signed and projected data

Label each occurrence independently as even or odd and lower every odd grade by $s\mathbf1$. If the lowered lists pass the same count test at tolerance $h$, with $s,h\ge0$, `match_of_oddShift` proves the bound $(2K-1)h+s$ on the original lists. The two restoration displacements differ by at most $s$ in each coordinate. The specialization `signed_count_bound` gives **$2Kh$** for $s=h$.

For line statements the coordinate set is finite and nonempty. The entry time on $p+tv$ is $\max_k (x_k-p_k)/v_k$. A normalized velocity has $v_k\ge1$ for every $k$ and at least one coordinate equal to one. [SignedLines.lean](../src/III/SignedLean/SignedLines.lean) proves that the count test at $h\ge0$ is equivalent to having a bijection of entry times within $h$ on every normalized positive line. It also proves equivalence with testing every diagonal alone. A different permutation is allowed on each line.

There are two sufficient numerical inputs for the signed estimate when $0\le s\le h$.

* [SignedEndpoints.lean](../src/III/SignedLean/SignedEndpoints.lean) takes a pairing on each diagonal. Like parities must be within $h$ in entry time. Opposite parities must occur in birth-to-death order with gap at most $h+s$. A spare even and odd occurrence at the same time has gap zero.
* [SignedEvents.lean](../src/III/SignedLean/SignedEvents.lean) works directly from counts and recorded endpoints. For each diagonal, `Events` contains matched births and matched finite deaths within $h$, plus deleted intervals of lengths in $[0,h+s]$ on each side. Matched birth and death indices are independent. `Projection` assumes the cumulative Euler identity $E(t)+D(t)=O(t)+B(t)$ and a time-preserving injection of finite deaths into odd occurrences. Here $E,O,B,D$ count projected even grades, odd grades, births and finite deaths. Each diagonal may have different event arrays.

In the second argument no marking of births is needed. For the two inputs $M,N$, the recorded endpoint bounds give

$$
 B_M(t)+D_N(t+s)\le B_N(t+h)+D_M(t+h+s)
$$

and the reversed inequality with $M,N$ exchanged. For example, a deleted birth by $t$ has its own death by $t+h+s$. The marking implies $D(v)-D(u)\le O(v)-O(u)$ whenever $u\le v$. Apply this on $(t,t+h+s]$ for $M$ and $(t+s,t+h]$ for $N$. The Euler identities then yield

$$
 E_M(t)+O_N(t+s)\le E_N(t+h)+O_M(t+h+s).
$$

At $t=0$ these are exactly the lowered count tests on the two crossed lists. `HasEvents.matching` proves the interpolated estimate, `HasEvents.signed_bound` gives $2Kh$, and `HasEvents.one_parameter` gives $h+s$ when there is just one coordinate.

[SignedPresentation.lean](../src/III/SignedLean/SignedPresentation.lean) supplies a local linear algebra argument over any field. Assume the old generators surject onto the old space, include injectively among the enlarged generators, and commute with the transition map. Old relations vanish in the old space, and the new kernel of the generator map is covered by old relations and newly entering relations. Then `kernel_bound` bounds the transition kernel dimension by the dimension of the new relation domain. The proof extends a left inverse of the generator inclusion and maps the entering relation space onto a space containing the kernel. Given the identification of this kernel dimension with the number of deaths and a bound on new relations by the odd multiplicity at each death time, `Projection.of_steps` constructs the required marking from time-fibre injections.

## Coordinate runs and cancellation

[SignedRuns.lean](../src/III/SignedLean/SignedRuns.lean) defines a run end $y$ by the absence of a coordinate value in $(y,y+h]$. Moving upward at a nonterminal value consumes at least one strictly larger support value. This proves that each coordinate lies within $(n_k-1)h$ of its first run end, where $n_k$ counts the distinct joint values on that axis. Values separated by exactly $h$ remain in one run.

Rounding each coordinate up to its run end preserves all lower counts tested at run ends. [SignedCounts.lean](../src/III/SignedLean/SignedCounts.lean) proves a finite-support inversion lemma on any partial order. At a minimal point of discrepancy all strictly smaller multiplicities cancel. Equal lower counts at the occupied points therefore give equal fibres. Their bijections assemble to the desired equivalence. The lemma `match_runs_coord` even allows testing only the occupied rounded vectors.

[SignedCancellation.lean](../src/III/SignedLean/SignedCancellation.lean) retains the original coordinate supports when removing labels. Removed pairs at distance at most $h$ give identical contributions at every original run vector. In particular `cancel_equal_signed` permits cancelling equal original grades with different parity and gives the bound $2Kh$ with **the original $K$**. Labels are indexed by a disjoint sum of retained and discarded indices, with one common index type for the discarded pairs.

## Sharpness for the numerical estimates

[SignedSharp.lean](../src/III/SignedLean/SignedSharp.lean) gives examples for every $K=m+1\ge1$ and every finite coordinate set with two distinct coordinates. At tolerance one, put $L=2m+3$. On the first coordinate and one other coordinate use

$$
 A_0=(0,L),\quad B_0=(2m+1+s,L),\quad
 A_i=(2i,0),\quad B_i=(2i-1,0)\quad (1\le i\le m).
$$

Additional coordinates repeat the second coordinate. For $0\le s\le1$ lower only $B_0$ by $s\mathbf1$. At a low threshold the eligible regular entries use the identity pairing. At a high threshold a cyclic permutation compares the even and odd first coordinates. No tolerance below one passes the lowered count test. Every original matching moves $A_0$ by at least $2m+1+s$, and this cost is attained. The specialization at $s=0$ proves sharpness of the free list comparison on all normalized positive lines.

[SignedExtremal.lean](../src/III/SignedLean/SignedExtremal.lean) exchanges two matched pairs to ensure the largest projected times are paired. For every normalized positive line the exceptional right time lies between the maximum of the projected times of $A_0,A_m$ and that maximum plus $1+s$. All remaining projected births match within one. Equality in the length bound holds on the diagonal through $A_0$.

[SignedWitness.lean](../src/III/SignedLean/SignedWitness.lean) assembles the numerical event arrays for this family. The left input has $m+1$ even and one odd grade. The right input has $m$ even grades and no odd ones. The arrays allow coincident endpoints as a pair of spare entries. `Sharp.sharp_events` exhibits the exact ambient cost $2m+1+s$ under `HasEvents`. At $s=1$ this is $2K$.

## Scope

All objects in the matching statements are finite arrays, real thresholds, finite index types and local linear maps. The work does not construct multiparameter persistence modules, minimal free resolutions, barcode decompositions or their distances as suprema or infima. Theorems at a given tolerance assume the indicated inequalities or matching data. The derivation of the Euler and kernel identities from an actual restricted resolution, realization of the numerical sharp family by a module, the bounded-rectangle construction and the general lower bound after cancellation remain outside the formalization. No novelty or independent peer-review claim is made.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/SignedLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 12 source files, including any shared local dependencies.
