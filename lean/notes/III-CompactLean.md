# Compact real persistence modules with infinitely many lattice samples

> [Proof group III/CompactLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

## Result

[Compact.lean](../src/III/CompactLean/Compact.lean) proves the one-parameter counterexample from the project plan over every field. All statements are in the namespace `PTG.Compact`. The full field, real grade line, vector spaces, structure maps, natural transformations, direct limits and interleaving distance occur in the formalization.

**Main theorem.** The result `line_theorem` constructs a compact family indexed by all binary sequences. The fibres have dimension at most one. Every member has unbounded support above. Distinct sequences have positive interleaving distance. At the unit lattice the set of ordinary isomorphism classes of the smoothed lower envelopes is in bijection with binary sequence space. The theorem `necessity_false` explicitly negates the claimed implication from compact closure to finitely many such classes at every scale.

**Stronger conclusion.** The result `simultaneous_counterexample` uses a single compact family obtained by allowing one common translation of all bars in each member, within the fixed interval `[-1,5]`. For **every** real phase $z$, **every** spacing $s>0$, and **every** smoothing length $0<h\le 1$, the samples on $z+s\mathbb Z$ have uncountably many isomorphism classes. The family is fixed before these three choices. The subfamily witnessing failure may depend on the lattice. The result `every_fine_scale` recovers the original equal-spacing and equal-smoothing test simultaneously for every $0<\delta\le1$. The result `metric_counterexample` proves the translated statement directly in the extended metric quotient, allowing an arbitrary choice of representative of every zero-distance class.

## Construction and verification

The comparison is with [Bauer, Gusel and Scoccola, arXiv:2603.12049v1](https://arxiv.org/abs/2603.12049v1), especially Proposition 1.3, Definitions 2.6 and 2.11, and Proposition 4.29. The line example appears in [III.10](../../preprints/III/10-Compact/paper.tex).

Lean indices start at zero. Put $c_i=4(i+1)$ and $e_i=2^{-i-5}$. Bit `true` gives the interval $[c_i-e_i,c_i+3/2)$, while bit `false` gives $[c_i+e_i,c_i+3/2)$.

* `barcode_iso` identifies the coordinate construction with the countable direct sum of the single interval modules. Disjointness gives the rank bound and q-tameness.
* `interleaved_iff` proves equivalence with the usual pair of shifted natural transformations and both return identities. `interleave_bits_iff` characterizes all admissible delays. The exact distance of two distinct sequences is $2e_i$ at their first different bit by `cost_first`. The map from the compact product of the bit spaces is continuous. `metric_copy` also gives a closed embedding into the metric quotient.
* `lower` uses mathlib's `Module.DirectLimit` over all real grades strictly below the current one. `obsIso_iff_nested` compares the strict-pair definition with the nested-interval equations. `obsIso_iff_lower` proves equivalence with natural isomorphism of these lower envelopes. `ObsIso.sample` gives descent to observable classes.
* `sample` constructs the image diagram for the uncentred map from the lower envelope at $p$ to the lower envelope at $p+\delta$, then restricts to $\delta\mathbb Z$. `sample_pfd` proves pointwise finite dimension for q-tame inputs. `sampled_rank` gives exactly one or zero at $c_i$ according to the bit. `sampled_iso_iff` and `sampleBijection` concern ordinary natural isomorphism classes of the entire integer-indexed diagrams.
* `common_ball` places the whole original family inside the open ball of radius one half about any of its members. `lower_middle` and `shared_factor` give the actual common shifted middle with the return factorization on lower envelopes. The two outside maps can depend on the sequence. The image can therefore detect every bit despite the shared middle. `local_failure` proves uncountably many samples in every positive-radius neighbourhood relative to this family.

## Why one family defeats every translated lattice

For a fixed lattice set $d(i,n)=z+sn-c_i$. The allowed translations for a pair $(i,n)$ form the closed interval of radius $e_i/2$ about $d(i,n)$. Choose a first pair with centre in $[0,4)$. By the elementary Dirichlet approximation theorem in mathlib, there exist $k>0$ integral and $m\in\mathbb Z$ with $|sm-4k|<e_i/4$. Replacing the pair by $(i+k,n+m)$ moves its centre by less than $e_i/4$ and reduces its radius to at most $e_i/4$. Compact nested intervals yield a single translation aligning infinitely many different bars. This is `align`.

On each aligned site the smoothing reads the corresponding bit for every $0<h\le1$. In fact `robust_detect` proves that the nonzero-versus-zero test survives an arbitrary perturbation of interleaving distance strictly below $\min(h/4,e_i/2)$. Thus changing a representative by distance zero cannot erase any tested bit. The theorem `all_lattices` embeds binary sequence space in the resulting set of sample classes.

## Scope

The formalization targets the necessity direction for the specified preprint version. It proves no general separation, completeness or decomposition theorem for q-tame modules. The observable-class argument needs only a pseudo-extended metric. The separate extended metric quotient proof works for every section of the quotient map, whose existence is verified in `representatives`. The examples have unbounded support. The bounded-support higher-dimensional example, sufficiency, separability, and the proposed repair criteria are outside this file. No claim about priority or subsequent revisions follows from this check.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/CompactLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 1 source file.
