# Width-one separation by subspace selectors

> [Proof group III/SelectorLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

The entry module is [SelectorFour](../src/III/SelectorLean/SelectorFour.lean). It combines the infinite-field argument and field-extension results here with the coordinate model and finite-field proof in [ThinLean](III-ThinLean.md). The target is [Trees, Section 5](../../preprints/III/42-Trees/paper.tex).

## Checked statements

In `TensorTDA.Thin.Diagram`, let the poset and the two summand families be finite. Each summand is specified by occupied vertices and scalar structure maps satisfying identity and composition. A probe uses one coefficient for each vertex identity and cover, shared across all summands. The conclusion is natural isomorphism of the sums over the original field. The input summands may repeat, be disconnected or be empty.

* [rank_complete_infinite](../src/III/SelectorLean/SelectorComplete.lean) proves equivalence with equality of every ground-field probe rank over any infinite field.
* `rank_complete_gt_two` includes finite fields of size greater than two using the finite counting argument in `ThinLean`.
* `rank_complete_extension` allows any embedding into a test field with more than two elements. `rank_complete_ratFunc` uses a single indeterminate. [rank_complete_binary](../src/III/SelectorLean/SelectorFour.lean) uses the four-element field for input over `ZMod 2`. Whether the two-element field itself always suffices is left open.

## Proof and scope

`SelectorBasis` isolates a maximal subspace in a finite relation using Mathlib's finite-union avoidance lemma. The family of rational-valued indicators is independent even in infinite dimension. A left inverse to the linear combination map extends the prescribed functional to all rational-valued functions. Only its values on the span are used in the calculation.

For a nonzero target $h$, a finite-dimensional constraint space $W$ and a linear map $A$, [SelectorStep](../src/III/SelectorLean/SelectorStep.lean) proves

$$
L_h\big(y\mapsto \dim(W\cap\ker(y\circ A))\big)
= \mathbf 1_{h\in A(W)}
= \dim(W\cap A^{-1}(Kh))-\dim(W\cap \ker A).
$$

Here $y$ is a linear form and $L_h(\mathbf 1_U)=\mathbf 1_{U\subseteq h^\perp}$. [SelectorIterate](../src/III/SelectorLean/SelectorIterate.lean) composes those differences pointwise in the remaining variables. `SelectorRows` and `SelectorRank` work row by row on the original matrix kernel, transposing the convention in the manuscript. Each dual variable gives one coefficient on each incident edge. A missing edge kills the term. Otherwise connectedness forces a solution with one zero image to vanish. The surviving dimension is the indicator of invertible row and column scaling.

`SelectorSeparation` proves rational linear independence of rank functions on distinct connected scaling classes, with arbitrary index type. `SelectorRecovery` recovers repeated components and passes to the actual vertex spaces. `SelectorDescent` uses representatives of ground-scalar orbits to descend scalar intertwiners. `SelectorTransfer` extends arbitrary natural changes of basis, including those mixing summands. `SelectorFields` and `SelectorComplete` combine these with the connected splitting in `ThinSplit`.

The formal model uses chosen scalar coordinates. It does not formalize the conversion from an arbitrary category-theoretic presentation to this model. The selector is noncomputable. Search bounds for unknown types, the signed formula and later sections are outside this verification.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/SelectorLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 31 source files, including any shared local dependencies.
