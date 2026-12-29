# Integrated return loss in Lean

> [Proof group II](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

[Source](../src/II/ReturnLoss.lean) · [Mathematical paper](../../preprints/II/30-ReturnLoss/paper.tex) · Namespace `TensorTDA.R2.ReturnLoss`

This is an independent, standalone formalization of the integrated error, composition and repair arguments. Its only imports are mathlib modules. It uses the actual product order on `Fin d → ℝ`, the translation adding the same real number to every coordinate, and Lebesgue volume. An object of `Diagram d C` specifies a fibre, an arrow for every comparable pair, and identity and composition laws in the mathlib category `C`. A `Shifted` map satisfies the naturality equations on all comparable grades. Every feasible comparison includes a proof of both returns and nonnegative delay.

## Statements checked

| Quantity | Exact Lean statements |
|---|---|
| Transport of a return along an arrow and a longer delay | `back_natural`, `back_weaken`, `repair_at` |
| Product Lebesgue volume and charge of a failed return | `box_volume`, `lintegral_box_le`, `repair` |
| Repair without assuming a minimizer | `repair_of_loss`, `rank_repair` |
| Recovery of the infimal interleaving distance | `distance_le_root`, `distance_eq_iInf_root`, `rank_root_formula` |
| Concrete linear rank as a contractive charge | `rankCharge_finite`, `rankCharge_contractive` |
| Composition and perturbation of endpoints | `defect_chain`, `total_chain`, `loss_subadditive`, `loss_shift_both`, `loss_mono`, `loss_symm` |
| The metric family | `penalty_self`, `penalty_symm`, `penalty_triangle`, `penalty_triangle_rank`, `penalty_le`, `penalty_mono` |
| Zero classes and the supremum over finite positive weights | `penalty_lower`, `penalty_zero_iff`, `distance_eq_iSup_penalty` |
| Uniform additive gap, exact line threshold and plane bound | `penalty_gap`, `penalty_line`, `penalty_plane` |

In one parameter $D_w=d_I$ for every real $w\ge1/2$. In two parameters the formal upper error bound is

$$
D_w\le d_I\le D_w + \frac{1}{16w} \qquad (w>0).
$$

These statements are over the extended nonnegative reals and use no subtraction of infinities. They come from the general argument that any nonnegative constants $w,e$ with $z\le w(2z)^d +e$ on nonnegative reals imply $d_I\le D_w+e$.

## Meaning of the formal result

For every positive integer dimension, the infimum of the delay plus half the positive real root of the infimal total loss is exactly the extended interleaving distance. The root is taken of order equal to the number of parameters. If the loss at delay $a$ is strictly below $(2b)^d$, a comparison at $a+b$ exists. In the proof, one correct return anywhere in the box from $p$ through $p+2b\mathbf 1$ suffices at its corner after increasing the delay. The volume calculation produces the constant $1/2$.

The weighted distance $D_w$ uses the unrooted loss. It has the same zero classes as interleaving distance for every positive finite weight. Its supremum over these weights equals the full interleaving distance, including the case of infinite distance. All infima and suprema use extended nonnegative real numbers. No existence of a minimizing pair of maps is postulated.

For $C=\mathrm{ModuleCat}(K)$, with any field $K$, the cost is the rank of the difference map. An infinite-dimensional image costs infinity. On finite targets the code proves equality to the ordinary finite rank of the range. The composition proof works more generally for a parallel-arrow charge satisfying the triangle inequality, decreasing under precomposition and postcomposition, vanishing on equality, and at least one on inequality. Such charges need not come from elementwise tests.

## Boundaries

The lower Lebesgue integral gives the extended integral used here and agrees with the ordinary nonnegative integral for measurable error functions. The repair and recovery proofs use only monotonicity of that integral. The additive composition inequality and the resulting triangle and endpoint bounds explicitly require the measurable-error hypotheses recorded in `Regular` and `Measured`. The formalization does not infer these hypotheses from a supplied finite grid. In the paper they hold for its step inputs since the error functions are constant on the finitely many refined cells.

The categorical repair result here starts with natural pairs. The code does not prove that zero interleaving distance yields isomorphic modules on any particular subcategory. That separation result can be supplied separately. The paper's preliminary proposition about arbitrary non-natural assignments, sharpness examples, finite grid attainment, common summands, weighted barcode matching, counting claims, and applications to geometric data remain separate mathematical statements. No comparison with a user-defined Lean persistence library or formal proof of priority is asserted.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py II
~~~

This note concerns one file of the Volume II group. The command checks the six files together in the published order. See the [formalization guide](../SCOPES.md) for the boundary of each argument.
