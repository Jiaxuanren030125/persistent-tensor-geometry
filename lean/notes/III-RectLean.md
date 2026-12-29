# Real-graded box sums and constrained inverses

> [Proof group III/RectLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

29 December 2026 · Lean namespace `RectCI`

[Rectangles.lean](../src/III/RectLean/Rectangles.lean) proves the geometric step of the four-coordinate reduction. For every field, two finite sums of box indicators with a common region on each side admit an ordinary interleaving at a given nonnegative delay exactly when their directed endpoint masks admit two inverse matrices. The two sides may have different label types and different common grades. In finite dimension the same equivalence holds with a threshold on the extended infimum distance. Free generators, bounded half-open rectangles, mixed upper faces, repeated boxes under distinct labels, and empty boxes are covered by the general certificate.

[RectCritical.lean](../src/III/RectLean/RectCritical.lean) gives a finite list of possible distances, a cardinality bound, a half-integrality result for integer inputs, and a counterexample to imposing full inverse equations without the common-region hypothesis.

## How to use the four-coordinate result

For integer `R` with $R\ge0$, let $p:X\to\mathbb Z^4$ and $q:Y\to\mathbb Z^4$ have entries in $[0,3R]$. Both finite label types carry decidable equality. The free generator `free4 z` has real birth $z$. The planar rectangle `plane R z` is


$$
[z_0,8R+8+z_2)\times[z_1,8R+8+z_3).
$$


Every rectangle contains $(3R,3R)$ and its translates through $2(R+1)$. The rectangles remain fixed while the tested delay varies. Write $A$ with rows $Y$ and columns $X$, and $B$ with rows $X$ and columns $Y$.

| Declaration | Conclusion |
|---|---|
| `free4_real`, `plane_real` | For all $0\le t\le R+1$, $d_I\le t$ iff $AB=I_Y$, $BA=I_X$ have a solution with $A_{yx}\ne0\Rightarrow q_y\le p_x+t$ and $B_{xy}\ne0\Rightarrow p_x\le q_y+t$. |
| `free4_iff`, `plane_iff` | At $t=R$, the right side uses the original integer comparisons. |
| `free4_gap`, `plane_gap` | Infeasibility of those integer masks implies $d_I\ge R+1$, including exclusion of every real delay below that bound. |
| `plane_free4` | The two actual families give identical fixed-delay decisions throughout $[0,R+1]$. |
| `folded_iff_free`, `folded_distance_iff_free` | The block split from $2n$ free coordinates to $n$ box coordinates works at any scale with the indicated common regions. |

The free results `free_iff` and `free_integer_iff` do not require any range bound. The four-dimensional wrappers accept the same positional arguments as the planar versions. The `InversePair` predicate uses the same argument order and expression as `PTG.Clause.InversePair` in [ClauseMasks.lean](../src/III/ClauseLean/ClauseMasks.lean). The downstream [exact distance bridge](../src/III/CoordLean/ExactDistances.lean) uses the real-threshold versions. The local verification below imports no clause or coordinate module.

## What is formalized

The grading poset is the full coordinate product $D\to\mathbb R$. A label $i$ has a lower corner $l_i$ and a set of axes with finite upper faces $u_i$. Membership requires $l_i\le p$ and $p_d<u_{i,d}$ on each bounded axis. Every other axis is unbounded above. The dummy upper value on an unbounded axis has no effect. A label with empty support contributes the zero indicator.

At grade $p$, `Fiber` is the subspace of vectors supported on the active labels. For $p\le q$, `move` projects the vector onto the labels active at $q$. Theorems `move_id` and `move_comp` prove the structure laws. The singleton statements `scalarEquiv`, `scalar_move` and `scalar_dead` give the field with identity maps on the support and zero elsewhere. The linear equivalence `sumEquiv` commutes with the direct sum of all singleton maps by `sumEquiv_natural`. Distinct labels always yield distinct summand coordinates even when their supports coincide.

A `Natural` has a genuine linear map on every fiber and a commutative square on every comparable pair of grades. `Interleaved` requires nonnegative delay and both `Returns` equations with the actual twice-shifted structure maps. The distance `dI` uses the infimum in $[0,\infty]$, so an empty set of interleaving delays gives infinity.

### Arbitrary lists

For a source box $b$ and target $c$, `Box.Arrow` tests


$$
 l_c\le l_b+t,\qquad
 b\text{ bounded on }d\ \Longrightarrow\
 c\text{ bounded on }d\ \text{and}\ u_{c,d}\le u_{b,d}+t.
$$


All scalar shifts in vector expressions are diagonal. `Box.Permitted` also checks that the source is alive at its own birth and the target is alive at the translated source birth. The equivalence `naturalEquiv` classifies shifted natural maps by matrices supported on this exact single-entry mask. The proof reads each column at birth. If a target persists past a source upper face, moving one coordinate to that excluded face forces the column entry to vanish. For the reverse construction `Supported.induce` uses matrix multiplication followed by projection, and proves naturality even when a structure map crosses a death.

The finite certificate `interleaved_iff_test` only needs `Box.Arrow` in each direction. At a live final coordinate, a nonzero two-step contribution from a live source forces the intermediate coordinate to be live. Its lower bound comes from the forward arrow and its upper bounds come from the backward arrow. This is `composite_live`. Thus an invisible extra matrix entry cannot change an observed product.

The product $BA$ needs only the equations


$$
 (BA)_{ik}=\mathbf1_{i=k}
 \quad\text{whenever}\quad
 l_{k,d}+2t<u_{i,d}\text{ for every bounded axis of }i.
$$


There is a symmetric test on $AB$. The strict comparison exempts a target at equality with its death. If the target lower comparison fails or the source is empty, every product term at a tested entry already vanishes and the entry is off diagonal. Testing at the source birth suffices since a coordinate surviving at any later comparable grade also passes the upper test at that birth. This gives `returns_iff_test` with no regularity or overlap assumption on the lists.

For finite $D$, `interleaved_right` transfers any feasible witness sufficiently close above a given nonnegative threshold to the threshold. A single finite family of directed weak comparisons and return strict comparisons controls the transfer independently of the chosen field elements. Consequently `dI_le_iff` and `distance_iff_test` hold even over infinite fields. For a fixed finite field and explicit rational coordinates this yields a polynomial-size certificate checked by endpoint comparisons and two matrix products. That bit-complexity observation is a mathematical consequence of the formal criterion. No machine model of NP is encoded here.

### When full inverses are valid

The hypothesis `Full U p t` requires every box of one family to contain $p$ and $p+2t$. Testing a return there sees the whole identity matrix. Conversely a full product identity supplies every required entry. Theorems `interleaved_iff_inverse` and `distance_iff_inverse` use a separate such grade for each family. In the free case a finite family of births always has an upper bound.

The formal counterexample `separated_squares` compares the singleton lists $[0,1)^2$ and $[3,4)^2$. Their distance over any field is $1/2$. At that scale both returns are zero, while the forward endpoint mask forbids every nonzero coefficient. Full inverse equations would reject a valid interleaving.

## Finite candidate distances

For $m=|X|$, $n=|Y|$, $d=|D|$, `candidates_card` gives at most $1+(m^2+4mn+n^2)d$ candidate scales. The list contains zero, cross-list differences of lower faces and of paired finite upper faces in both directions, and half differences of an upper face and a birth on the same list. Negative candidates may be ignored. Rounding down to the last candidate preserves feasibility by `interleaved_at_candidate`. The theorem `distance_cases` gives infinity or an attained nonnegative candidate. With integer finite faces, `integer_distance` gives infinity or a nonnegative half-integer. This proof uses the exact return tests, with no restriction to a common region.

## Interpretation

The local mathematical task comes from [the box calculation](../../supplements/Boxes.md), sections 1 and 3. The coordinate model generalizes the local upset conventions of ModulesBasic, ModulesSum and Modules. Only mathlib and the local first module are Lean dependencies. The SAT reduction, coordinate inequalities, running-time model, priority and external review lie outside this verification.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/RectLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 2 source files, including any shared local dependencies.
