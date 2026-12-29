# Four flags in Lean

> [Proof group III/FlagLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

**The finite predecessor-cube inequality is proved.** The main declaration is [planar_four_flags](../src/III/FlagLean/PlanarFourFlags.lean), in the namespace `TensorTDA.Flag`. It addresses Lemma “Four flags” in [Cubic.tex](../../preprints/III/01-Cubic/paper.tex), including the transfer from the lifted coordinate module to the image-intersection module. This directory is self-contained apart from the root Lean toolchain and Mathlib.

## Exact statement

Let $k$ be any field. Let $I$ be the finite set of $r$ relation labels and $B$ the finite set of generator labels. Take any linear map $A:k^I\to k^B$. Give the relations two target grades $x,y$ and the generators two source grades $u,v$, each valued in a finite linear order. All grades may have ties. Put

$$
Y_b=k^{\{i:x_i\le b_1,\ y_i\le b_2\}},\qquad
U_a=k^{\{j:u_j\le a_1,\ v_j\le a_2\}},\qquad
L(a,b)=A(Y_b)\cap U_a.
$$

Here coordinate subspaces consist of functions vanishing outside the indicated sets. A lower corner replaces the weak inequalities by strict inequalities on exactly the lowered axes. With this convention even the first grades and empty label sets are covered. The theorem gives

$$
  \sum_{a,b}\dim_k H_1(C_\bullet(L;a,b))
  \le c_k {r+1\choose 3}, \qquad
  c_k=\begin{cases}1 & |k|=2,\\2&\text{otherwise}.\end{cases}
$$

The more general `image_four_flags` allows arbitrary source subspaces in a finite-dimensional codomain. Each source step has a predecessor contained in that step and containing all earlier steps. Its dimension jump can be arbitrary.

[FlagDifferential.lean](../src/III/FlagLean/FlagDifferential.lean) proves that the boundary space is the image of the signed differential on the six unordered pairs. At $i<j$ the map sends $z$ to $\iota_jz-\iota_iz$. The cycle space is the space of four neighbour tuples with sum zero. The declarations `boundaries_are_cycles` and `imageBeta_signed` verify the subspace inclusion and identify `imageBeta` with the dimension of this exact quotient.

## Main proof steps

| Lean source | Verified content |
|---|---|
| [FlagCube](../src/III/FlagLean/FlagCube.lean), [FlagGeometry](../src/III/FlagLean/FlagGeometry.lean), [FlagPencil](../src/III/FlagLean/FlagPencil.lean) | For any finite nonempty family of forms on a finite-dimensional space, `homology_formula` gives zero if a form vanishes or the normal rank differs from two. Otherwise it gives $q-2$, where $q$ counts distinct kernels. |
| [FlagField](../src/III/FlagLean/FlagField.lean) | `four_bound` and `four_sharp` give the sharp local coefficient over every field. In the binary case the normal span has just three nonzero vectors. Explicit witnesses use the forms $y,x,x+y,x+ty$ on a plane. |
| [FlagJump](../src/III/FlagLean/FlagJump.lean), [FlagRows](../src/III/FlagLean/FlagRows.lean) | `fourth_jump` proves the rank increases from one to two and the last form lies in the span of the first three. Monotonicity permits at most one contributing fourth position. Distinct positive third positions inject by dimension into $[2,\dim Y_b]$. |
| [FlagCharge](../src/III/FlagLean/FlagCharge.lean), [FlagGrid](../src/III/FlagLean/FlagGrid.lean), [FlagSteps](../src/III/FlagLean/FlagSteps.lean), [FlagExact](../src/III/FlagLean/FlagExact.lean) | The target maxima recover the ordered pair of labels. Charging another selected label gives an injection into pairs and triples. The proof constructs cutting forms from the actual thin flag steps and proves the refined-grid bound. |
| [FlagAmbient](../src/III/FlagLean/FlagAmbient.lean), [FlagSplit](../src/III/FlagLean/FlagSplit.lean), [FlagLocal](../src/III/FlagLean/FlagLocal.lean) | A direct subspace argument proves that splitting one coarse interval cannot decrease the sum of the two new multiplicities. The modular law bounds the classes lost to the enlarged upper boundary space by the lower homology. |
| [FlagCost](../src/III/FlagLean/FlagCost.lean), [FlagRefine](../src/III/FlagLean/FlagRefine.lean), [FlagTarget](../src/III/FlagLean/FlagTarget.lean), [FlagProduct](../src/III/FlagLean/FlagProduct.lean), [FourFlags](../src/III/FlagLean/FourFlags.lean) | A maximal chain refines each source flag. A lexicographic order breaks target ties. The interval comparison applies to all four axes, proving `four_flags_arbitrary`. |
| [FlagImage](../src/III/FlagLean/FlagImage.lean), [FlagTransport](../src/III/FlagLean/FlagTransport.lean), [PlanarFourFlags](../src/III/FlagLean/PlanarFourFlags.lean) | The transfer proves equality of the first multiplicities on the image and lifted cubes. This completes the bound for $L$. |

Two details matter in the transfer. The pair space on the image side is $A(H_i\cap H_j)$ for the lifted neighbours $H_i,H_j$. Replacing it by $A(H_i)\cap A(H_j)$ can lose homology. A lifted image cycle has sum in the kernel of $A$, and subtracting that sum in one source slot makes it a cycle. Every cycle mapped to zero is a sum of differences with that same slot. This proves equality without using resolution theory.

## Scope

[finite_expression](../src/III/FlagLean/FlagDifferential.lean) additionally proves $\dim\operatorname{im} A+2\sum\dim H_1\le r+2c_k{r+1\choose3}$. The Lean development stops at predecessor cubes and this numerical expression. It leaves the identification with minimal-resolution Betti numbers, the Euler identity for the resolution, the terminal grade, and the global lower constructions to separate arguments. Local sharpness alone does not prove the full planar maximum.

[verify.py](../../checks/III/research/FlagLean/verify.py) is an independent finite regression test using standard Python. It enumerates all 722 two-by-two matrices over the prime fields of orders 2, 3 and 5 on crossed two-label grids. Each field attains its local bound. It also checks 120 seeded grids allowing ties and an example in which replacing the true pair corner by the intersection of its two image neighbours changes the total from one to zero. The finite checks are separate from the universal Lean proof.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/FlagLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 22 source files, including any shared local dependencies.
