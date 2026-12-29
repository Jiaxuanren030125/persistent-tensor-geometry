# Common summands and zero-delay loss in Lean

> [Proof group II](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

[Lean source](../src/II/CommonMass.lean) · [Article](../../preprints/II/30-ReturnLoss/paper.tex) · namespace `TensorTDA.R2.CommonMass`

This is a stand-alone verification of the common-summand formula in §4 of *Integrated return errors in multiparameter persistence*. It also proves the asserted exact small-weight law on bounded-support real step grids. The coefficient field is arbitrary. Only mathlib is imported.

## Scope of the statements

On a preordered set, `Diagram` contains a finite-dimensional vector space at every point and a linear map for every comparability, satisfying both functor laws. An `Arrow` is a family of linear maps satisfying naturality for all those arrows. A `Split` contains both natural maps of a retraction, and `Shared` gives splittings of the *same* diagram into both inputs. `Universal` means that every such shared object splits into it, with no canonical choice of these embeddings required.

For any finite preorder and any nonnegative real cell weights the main formula is


$$
  \min_{f:M\to N,\ g:N\to M}
    \sum_i a_i\left(\operatorname{rank}(1-g_i f_i)+
              \operatorname{rank}(1-f_i g_i)\right)
     =\operatorname{mass}_a(M)+\operatorname{mass}_a(N)
                -2\operatorname{mass}_a(C).
$$


Here $C$ is a universal common direct summand. One explicit choice of comparison maps through $C$ minimizes both rank errors at every individual vertex and for every weight vector simultaneously. The same pair minimizes both return-error image ranks on **every arrow**, a strengthening separate from the basic mass equality.

| Result | Lean entry points |
|---|---|
| Splitting an arbitrary comparison's stabilized return image through both inputs | `Arrow.fitting`, `Arrow.image_shared`, `fitting_bound`, `regularization` |
| Existence and attainment for weighted mass, independent of any decomposition theorem | `massSet_finite`, `attained_formula`, `common_mass_formula` |
| Cancellation and universal common summand | `Atom.detect`, `Atom.common_ret`, `Atom.cancel`, `Atom.avoid`, `universal_exists`, `Universal.unique` |
| Simultaneous optimization for every nonnegative weight vector | `Universal.minimal`, `simultaneous_formula` |
| Existence of indecomposable decompositions and their intrinsic multiplicities | `decomp_exists`, `Decomp.count_spec`, `Decomp.count_unique` |
| Exact minimum of the two multiplicities, for every indecomposable isomorphism type | `Universal.count_min`, `intersection_formula`, `Rect.intersection_formula` |
| All natural pairs on the real product order, full Lebesgue volume, finite cut sets including exterior cells | `Grid.lift_descend`, `Grid.integrated_formula`, `Rect.measurable_cell`, `Rect.real_grid_formula`, `Rect.real_grid_attainment` |
| Small positive weights, with an explicit minimizing comparison at delay zero | `Rect.short_exists`, `Rect.strip_estimate`, `Rect.small_weight`, `Rect.same_optimum` |
| Minimum error at each *fixed* nonnegative real delay, including over infinite fields | `Rect.rankErr_stamp`, `Rect.fixed_finite`, `Rect.fixed_minimum` |
| Simultaneous minima for the rank invariants of the two error-image modules at zero delay | `edge_power_estimate`, `Universal.edge_exact`, `Universal.all_edges` |

## Main proof steps

**Regularization.** Given any opposing natural pair, let $T=gf$. Select $n>0$ large enough that $\ker T_i^n$ and $\operatorname{im}T_i^n$ are complementary at all vertices. This uses the mathlib Fitting lemma, with a common exponent obtained by finiteness. Put $E=T^n$ and $U=\operatorname{im}E$. The restriction $L=E|_U$ is invertible. On the first input use the inclusion of $U$ and the retraction $L^{-1} E$. On the other input use the inclusion through $fT^{n-1}$, then retract by applying $g$, the first retraction, and $L^{-1}$. All maps are natural. Fixed vectors lie in $U$, and the two fixed spaces are identified by $f,g$. Rank-nullity gives the lower bound even for maps mixing all summands.

**Multiplicity.** A smallest nonzero shared summand $A$ is indecomposable. Its endomorphisms satisfy an invertibility dichotomy by Fitting. Two embeddings of $A$ in the same object admit a retraction of one copy that is invertible on the other. This gives cancellation of $A$. A summand containing no copy of $A$ splits into the complement of $A$. Inductively the construction splits off a smallest shared summand, finds a universal summand of the two complements, and reassembles the product. For any decomposition list, the count of a given indecomposable $A$ is at least $m$ exactly when $A^{\oplus m}$ splits off. The count for $C$ is thus the smaller of the two input counts. No Krull–Schmidt assertion is assumed as an extra axiom.

**Transition ranks.** Write $u=M[i,j]$, $T=gf$ and $E_j=1-T_j$. Telescoping $u-uT_i^n$ shows that $\operatorname{im}u$ is contained in the sum of $\operatorname{im}(E_j u)$ and $\operatorname{im}(uT_i^n)$. At a Fitting exponent the second rank is at most the arrow rank in $C$. For the comparison through $C$, the error and preserved images are disjoint and contained in $\operatorname{im}u$, giving equality. Thus the minimum error-image rank on this arrow is $\operatorname{rank}u-\operatorname{rank}C[i,j]$. Exchange $M,N$ for the other minimum. The proof is simultaneous over all comparable pairs.

**Real grids.** On each coordinate real line, encode a point by the cuts less than or equal to it. Coordinates may have distinct finite sets of arbitrary real cuts. This gives the left-closed step convention including both tails. The model uses diagrams pulled back by this cell map. Every natural transformation on all real grades descends to the finite diagram, by comparing a point and its representative at a common upper bound inside the cell. Even arbitrary shared retracts over real space have no larger dimensions than the pullback of $C$. The integrated version uses nonnegative extended integrals and actual Lebesgue volume on `Fin d → ℝ`. The grid sum identities prove the required measurability and integration formula. With one bounded-support endpoint the common mass is finite, so subtraction is legitimate. The additive identity remains true without that bound.

**Weights near zero.** For both inputs supported in one bounded box $B=\prod_j[l_j,u_j]$, let $r$ bound the sum of fibre dimensions. Choose a sufficiently short delay $a$ so that the representative of every cell stays in that cell under one shift. Reading the maps there gives a zero-delay comparison. At any grade whose double shift does not cross a cut its errors have ranks at most those of the delayed comparison. All remaining contributions occur in slabs at grid cuts. In particular the formal proof gives the bound


$$
 \mathcal L_0(M,N) \le U_a(f,g) +
   a\sum_j 2r\left|S_j\right|\prod_{k\ne j}(u_k-l_k)_+
$$


for every such natural pair, where $S_j$ is the cut set on axis $j$. This gives $D_w=w\mathcal L_0$ for all sufficiently small positive $w$. No existence of a minimizing family for arbitrary positive weights is assumed here.

## Boundaries

This development has its own concrete types for diagrams, linear arrows and shifted pairs. It does not import the companion `ReturnLoss.lean` or claim a verified equivalence between the two Lean encodings. Grid cells use a common finite list of cuts per axis for the two inputs. The statement in terms of indecomposable lists concerns decompositions on that finite grid. The integrated statement also optimizes over all common retracts of the actual real pullbacks. The file proves fixed-delay attainment and attainment of the delay-plus-cost optimum at small weights. Attainment over *all delays for an arbitrary fixed weight*, matching on intervals, and counting algorithms are separate paper claims.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py II
~~~

This note concerns one file of the Volume II group. The command checks the six files together in the published order. See the [formalization guide](../SCOPES.md) for the boundary of each argument.
