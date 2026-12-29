# Which statements were checked in Lean?

Use the [ordered source catalogue](README.md) for file-level counts. The [declaration register](modules.json) identifies printed dependency reports and direct imports. A successful kernel replay checks the compiled local declarations against their imports. It does not check that a formal definition is the intended scientific definition. A printed dependency report need not be a theorem, and covering an intermediate step does not verify an article.

The local formal project pins Lean 4.32.0 and mathlib at commit 81a5d257c8e410db227a6665ed08f64fea08e997. The reports list no dependencies beyond subsets of propext, Classical.choice and Quot.sound. The 38 earlier public support modules are identified separately.

## Planar Betti growth

[III.01](../preprints/III/01-Cubic/paper.pdf) addresses the full Betti table, before alternating cancellation. Start with [Bridge.BOOS](src/III/CellularLean/Bridge/BOOS.lean) and the [CellularLean](notes/III-CellularLean.md) note.

* The real grade plane has a single extra greatest point, with zero fibre there. The labels of a hook have effective death equal to their join. Surviving labels are counted with multiplicity.
* In [CellResult](src/III/CellularLean/CellResult.lean), the declaration TensorTDA.Cell.real_cubic starts with a homogeneous matrix, constructs a rank-exact hook resolution and compares right-minimal resolutions by covers. For a bound B on the number of generators plus relations it gives the estimate 6B³.
* TensorTDA.Cell.cubic_comparison in Bridge.BOOS accepts a free presentation of the target. For any finite set of ordinary degrees containing 0 and 1, the sum of their ordinary label counts supplies B. It also proves that the greatest relative count is attained on degrees 0, 1 and 2.
* [CubicLean](notes/III-CubicLean.md) proves two-coordinate splitting and the diagonal quotient. Its original finite_source_growth is conditional on the ordinary product resolution budget. The later planar cellular argument supplies that input and transfers to the real plane.

For the published formulation one still identifies the article’s minimal ordinary terms and relative covers with the concrete formal inputs. Existence and uniqueness in the literature use the cited projective description. This is not a reimplementation of the entire source paper. The asymptotic construction in arbitrary dimension and the full planar extremal formula are separate obligations.

A separate result in [PlanarFourFlags](src/III/FlagLean/PlanarFourFlags.lean) bounds the sum of local first homology dimensions by the field coefficient times the binomial coefficient (r+1 choose 3). Its binary version gives coefficient one. See [FlagLean](notes/III-FlagLean.md) for the local cube model. The Euler identity, full resolution-to-cube equivalence, extra terminal term and attaining families are outside this particular theorem.

## Width-one rank tests

[III.42](../preprints/III/42-Trees/paper.pdf) separates finite sums of thin diagrams. Its results on integration, the fixed orbit formula and the star query lower bound are paper proofs.

[ThinLean](notes/III-ThinLean.md) · [ThinSplit](src/III/ThinLean/ThinSplit.lean). In the finite field case of cardinality greater than two, the formal variables are finite thin scalar diagrams with identity and composition on a finite poset. The code compares unpadded test maps and actual natural linear isomorphisms. It permits disconnected and zero summands.

[SelectorLean](notes/III-SelectorLean.md) · [SelectorRecovery](src/III/SelectorLean/SelectorRecovery.lean). The infinite-field argument uses linear independence of subspace indicators and column constraints. Its final extension accepts arbitrary finite sums of thin scalar diagrams. The algebraic formulation and field assumptions appear in the linked note.

For the combined result see [SelectorComplete](src/III/SelectorLean/SelectorComplete.lean) and [SelectorFour](src/III/SelectorLean/SelectorFour.lean). Theorems rank_complete_gt_two and rank_complete_extension concern actual natural isomorphisms in the coordinate encoding. A test field of four elements suffices for binary inputs. A ground-field proof in every binary pattern is a stronger question.

## Signed Betti comparison

[III.03](../preprints/III/03-Signed/paper.pdf) uses the lower-orthant comparison formalized in [SignedMatching](src/III/SignedLean/SignedMatching.lean). In particular match_of_countShift takes two finite lists and shifted count inequalities at every grade. It produces a bijection with the stated free bound. The code also checks the parity correction, event inequalities, local presentation estimates, cancellation upper bound and explicit numerical witnesses. The realization of the complete lists by modules and the passage from a persistence resolution to all those data remain paper arguments. See [SignedLean](notes/III-SignedLean.md) for the current encoding.

## Volume III and formal continuations of earlier papers

| Paper | Group or note | Scope and remaining steps |
|---|---|---|
| [III.04](../preprints/III/04-Hooks/paper.pdf) | [HookLean](notes/III-HookLean.md) | Arbitrary algebraic sums, intrinsic quotient, hook-to-rectangle descent, a counterexample to the printed converse, exact gap families and direct sharpness on the specified hook list. The optimal list-length theorem, planar triple classification and full family-closure criterion need independent paper review. |
| [III.05](../preprints/III/05-Convex/paper.pdf) | [ConvexLean](notes/III-ConvexLean.md) | Exact convex and compact planar counterexamples in the encoding of the real plane, including all barcode choices. Uses the earlier matrix input. The analytic smoothing and computational assertions are outside this check. |
| [III.06](../preprints/III/06-Tight/paper.pdf) | [TightLean](notes/III-TightLean.md) | Tight-window pseudometric, comparisons, scalar and repetition invariance, exact candidate delays and examples. The notation dW in Lean refers to the paper’s window distance. The bit-complexity analysis remains on paper. |
| [III.10](../preprints/III/10-Compact/paper.pdf) | [CompactLean](notes/III-CompactLean.md) | An actual compact one-parameter family with uncountably many smoothed samples, including the quantified translations. The new two-parameter example and positive compactness criteria remain separate. |
| [II.01](../preprints/II/01-Phases/paper.pdf) · [II.02](../preprints/II/02-Triple/paper.pdf) · [III.09](../preprints/III/09-Middle/paper.pdf) | [01](notes/III-01.md) | Localization of whole diagrams of spaces, group extraction, actual real-indexed examples with distances (1, 3−2/n, 3−2/n). These are distinct from the new (1,1,3−1/d) examples in Middle. |
| [II.32](../preprints/II/32-Stabilization/paper.pdf) · [III.41](../preprints/III/41-DirectInverse/paper.pdf) | [02](notes/III-02.md) | Interpolation and refinement of common auxiliary costs on bounded finite grids. The moving-lattice lower estimate of III.41 and the continuum measure arguments are separate. |
| [II.03](../preprints/II/03-Universality/paper.pdf) · [II.04](../preprints/II/04-Windows/paper.pdf) | [03](notes/III-03.md) | Extension-of-scalars reflection, q-tame switch elimination and the application of the field-gap example. This does not formalize the topological universality classification. |
| [III.13](../preprints/III/13-Orbit/paper.pdf) · [III.14](../preprints/III/14-OrbitGrowth/paper.pdf) | [OrbitLean](notes/III-OrbitLean.md) | Matrix polynomial orbit bounds and fixed or adaptive identification costs under the precise algebraic hypotheses. The passage to each persistence realization is an extra step. |
| [III.17](../preprints/III/17-Frames/paper.pdf) | [09](notes/III-09.md) | Word length for an operator algebra and conditional recovery assuming the stated hitting property. The external nonvanishing theorem and its characteristic conditions are not re-proved. |
| [III.25](../preprints/III/25-Radical/paper.pdf) | [07](notes/III-07.md) | Cyclic Frobenius lifting and the commutator quotient. |
| [III.25](../preprints/III/25-Radical/paper.pdf) | [08](notes/III-08.md) | Finite-algebra radical, corners and splitting. |
| [III.25](../preprints/III/25-Radical/paper.pdf) | [JoinedLean](notes/III-JoinedLean.md) | The joined calculation reaches quiver arrays and two explicit rank queries over a finite field. No assertion that all runtime or parallel reductions are formalized. |
| [III.30](../preprints/III/30-FourBox/paper.pdf) · [III.31](../preprints/III/31-PlaneBoxes/paper.pdf) | [ClauseLean](notes/III-ClauseLean.md) | A two-sided constrained-inverse criterion over arbitrary fields for the specified incidence masks. |
| [III.30](../preprints/III/30-FourBox/paper.pdf) · [III.31](../preprints/III/31-PlaneBoxes/paper.pdf) | [RectLean](notes/III-RectLean.md) | The real-graded rectangle comparison, endpoint tests and cost alternatives in the supplied representation. |
| [III.30](../preprints/III/30-FourBox/paper.pdf) | [CoordLean](notes/III-CoordLean.md) | Three-literal input, integer corners, a single varying pairing, exact interleaving thresholds and the common bottleneck value. The proof of polynomial runtime and complexity-class reductions is on paper. The constant relative gap in III.31 uses a separate reduction. |

## Volume II

The following source notes describe the six modules of the second volume. Some are also inputs to third-volume proofs.

* [CommonMass](src/II/CommonMass.lean) · [Mathematical scope](notes/II-CommonMass.md)
* [CyclicPorts](src/II/CyclicPorts.lean) · [Mathematical scope](notes/II-CyclicPorts.md)
* [FieldGap](src/II/FieldGap.lean) · [Mathematical scope](notes/II-FieldGap.md)
* [PhaseMarks](src/II/PhaseMarks.lean) · [Mathematical scope](notes/II-PhaseMarks.md)
* [ReturnLoss](src/II/ReturnLoss.lean) · [Mathematical scope](notes/II-ReturnLoss.md)
* [StabilizedCost](src/II/StabilizedCost.lean) · [Mathematical scope](notes/II-StabilizedCost.md)

## Volume I

* [ShortInverse](src/I/ShortInverse.lean) · Six explicit subspace flags, comparison at every real shift, exact short pairs, attained distance, promise cases, chain restrictions, generalized ranks, fixed grid and Koszul dimensions. The graph promise theorem and extraction of finite matrix inputs in polynomial time are external mathematical steps.
* [SixCompatibility](src/I/SixCompatibility.lean) · Comparison to the existing TDA project, including the relation of common erosion neighbours to interleavings in the monic setting and equality for the indecomposable examples. Depends on the author's earlier public Lean library.
* [TwoBars](src/I/TwoBars.lean) · The two-bar coordinate model over arbitrary fields. Candidate submodules are arbitrary linear subspaces. Both extrema defining pruning, the entire feasible sets and the two real distances are covered. This does not formalize the general decomposition theorem.
* [Transport](src/I/Transport.lean) · Normalization, costs for arbitrary couplings, bijective optimal witnesses, optimizer rigidity, low-order samples, a Euclidean realization and gap arithmetic. No Turing-machine composition with the external source was checked here.
* [Multirank](src/I/Multirank.lean) · Four-element star, strict disjoint comparison and failure of isomorphism. No claim that the linear configuration had no antecedent.
* [Bridge](src/I/Bridge.lean) · Transport of mixed products and common kernels, stability and dimension obstructions. Explicit topological realizations remain on paper.
* [Marginals](src/I/Marginals.lean) · Low-order marginal separation, parity examples and thresholds. Combinatorial trade bounds have prior literature.
* [ArithmeticGate](src/I/ArithmeticGate.lean) · Multiplication gate, two block-inverse identities, partial products and permutation obstruction. The universal scheme and the noncommutative amplification are not formally certified by these identities.
* [ShortLaurent](src/I/ShortLaurent.lean) · Coefficient-level Toeplitz lemma for the separate integral genus-three construction.

## External inputs

The [source map](../sources/README.md) separates mathematics cited by the articles from the local Lean development. A pinned upstream record may cover only part of a manuscript. This edition provides no general certification of arithmetic conjectures, physical existence statements, software complexity or priority.
