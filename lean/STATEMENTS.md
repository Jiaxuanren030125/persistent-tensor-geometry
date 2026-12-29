# Lean statements by manuscript

[How to review a claim](../REVIEW.md) · [All formal groups](README.md) · [Coverage notes](SCOPES.md) · [Machine-readable index](statements.json)

These 28 links locate selected declarations for 24 papers in 21 families. The name shown is the local declaration name at the indicated line. The source gives the namespace and all hypotheses. A module log records compilation and replay. An axiom report can be in a downstream audit file.

The paper links explain the claim and its relation to the cited problem. A formal statement may establish one direction, a single example or an algebraic step. No proportion of fully verified papers is inferred.

After [setting up Lean](../REPRODUCE.md#lean-and-kernel-replay), run the command under an entry from the repository root. Some inputs occur in several groups. The index gives a shortest containing group for each selected file.

## I.01 · Approximation gaps for the interleaving distance

[Manuscript](../preprints/I/01-Hardness/README.md) · [Family 031](../families/031.md)

The six-flag construction, its real shifts and its compatibility with the earlier TDA development are checked. The graph promise theorem and polynomial-time input construction remain external steps.

- [promised_gap](src/I/SixCompatibility.lean#L71) · [Module log](../evidence/lean/I/SixCompatibility.log)

~~~sh
python -B lean/replay.py I
~~~

## I.02 · Discontinuity of pruning on two finite bars

[Manuscript](../preprints/I/02-Pruning/README.md) · [Family 006](../families/006.md)

The two-bar coordinate model and the two distances are checked over arbitrary fields. General decomposition theory is separate.

- [exact_distances](src/I/TwoBars.lean#L1242) · [Module log](../evidence/lean/I/TwoBars.log)

~~~sh
python -B lean/replay.py I
~~~

## I.03 · Two rank questions on finite grids

[Manuscript](../preprints/I/03-GridRanks/README.md) · [Family 007](../families/007.md)

The four-vertex star, comparison and failure of isomorphism are checked. Priority for the linearization example is excluded.

- [counterexample](src/I/Multirank.lean#L230) · [Module log](../evidence/lean/I/Multirank.log)

~~~sh
python -B lean/replay.py I
~~~

## I.07 · Persistent operations over finite rings

[Manuscript](../preprints/I/07-SharedTests/README.md) · [Family 019](../families/019.md)

The mixed-product and common-kernel calculations include stability and dimension obstructions. The topological realizations require paper arguments.

- [joint_stability](src/I/Bridge.lean#L878) · [Module log](../evidence/lean/I/Bridge.log)

~~~sh
python -B lean/replay.py III/02
~~~

## I.08 · Integral witnesses and interleaving spaces

[Manuscript](../preprints/I/08-Arithmetic/README.md) · [Family 022](../families/022.md)

The multiplication gate and inverse identities are checked. The full realization of arbitrary schemes is a paper argument.

- [multiplication](src/I/ArithmeticGate.lean#L36) · [Module log](../evidence/lean/I/ArithmeticGate.log)

~~~sh
python -B lean/replay.py I
~~~

## I.14 · Graph cuts and metric transport

[Manuscript](../preprints/I/14-Transport/README.md) · [Family 054](../families/054.md)

The formal calculations cover couplings, optimal bijections and gap arithmetic. They do not implement the external hardness reduction as a Turing machine.

- [from_min_uncut](src/I/Transport.lean#L1806) · [Module log](../evidence/lean/I/Transport.log)

~~~sh
python -B lean/replay.py I
~~~

## II.01 · The cost of rectifying time phases

[Manuscript](../preprints/II/01-Phases/README.md) · [Family 025](../families/025.md)

The linked real-indexed witnesses have delays $(1,3-2/n,3-2/n)$. The general phase upper bound and finite CW realization are separate steps.

- [uniform_triple](src/III/01/RealPhases.lean#L136) · [Module log](../evidence/lean/III/01/RealPhases.log)

~~~sh
python -B lean/replay.py III/01
~~~

## II.02 · Homotopy rectification and its sharp bound

[Manuscript](../preprints/II/02-Triple/README.md) · [Family 025](../families/025.md)

Shares the real witnesses with II.01. Localization and sharp lower examples are formalized. The integer construction and the general upper bound require paper review.

- [no_factor](src/III/01/RealPhases.lean#L146) · [Module log](../evidence/lean/III/01/RealPhases.log)

~~~sh
python -B lean/replay.py III/01
~~~

## II.03 · The stable distance after changing fields

[Manuscript](../preprints/II/03-Universality/README.md) · [Family 026](../families/026.md)

The real field-extension gap has an explicit model. The classification of topologically realizable inputs is a separate paper argument.

- [primitive_separation](src/II/FieldGap.lean#L3049) · [Module log](../evidence/lean/II/FieldGap.log)

~~~sh
python -B lean/replay.py III/03
~~~

## II.13 · Bounded dimension and bounded lifetimes

[Manuscript](../preprints/II/13-LocalGaps/README.md) · [Family 031](../families/031.md)

The algebraic gap and local linear constraints are checked. The passage from those equations to every planar grade is a paper argument.

- [ring_algebra_gap](src/II/CyclicPorts.lean#L1959) · [Module log](../evidence/lean/II/CyclicPorts.log)

~~~sh
python -B lean/replay.py II
~~~

## II.30 · Stable metrics from integrated return errors

[Manuscript](../preprints/II/30-ReturnLoss/README.md) · [Family 043](../families/043.md)

The return-error argument and the common-summand formula are checked in their respective concrete models. They use separate encodings.

- [rank_repair](src/II/ReturnLoss.lean#L594) · [Module log](../evidence/lean/II/ReturnLoss.log)

~~~sh
python -B lean/replay.py II
~~~

## II.32 · Mass, stabilization and a tensor action

[Manuscript](../preprints/II/32-Stabilization/README.md) · [Family 044](../families/044.md)

The analytic limit and maximality use explicit comparison laws. Complementary-time estimates and parts of the refinement argument are checked separately. The later uniform inverse bound needs paper review.

- [stabilized_raw_formula](src/II/StabilizedCost.lean#L1443) · [Module log](../evidence/lean/II/StabilizedCost.log)

~~~sh
python -B lean/replay.py III/02
~~~

## III.01 · Sharp rank-exact Betti counts

[Manuscript](../preprints/III/01-Cubic/README.md) · [Family 002](../families/002.md)

The formal comparison gives the planar cubic upper bound for the specified free presentation and right-minimal covers. The published categorical identification uses external results. The exact maximum and higher-dimensional sharpness require paper review.

- [cubic_comparison](src/III/CellularLean/Bridge/BOOS.lean#L94) · [Module log](../evidence/lean/III/CellularLean/Bridge/BOOS.log)
- [real_cubic](src/III/CellularLean/CellResult.lean#L107) · [Module log](../evidence/lean/III/CellularLean/CellResult.log)

~~~sh
python -B lean/replay.py III/CellularLean
~~~

## III.03 · Betti and matching distances

[Manuscript](../preprints/III/03-Signed/README.md) · [Family 003](../families/003.md)

The matching, parity correction and finite witnesses are checked. The passage from resolutions to the event data and the realization by modules remain on paper.

- [match_of_countShift](src/III/SignedLean/SignedMatching.lean#L154) · [Module log](../evidence/lean/III/SignedLean/SignedMatching.log)
- [signed_bound](src/III/SignedLean/SignedEvents.lean#L224) · [Module log](../evidence/lean/III/SignedLean/SignedEvents.log)

~~~sh
python -B lean/replay.py III/SignedLean
~~~

## III.04 · From hooks to rectangles

[Manuscript](../preprints/III/04-Hooks/README.md) · [Family 004](../families/004.md)

The descent implication, gap examples and direct sharpness on a specified list are checked. The general list-length and classification results require paper review.

- [hooks_to_rectangles](src/III/HookLean/HookDescent/Diagrams.lean#L446) · [Module log](../evidence/lean/III/HookLean/HookDescent/Diagrams.log)

~~~sh
python -B lean/replay.py III/HookLean
~~~

## III.05 · Convex interval stability

[Manuscript](../preprints/III/05-Convex/README.md) · [Family 001](../families/001.md)

The planar convex counterexample and exact compact gap are formalized using the earlier matrix theorem. Smoothing and computational assertions lie outside this proof.

- [exact_compact_gap](src/III/ConvexLean/ConvexCompact.lean#L125) · [Module log](../evidence/lean/III/ConvexLean/ConvexCompact.log)
- [botnan_lesnick_9_2_false](src/III/ConvexLean/ConvexStability.lean#L142) · [Module log](../evidence/lean/III/ConvexLean/ConvexStability.log)

~~~sh
python -B lean/replay.py III/ConvexLean
~~~

## III.06 · Comparison on equal-rank windows

[Manuscript](../preprints/III/06-Tight/README.md) · [Family 011](../families/011.md)

The tight-window pseudometric, comparisons and candidate delays are covered in the formal model. The bit complexity of a complete implementation is a separate issue.

- [dW_critical](src/III/TightLean/TightWindows.lean#L1829) · [Module log](../evidence/lean/III/TightLean/TightWindows.log)

~~~sh
python -B lean/replay.py III/TightLean
~~~

## III.10 · Precompactness and sampling scales

[Manuscript](../preprints/III/10-Compact/README.md) · [Family 046](../families/046.md)

The one-parameter compact counterexample is checked, including the translated samples. The two-parameter family and positive criteria have separate arguments.

- [line_theorem](src/III/CompactLean/Compact.lean#L1245) · [Module log](../evidence/lean/III/CompactLean/Compact.log)

~~~sh
python -B lean/replay.py III/CompactLean
~~~

## III.13 · Tensor order and reconstruction

[Manuscript](../preprints/III/13-Orbit/README.md) · [Family 037](../families/037.md)

The matrix orbit bounds and identification costs use the formal algebraic hypotheses. The persistence realizations require additional arguments.

- [irreducible_ground_lower](src/III/OrbitLean/OrbitBound.lean#L2690) · [Module log](../evidence/lean/III/OrbitLean/OrbitBound.log)

~~~sh
python -B lean/replay.py III/OrbitLean
~~~

## III.17 · Fixed tests for hidden operators

[Manuscript](../preprints/III/17-Frames/README.md) · [Family 038](../families/038.md)

Recovery uses a specified hitting property. The matrix nonvanishing theorem and its characteristic hypotheses are external.

- [uniform_adjoin](src/III/09/FixedObservation.lean#L515) · [Module log](../evidence/lean/III/09/FixedObservation.log)

~~~sh
python -B lean/replay.py III/09
~~~

## III.25 · Testing isomorphism by matrix ranks

[Manuscript](../preprints/III/25-Radical/README.md) · [Family 039](../families/039.md)

The joined construction reaches the quiver arrays and two explicit rank queries. Complexity bounds for the algorithms are separate claims.

- [query_iff](src/III/JoinedLean/Arrays.lean#L102) · [Module log](../evidence/lean/III/JoinedLean/Arrays.log)

~~~sh
python -B lean/replay.py III/JoinedLean
~~~

## III.30 · Rectangles with prescribed corners

[Manuscript](../preprints/III/30-FourBox/README.md) · [Family 032](../families/032.md)

The constraint masks, varying pairing, integer corners and exact thresholds are checked in the supplied encoding. Polynomial runtime and complexity classifications need paper review.

- [one_pairing](src/III/CoordLean/OnePairing.lean#L134) · [Module log](../evidence/lean/III/CoordLean/OnePairing.log)

~~~sh
python -B lean/replay.py III/CoordLean
~~~

## III.31 · Hardness for planar rectangles

[Manuscript](../preprints/III/31-PlaneBoxes/README.md) · [Family 032](../families/032.md)

The formal rectangle comparisons cover endpoints and costs. The constant relative gap uses a separate reduction in the paper.

- [plane_real](src/III/RectLean/Rectangles.lean#L954) · [Module log](../evidence/lean/III/RectLean/Rectangles.log)

~~~sh
python -B lean/replay.py III/RectLean
~~~

## III.42 · Ranks without repeated spaces

[Manuscript](../preprints/III/42-Trees/README.md) · [Family 008](../families/008.md)

The tests recover finite sums of thin diagrams in the indicated field models. Binary inputs may use a four-element test field. The integration argument and query lower bounds require paper review.

- [rank_complete_gt_two](src/III/SelectorLean/SelectorComplete.lean#L22) · [Module log](../evidence/lean/III/SelectorLean/SelectorComplete.log)
- [rank_complete_binary](src/III/SelectorLean/SelectorFour.lean#L27) · [Module log](../evidence/lean/III/SelectorLean/SelectorFour.log)

~~~sh
python -B lean/replay.py III/SelectorLean
~~~
