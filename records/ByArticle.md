# Evidence by article

This is a navigation aid. A link may cover one lemma or example. A dash means no direct link is assigned in this table. Related proof steps can occur in earlier manuscripts or other modules. Use the [formal scope](../lean/SCOPES.md), [individual records](../CONTRIBUTIONS.md) and [reproduction instructions](../REPRODUCE.md) to check coverage. Tests for shared constructions can appear more than once. The number of links is not a proof count.

## Volume I

| Article | Lean entry points | Finite checks |
|---|---|---|
| [I.01 · Hardness](../preprints/I/01-Hardness/paper.pdf) | [ShortInverse](../lean/src/I/ShortInverse.lean) · [SixCompatibility](../lean/src/I/SixCompatibility.lean) | [gap](../checks/I/checks/gap.py) |
| [I.02 · Pruning](../preprints/I/02-Pruning/paper.pdf) | [TwoBars](../lean/src/I/TwoBars.lean) | [two_bars](../checks/I/checks/two_bars.py) |
| [I.03 · GridRanks](../preprints/I/03-GridRanks/paper.pdf) | [Multirank](../lean/src/I/Multirank.lean) | [grid_ranks](../checks/I/checks/grid_ranks.py) · [certify](../checks/I/english/examples/grid/certify.py) |
| [I.04 · ContinuumRanks](../preprints/I/04-ContinuumRanks/paper.pdf) | — | [check_jordan](../checks/I/checks/check_jordan.py) · [slices](../checks/I/checks/slices.py) |
| [I.05 · Recovery](../preprints/I/05-Recovery/paper.pdf) | — | [planar_pair](../checks/I/checks/planar_pair.py) |
| [I.06 · ExplicitSites](../preprints/I/06-ExplicitSites/paper.pdf) | — | [tetrahedron](../checks/I/checks/tetrahedron.py) |
| [I.07 · SharedTests](../preprints/I/07-SharedTests/paper.pdf) | [Bridge](../lean/src/I/Bridge.lean) | [moments](../checks/I/checks/moments.py) |
| [I.08 · Arithmetic](../preprints/I/08-Arithmetic/paper.pdf) | [ArithmeticGate](../lean/src/I/ArithmeticGate.lean) | [joint_arithmetic](../checks/I/checks/joint_arithmetic.py) |
| [I.09 · ArithmeticGap](../preprints/I/09-ArithmeticGap/paper.pdf) | — | — |
| [I.10 · Projections](../preprints/I/10-Projections/paper.pdf) | — | [projection](../checks/I/checks/projection.py) · [projection_review](../checks/I/checks/projection_review.py) |
| [I.11 · ZeroDistance](../preprints/I/11-ZeroDistance/paper.pdf) | — | — |
| [I.12 · EndpointAndSampling](../preprints/I/12-EndpointAndSampling/paper.pdf) | — | — |
| [I.13 · Gaussian](../preprints/I/13-Gaussian/paper.pdf) | — | — |
| [I.14 · Transport](../preprints/I/14-Transport/paper.pdf) | [Transport](../lean/src/I/Transport.lean) | [transport](../checks/I/checks/transport.py) |
| [I.15 · ProjectiveTests](../preprints/I/15-ProjectiveTests/paper.pdf) | — | — |
| [I.16 · Algorithms](../preprints/I/16-Algorithms/paper.pdf) | — | — |
| [I.S01 · RepeatedGrades](../preprints/I/S01-RepeatedGrades/paper.pdf) | — | — |
| [I.S02 · CupPartitions](../preprints/I/S02-CupPartitions/paper.pdf) | — | [partition_metric](../checks/I/checks/partition_metric.py) · [partition_mixed](../checks/I/checks/partition_mixed.py) · [partition_simplex](../checks/I/checks/partition_simplex.py) · [probe](../checks/I/english/examples/parts/probe.py) |
| [I.S03 · RipsSpectrum](../preprints/I/S03-RipsSpectrum/paper.pdf) | — | [tiny](../checks/I/english/examples/rips/tiny.py) · [full_pair](../checks/I/english/examples/rips/full_pair.py) · [linear](../checks/I/english/examples/rips/linear.py) |
| [I.S04 · AnalyticClouds](../preprints/I/S04-AnalyticClouds/paper.pdf) | — | [alt_analytic](../checks/I/checks/alt_analytic.py) · [alt_analytic_cell](../checks/I/checks/alt_analytic_cell.py) · [alt_analytic_metric](../checks/I/checks/alt_analytic_metric.py) · [clouds/check](../checks/I/english/examples/clouds/check.py) |
| [I.S05 · DegreeRips](../preprints/I/S05-DegreeRips/paper.pdf) | — | [probe](../checks/I/english/examples/degree/probe.py) |
| [I.S06 · PruningGrowth](../preprints/I/S06-PruningGrowth/paper.pdf) | — | [replay](../checks/I/english/examples/growth/replay.py) |
| [I.S07 · PruningComplexity](../preprints/I/S07-PruningComplexity/paper.pdf) | — | [ctest](../checks/I/english/examples/pc/ctest.py) |
| [I.S08 · Staircodes](../preprints/I/S08-Staircodes/paper.pdf) | — | [er/verify](../checks/I/english/examples/er/verify.py) |
| [I.S09 · SevenPoints](../preprints/I/S09-SevenPoints/paper.pdf) | — | [beers/recheck](../checks/I/english/examples/beers/recheck.py) |
| [I.S10 · Circumspheres](../preprints/I/S10-Circumspheres/paper.pdf) | — | [variants](../checks/I/english/examples/circum/variants.py) · [radii](../checks/I/audits/beers-ref/radii.py) |

## Volume II

| Article | Lean entry points | Finite checks |
|---|---|---|
| [II.01 · Phases](../preprints/II/01-Phases/paper.pdf) | [PhaseMarks](../lean/src/II/PhaseMarks.lean) · [RealPhases](../lean/src/III/01/RealPhases.lean) · [Audit](../lean/src/III/01/Audit.lean) | [phases](../checks/II/checks/phases.py) · [phase_test](../checks/II/finalcheck/Phases/phase_test.py) |
| [II.02 · Triple](../preprints/II/02-Triple/paper.pdf) | [PhaseMarks](../lean/src/II/PhaseMarks.lean) · [RealPhases](../lean/src/III/01/RealPhases.lean) · [Audit](../lean/src/III/01/Audit.lean) | [Triple/verify](../checks/II/articles/Triple/verify.py) · [asymmetric](../checks/II/review/factor3/asymmetric.py) · [staggered](../checks/II/review/factor3/staggered.py) · [twoports](../checks/II/review/factor3/twoports.py) · [homotopy/check](../checks/II/review/homotopy/check.py) · [extra](../checks/II/review/homotopy/extra.py) |
| [II.03 · Universality](../preprints/II/03-Universality/paper.pdf) | [FieldGap](../lean/src/II/FieldGap.lean) | [profiles](../checks/II/audits/universality/profiles.py) · [strips](../checks/II/audits/universality/strips.py) · [triple](../checks/II/audits/universality/triple.py) |
| [II.04 · Windows](../preprints/II/04-Windows/paper.pdf) | — | [check_windows](../checks/II/finalcheck/Windows/check_windows.py) |
| [II.05 · RipsLifts](../preprints/II/05-RipsLifts/paper.pdf) | — | [gh-universal/check](../checks/II/audits/gh-universal/check.py) |
| [II.06 · Simultaneous](../preprints/II/06-Simultaneous/paper.pdf) | — | — |
| [II.07 · SizeBounds](../preprints/II/07-SizeBounds/paper.pdf) | — | [witness_size](../checks/II/checks/witness_size.py) · [strip_check](../checks/II/review/size/strip_check.py) · [size/verify](../checks/II/review/size/verify.py) |
| [II.08 · Lattice](../preprints/II/08-Lattice/paper.pdf) | — | [Lattice/verify](../checks/II/articles/Lattice/verify.py) |
| [II.09 · Dimension](../preprints/II/09-Dimension/paper.pdf) | — | [Dimension/verify](../checks/II/articles/Dimension/verify.py) |
| [II.10 · Dichotomy](../preprints/II/10-Dichotomy/paper.pdf) | — | — |
| [II.11 · Small](../preprints/II/11-Small/paper.pdf) | — | [thick](../checks/II/articles/Small/thick.py) · [Small/verify](../checks/II/articles/Small/verify.py) · [Small/check](../checks/II/finalcheck/Small/check.py) · [four](../checks/II/finalcheck/Small/four.py) |
| [II.12 · Words](../preprints/II/12-Words/paper.pdf) | — | [Words/verify](../checks/II/articles/Words/verify.py) · [verify_cloud](../checks/II/articles/Words/verify_cloud.py) · [verify_matrices](../checks/II/articles/Words/verify_matrices.py) |
| [II.13 · LocalGaps](../preprints/II/13-LocalGaps/paper.pdf) | [CyclicPorts](../lean/src/II/CyclicPorts.lean) | [localgaps/verify](../checks/II/review/localgaps/verify.py) · [windows](../checks/II/review/localgaps/windows.py) |
| [II.14 · Width](../preprints/II/14-Width/paper.pdf) | — | [Width/verify](../checks/II/articles/Width/verify.py) |
| [II.15 · PresentationPaths](../preprints/II/15-PresentationPaths/paper.pdf) | — | [paths](../checks/II/audits/present/paths.py) · [triples](../checks/II/audits/present/triples.py) · [present/verify](../checks/II/audits/present/verify.py) · [path_stress](../checks/II/review/present/path_stress.py) · [stress](../checks/II/review/present/stress.py) |
| [II.16 · Staircase](../preprints/II/16-Staircase/paper.pdf) | — | [geometry](../checks/II/articles/Staircase/geometry.py) · [Staircase/verify](../checks/II/articles/Staircase/verify.py) |
| [II.17 · Quadratic](../preprints/II/17-Quadratic/paper.pdf) | — | [count](../checks/II/articles/Quadratic/count.py) · [Quadratic/verify](../checks/II/articles/Quadratic/verify.py) |
| [II.18 · RankFibres](../preprints/II/18-RankFibres/paper.pdf) | — | [check_frames](../checks/II/articles/RankFibres/check_frames.py) · [check_mask](../checks/II/articles/RankFibres/check_mask.py) · [RankFibres/verify](../checks/II/articles/RankFibres/verify.py) |
| [II.19 · Progressions](../preprints/II/19-Progressions/paper.pdf) | — | [Progressions/verify](../checks/II/articles/Progressions/verify.py) |
| [II.20 · Primes](../preprints/II/20-Primes/paper.pdf) | — | [torsion](../checks/II/articles/Primes/torsion.py) · [Primes/verify](../checks/II/articles/Primes/verify.py) |
| [II.21 · Selmer](../preprints/II/21-Selmer/paper.pdf) | — | [Selmer/verify](../checks/II/articles/Selmer/verify.py) |
| [II.22 · Precision](../preprints/II/22-Precision/paper.pdf) | — | [checks](../checks/II/articles/Precision/checks.py) · [cut_adaptive](../checks/II/articles/Precision/cut_adaptive.py) · [cut_budget](../checks/II/articles/Precision/cut_budget.py) |
| [II.23 · Cochains](../preprints/II/23-Cochains/paper.pdf) | — | [verify_cochains](../checks/II/articles/Cochains/verify_cochains.py) · [rips_square](../checks/II/threads/06/rips_square.py) · [06/verify](../checks/II/threads/06/verify.py) |
| [II.24 · JointRadon](../preprints/II/24-JointRadon/paper.pdf) | — | [sheaves/verify](../checks/II/audits/sheaves/verify.py) |
| [II.25 · InversePersistence](../preprints/II/25-InversePersistence/paper.pdf) | — | [barcode_check](../checks/II/audits/inverse/barcode_check.py) · [polyhedral](../checks/II/audits/inverse/polyhedral.py) · [inverse/verify](../checks/II/audits/inverse/verify.py) |
| [II.26 · Inclusion](../preprints/II/26-Inclusion/paper.pdf) | — | [verify_bounds](../checks/II/articles/Inclusion/verify_bounds.py) · [verify_incidence](../checks/II/articles/Inclusion/verify_incidence.py) · [fibre](../checks/II/finalcheck/Inclusion/fibre.py) · [independent](../checks/II/finalcheck/Inclusion/independent.py) |
| [II.27 · Graphs](../preprints/II/27-Graphs/paper.pdf) | — | [check_line](../checks/II/articles/Graphs/checks/check_line.py) · [run_line](../checks/II/articles/Graphs/checks/run_line.py) · [stress](../checks/II/articles/Graphs/checks/stress.py) · [validate](../checks/II/articles/Graphs/checks/validate.py) · [verify_costs](../checks/II/articles/Graphs/checks/verify_costs.py) |
| [II.28 · LowDimension](../preprints/II/28-LowDimension/paper.pdf) | — | [lowdim/verify](../checks/II/audits/lowdim/verify.py) · [test_cuts](../checks/II/review/plane/test_cuts.py) · [test_plane](../checks/II/review/plane/test_plane.py) |
| [II.29 · WitnessShapes](../preprints/II/29-WitnessShapes/paper.pdf) | — | — |
| [II.30 · ReturnLoss](../preprints/II/30-ReturnLoss/paper.pdf) | [CommonMass](../lean/src/II/CommonMass.lean) · [ReturnLoss](../lean/src/II/ReturnLoss.lean) | [return_loss](../checks/II/checks/return_loss.py) · [test_loss](../checks/II/lab/test_loss.py) |
| [II.31 · Line](../preprints/II/31-Line/paper.pdf) | — | [check_hardness](../checks/II/articles/Line/check_hardness.py) · [check_trees](../checks/II/articles/Line/check_trees.py) · [reconstruct](../checks/II/articles/Line/reconstruct.py) · [test_line](../checks/II/articles/Line/test_line.py) · [exact_checks](../checks/II/review/line/exact_checks.py) · [hardness](../checks/II/review/line/hardness.py) |
| [II.32 · Stabilization](../preprints/II/32-Stabilization/paper.pdf) | [StabilizedCost](../lean/src/II/StabilizedCost.lean) | [Stabilization/check](../checks/II/finalcheck/Stabilization/check.py) · [check_signed](../checks/II/finalcheck/Stabilization/check_signed.py) · [test_stabilization](../checks/II/lab/test_stabilization.py) |
| [II.33 · Nilpotence](../preprints/II/33-Nilpotence/paper.pdf) | — | — |
| [II.34 · TreeCounts](../preprints/II/34-TreeCounts/paper.pdf) | — | [check_signs](../checks/II/articles/TreeCounts/check_signs.py) · [deck_checks](../checks/II/articles/TreeCounts/deck_checks.py) · [TreeCounts/verify](../checks/II/articles/TreeCounts/verify.py) |

## Volume III

| Article | Lean entry points | Finite checks |
|---|---|---|
| [III.01 · Cubic](../preprints/III/01-Cubic/paper.pdf) | [Bridge.BOOS](../lean/src/III/CellularLean/Bridge/BOOS.lean) · [CellResult](../lean/src/III/CellularLean/CellResult.lean) · [CubicBound](../lean/src/III/CubicLean/CubicBound.lean) · [PlanarFourFlags](../lean/src/III/FlagLean/PlanarFourFlags.lean) | [FlagModuli/verify](../checks/III/lab/FlagModuli/verify.py) · [Flags/verify](../checks/III/lab/Flags/verify.py) · [FlagLean/verify](../checks/III/research/FlagLean/verify.py) · [CubicRef/check](../checks/III/review/CubicRef/check.py) · [check_cube](../checks/III/review/CubicRef/check_cube.py) · [check_gadget](../checks/III/review/CubicRef/check_gadget.py) · [check_rigidity](../checks/III/review/CubicRef/check_rigidity.py) · [CubicSharp/verify](../checks/III/review/CubicSharp/verify.py) |
| [III.02 · Simplices](../preprints/III/02-Simplices/paper.pdf) | — | [CubicRef/check](../checks/III/review/CubicRef/check.py) · [check_cube](../checks/III/review/CubicRef/check_cube.py) · [check_gadget](../checks/III/review/CubicRef/check_gadget.py) · [check_rigidity](../checks/III/review/CubicRef/check_rigidity.py) |
| [III.03 · Signed](../preprints/III/03-Signed/paper.pdf) | [SignedMatching](../lean/src/III/SignedLean/SignedMatching.lean) · [SignedEvents](../lean/src/III/SignedLean/SignedEvents.lean) · [SignedWitness](../lean/src/III/SignedLean/SignedWitness.lean) | [BettiPairs/verify](../checks/III/lab/BettiPairs/verify.py) · [LayeredBetti/verify](../checks/III/lab/LayeredBetti/verify.py) · [SignedLean/examples](../checks/III/research/SignedLean/examples.py) · [BettiExtreme/verify](../checks/III/review/BettiExtreme/verify.py) |
| [III.04 · Hooks](../preprints/III/04-Hooks/paper.pdf) | [HookDescent.Diagrams](../lean/src/III/HookLean/HookDescent/Diagrams.lean) · [HookDescent.Family](../lean/src/III/HookLean/HookDescent/Family.lean) · [HookDescent.Sharpness](../lean/src/III/HookLean/HookDescent/Sharpness.lean) · [HookDescent.Audit](../lean/src/III/HookLean/HookDescent/Audit.lean) | [check_cells](../checks/III/research/HookLean/check_cells.py) |
| [III.05 · Convex](../preprints/III/05-Convex/paper.pdf) | [ConvexCompact](../lean/src/III/ConvexLean/ConvexCompact.lean) | [Convex/verify](../checks/III/review/Convex/verify.py) |
| [III.06 · Tight](../preprints/III/06-Tight/paper.pdf) | [TightWindows](../lean/src/III/TightLean/TightWindows.lean) · [Third](../lean/src/III/TightLean/Third.lean) | [windows/verify](../checks/III/lab/windows/verify.py) · [check_slices](../checks/III/review/Tight/check_slices.py) · [Tight/verify](../checks/III/review/Tight/verify.py) |
| [III.07 · Slices](../preprints/III/07-Slices/paper.pdf) | — | [Slices/verify](../checks/III/research/Slices/verify.py) |
| [III.08 · Bands](../preprints/III/08-Bands/paper.pdf) | — | [Bands/verify](../checks/III/research/Bands/verify.py) |
| [III.09 · Middle](../preprints/III/09-Middle/paper.pdf) | — | [MiddleAlgebra/check](../checks/III/review/MiddleAlgebra/check.py) · [06/verify](../checks/III/threads/06/verify.py) |
| [III.10 · Compact](../preprints/III/10-Compact/paper.pdf) | [Compact](../lean/src/III/CompactLean/Compact.lean) | — |
| [III.11 · Hilbert](../preprints/III/11-Hilbert/paper.pdf) | — | [hilbert/verify](../checks/III/lab/hilbert/verify.py) |
| [III.12 · Global](../preprints/III/12-Global/paper.pdf) | — | [Global/verify](../checks/III/research/Global/verify.py) |
| [III.13 · Orbit](../preprints/III/13-Orbit/paper.pdf) | [OrbitBound](../lean/src/III/OrbitLean/OrbitBound.lean) | [orbit/verify](../checks/III/lab/orbit/verify.py) · [OrbitLean/verify](../checks/III/research/OrbitLean/verify.py) · [OrbitReview/verify](../checks/III/research/OrbitReview/verify.py) |
| [III.14 · OrbitGrowth](../preprints/III/14-OrbitGrowth/paper.pdf) | — | [OrbitGrowth/verify](../checks/III/research/OrbitGrowth/verify.py) |
| [III.15 · Adaptation](../preprints/III/15-Adaptation/paper.pdf) | — | [Adaptation/verify](../checks/III/research/Adaptation/verify.py) |
| [III.16 · Hierarchy](../preprints/III/16-Hierarchy/paper.pdf) | — | [Hierarchy/verify](../checks/III/research/Hierarchy/verify.py) · [square_check](../checks/III/review/Hierarchy/square_check.py) |
| [III.17 · Frames](../preprints/III/17-Frames/paper.pdf) | [FixedObservation](../lean/src/III/09/FixedObservation.lean) | [Frames/check](../checks/III/review/Frames/check.py) |
| [III.18 · Symmetry](../preprints/III/18-Symmetry/paper.pdf) | — | [Symmetry/verify](../checks/III/research/Symmetry/verify.py) · [diagnostic](../checks/III/review/Symmetry/diagnostic.py) |
| [III.19 · Orders](../preprints/III/19-Orders/paper.pdf) | — | [Orders/verify](../checks/III/research/Orders/verify.py) |
| [III.20 · Margins](../preprints/III/20-Margins/paper.pdf) | — | [Margins/verify](../checks/III/research/Margins/verify.py) |
| [III.21 · Grouping](../preprints/III/21-Grouping/paper.pdf) | — | [Grouping/verify](../checks/III/research/Grouping/verify.py) · [Grouping/audit](../checks/III/review/Grouping/audit.py) · [binary_line](../checks/III/review/Grouping/binary_line.py) · [height](../checks/III/review/Grouping/height.py) |
| [III.22 · Jets](../preprints/III/22-Jets/paper.pdf) | — | [Jets/verify](../checks/III/research/Jets/verify.py) |
| [III.23 · FixedSigns](../preprints/III/23-FixedSigns/paper.pdf) | — | [FixedSigns/verify](../checks/III/research/FixedSigns/verify.py) |
| [III.24 · Periodic](../preprints/III/24-Periodic/paper.pdf) | — | [Periodic/verify](../checks/III/research/Periodic/verify.py) |
| [III.25 · Radical](../preprints/III/25-Radical/paper.pdf) | [Arrays](../lean/src/III/JoinedLean/Arrays.lean) | [radical/verify](../checks/III/lab/radical/verify.py) |
| [III.26 · Parallel](../preprints/III/26-Parallel/paper.pdf) | — | [Parallel/verify](../checks/III/research/Parallel/verify.py) |
| [III.27 · Logic](../preprints/III/27-Logic/paper.pdf) | — | [Logic/verify](../checks/III/research/Logic/verify.py) · [LogicHard/check](../checks/III/review/LogicHard/check.py) · [LogicStrict/verify](../checks/III/review/LogicStrict/verify.py) |
| [III.28 · Coherence](../preprints/III/28-Coherence/paper.pdf) | — | [Coherence/verify](../checks/III/research/Coherence/verify.py) · [Coherence/check](../checks/III/review/Coherence/check.py) |
| [III.29 · DerivedRanks](../preprints/III/29-DerivedRanks/paper.pdf) | — | [DerivedRanks/verify](../checks/III/research/DerivedRanks/verify.py) |
| [III.30 · FourBox](../preprints/III/30-FourBox/paper.pdf) | [ClauseInverse](../lean/src/III/ClauseLean/ClauseInverse.lean) · [OnePairing](../lean/src/III/CoordLean/OnePairing.lean) | [FourBox/verify](../checks/III/research/FourBox/verify.py) · [Box/check](../checks/III/review/Box/check.py) · [three](../checks/III/review/Box/three.py) |
| [III.31 · PlaneBoxes](../preprints/III/31-PlaneBoxes/paper.pdf) | [Rectangles](../lean/src/III/RectLean/Rectangles.lean) | [PlaneBoxes/verify](../checks/III/research/PlaneBoxes/verify.py) · [PlaneGap/audit](../checks/III/review/PlaneGap/audit.py) · [local_inverse](../checks/III/review/PlaneGap/local_inverse.py) · [supplement](../checks/III/review/PlaneGap/supplement.py) · [PlaneGeometry/check](../checks/III/review/PlaneGeometry/check.py) · [extras](../checks/III/review/PlaneGeometry/extras.py) |
| [III.32 · Three](../preprints/III/32-Three/paper.pdf) | — | [RankEleven](../checks/extra/RankEleven.py) · [Three/verify](../checks/III/research/Three/verify.py) · [Box/check](../checks/III/review/Box/check.py) · [three](../checks/III/review/Box/three.py) · [FreeLower/verify](../checks/III/review/FreeLower/verify.py) · [FreeUpper/verify](../checks/III/review/FreeUpper/verify.py) · [ThreeGlobal/verify](../checks/III/review/ThreeGlobal/verify.py) |
| [III.33 · HardStairs](../preprints/III/33-HardStairs/paper.pdf) | — | [HardStairs/verify](../checks/III/research/HardStairs/verify.py) |
| [III.34 · RealInputs](../preprints/III/34-RealInputs/paper.pdf) | — | [RealInputs/verify](../checks/III/research/RealInputs/verify.py) |
| [III.35 · Shallow](../preprints/III/35-Shallow/paper.pdf) | — | [Shallow/verify](../checks/III/research/Shallow/verify.py) |
| [III.36 · Circuits](../preprints/III/36-Circuits/paper.pdf) | — | [Circuits/verify](../checks/III/research/Circuits/verify.py) · [arithmetic](../checks/III/review/Circuits/arithmetic.py) · [matching](../checks/III/review/Circuits/matching.py) · [topology](../checks/III/review/Circuits/topology.py) |
| [III.37 · Homogeneity](../preprints/III/37-Homogeneity/paper.pdf) | — | [exact_windows](../checks/III/review/HomogeneityAll/exact_windows.py) · [HomogeneityPlane/verify](../checks/III/review/HomogeneityPlane/verify.py) · [05/check](../checks/III/threads/05/check.py) |
| [III.38 · ShortCost](../preprints/III/38-ShortCost/paper.pdf) | — | [ShortCost/verify](../checks/III/research/ShortCost/verify.py) |
| [III.39 · Uniform](../preprints/III/39-Uniform/paper.pdf) | — | [Uniform/verify](../checks/III/research/Uniform/verify.py) · [Uniform/check](../checks/III/review/Uniform/check.py) |
| [III.40 · Vanishing](../preprints/III/40-Vanishing/paper.pdf) | — | [Vanishing/verify](../checks/III/research/Vanishing/verify.py) |
| [III.41 · DirectInverse](../preprints/III/41-DirectInverse/paper.pdf) | — | [DirectInverse/verify](../checks/III/research/DirectInverse/verify.py) · [NormalizedConstant/verify](../checks/III/review/NormalizedConstant/verify.py) · [Projected/check](../checks/III/review/Projected/check.py) · [SharpInverse/check](../checks/III/review/SharpInverse/check.py) |
| [III.42 · Trees](../preprints/III/42-Trees/paper.pdf) | [ThinSplit](../lean/src/III/ThinLean/ThinSplit.lean) · [SelectorComplete](../lean/src/III/SelectorLean/SelectorComplete.lean) · [SelectorFour](../lean/src/III/SelectorLean/SelectorFour.lean) | [ThinRanks/verify](../checks/III/lab/ThinRanks/verify.py) · [cactus/verify](../checks/III/lab/cactus/verify.py) · [ThinLean/examples](../checks/III/research/ThinLean/examples.py) · [BinaryGraph/verify](../checks/III/review/BinaryGraph/verify.py) · [BinarySelector/verify](../checks/III/review/BinarySelector/verify.py) · [SharpInverse/check](../checks/III/review/SharpInverse/check.py) · [UniversalRanks/verify](../checks/III/review/UniversalRanks/verify.py) |
| [III.43 · Tails](../preprints/III/43-Tails/paper.pdf) | — | [Tails/verify](../checks/III/research/Tails/verify.py) |
| [III.44 · Embedding](../preprints/III/44-Embedding/paper.pdf) | — | [Embedding/verify](../checks/III/research/Embedding/verify.py) |
| [III.45 · Extension](../preprints/III/45-Extension/paper.pdf) | — | [Extension/verify](../checks/III/research/Extension/verify.py) |
| [III.46 · Radon](../preprints/III/46-Radon/paper.pdf) | — | [Radon/verify](../checks/III/research/Radon/verify.py) |
| [III.47 · Nested](../preprints/III/47-Nested/paper.pdf) | — | [Nested/verify](../checks/III/research/Nested/verify.py) |
| [III.48 · Statistics](../preprints/III/48-Statistics/paper.pdf) | — | [Statistics/verify](../checks/III/research/Statistics/verify.py) |
| [III.49 · Memory](../preprints/III/49-Memory/paper.pdf) | — | [Memory/verify](../checks/III/research/Memory/verify.py) |
| [III.50 · Pinned](../preprints/III/50-Pinned/paper.pdf) | — | [Pinned/verify](../checks/III/research/Pinned/verify.py) |
| [III.51 · CupWidth](../preprints/III/51-CupWidth/paper.pdf) | — | [CupWidth/verify](../checks/III/research/CupWidth/verify.py) |
| [III.52 · Removal](../preprints/III/52-Removal/paper.pdf) | — | [Removal/verify](../checks/III/research/Removal/verify.py) |
| [III.53 · Threshold](../preprints/III/53-Threshold/paper.pdf) | — | [Threshold/verify](../checks/III/research/Threshold/verify.py) · [checks](../checks/III/review/Threshold/checks.py) · [projective](../checks/III/review/Threshold/projective.py) |
| [III.54 · Deletions](../preprints/III/54-Deletions/paper.pdf) | — | [Deletions/verify](../checks/III/research/Deletions/verify.py) · [audit_deck](../checks/III/review/Deck/audit_deck.py) · [DeckTwo/audit](../checks/III/review/DeckTwo/audit.py) |
| [III.55 · Peaks](../preprints/III/55-Peaks/paper.pdf) | — | [Peaks/verify](../checks/III/research/Peaks/verify.py) |
| [III.56 · Channels](../preprints/III/56-Channels/paper.pdf) | — | [Channels/verify](../checks/III/research/Channels/verify.py) |
| [III.57 · Energy](../preprints/III/57-Energy/paper.pdf) | — | [Energy/verify](../checks/III/research/Energy/verify.py) · [Janson/verify](../checks/III/review/Janson/verify.py) · [JointTails/verify](../checks/III/review/JointTails/verify.py) |
| [III.58 · RadonDistance](../preprints/III/58-RadonDistance/paper.pdf) | — | [Janson/verify](../checks/III/review/Janson/verify.py) · [JointTails/verify](../checks/III/review/JointTails/verify.py) |
| [III.59 · Brenier](../preprints/III/59-Brenier/paper.pdf) | — | [Brenier/verify](../checks/III/research/Brenier/verify.py) |
| [III.60 · Normal](../preprints/III/60-Normal/paper.pdf) | — | [Normal/verify](../checks/III/research/Normal/verify.py) |
| [III.61 · Transfer](../preprints/III/61-Transfer/paper.pdf) | — | [04/check](../checks/III/threads/04/check.py) · [geometry_check](../checks/III/threads/04/geometry_check.py) |
| [III.62 · Gapped](../preprints/III/62-Gapped/paper.pdf) | — | [coordinate_checks](../checks/III/research/Gapped/coordinate_checks.py) · [Gapped/verify](../checks/III/research/Gapped/verify.py) |
