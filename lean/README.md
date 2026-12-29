# Formal verification catalogue

For a proof in one of the manuscripts, start with [the statement index](STATEMENTS.md) and the [scope guide](SCOPES.md). The [machine-readable statement map](statements.json) records the paper, declaration, line, replay group and module hash. All 23 groups are listed below. The complete metadata cover 220 distinct project sources, with 277 compilation steps when each group is built in isolation.

The order below is a replay order within each group. Modules used by several groups are counted once in the totals. The number of reports counts selected axiom checks, including definitions and helper lemmas. A zero means that the file was compiled and replayed with dependency reporting concentrated in a downstream module.

| Volume | Unique PTG files | Lines | Axiom reports |
|---|---:|---:|---:|
| I | 9 | 9124 | 303 |
| II | 6 | 12606 | 414 |
| III | 205 | 48337 | 1886 |

The [machine-readable catalogue](modules.json) records source hashes, direct imports, the actual declarations printed by Lean and the exact replay order. The 38 pre-existing support files are counted separately in [support.json](support.json). The project has no claim to a formal proof of every assertion in each paper.

Run the [replay program](replay.py) with a group name, for example

~~~sh
python -B replay.py III/09
~~~

## Group I

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [I/ShortInverse](src/I/ShortInverse.lean) | 3124 | 58 | [Replay](../evidence/lean/I/ShortInverse.log) |
| [I/ArithmeticGate](src/I/ArithmeticGate.lean) | 114 | 5 | [Replay](../evidence/lean/I/ArithmeticGate.log) |
| [I/Bridge](src/I/Bridge.lean) | 1123 | 33 | [Replay](../evidence/lean/I/Bridge.log) |
| [I/Marginals](src/I/Marginals.lean) | 405 | 11 | [Replay](../evidence/lean/I/Marginals.log) |
| [I/Multirank](src/I/Multirank.lean) | 239 | 1 | [Replay](../evidence/lean/I/Multirank.log) |
| [I/ShortLaurent](src/I/ShortLaurent.lean) | 97 | 1 | [Replay](../evidence/lean/I/ShortLaurent.log) |
| [I/SixCompatibility](src/I/SixCompatibility.lean) | 610 | 12 | [Replay](../evidence/lean/I/SixCompatibility.log) |
| [I/Transport](src/I/Transport.lean) | 2011 | 140 | [Replay](../evidence/lean/I/Transport.log) |
| [I/TwoBars](src/I/TwoBars.lean) | 1401 | 42 | [Replay](../evidence/lean/I/TwoBars.log) |

## Group II

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [II/CommonMass](src/II/CommonMass.lean) | 2198 | 71 | [Replay](../evidence/lean/II/CommonMass.log) |
| [II/CyclicPorts](src/II/CyclicPorts.lean) | 2338 | 57 | [Replay](../evidence/lean/II/CyclicPorts.log) |
| [II/FieldGap](src/II/FieldGap.lean) | 3469 | 62 | [Replay](../evidence/lean/II/FieldGap.log) |
| [II/PhaseMarks](src/II/PhaseMarks.lean) | 2325 | 74 | [Replay](../evidence/lean/II/PhaseMarks.log) |
| [II/ReturnLoss](src/II/ReturnLoss.lean) | 695 | 36 | [Replay](../evidence/lean/II/ReturnLoss.log) |
| [II/StabilizedCost](src/II/StabilizedCost.lean) | 1581 | 114 | [Replay](../evidence/lean/II/StabilizedCost.log) |

## Group III/01

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [II/PhaseMarks](src/II/PhaseMarks.lean) | 2325 | 74 | [Replay](../evidence/lean/II/PhaseMarks.log) |
| [III/01/ArraySpace](src/III/01/ArraySpace.lean) | 261 | 0 | [Replay](../evidence/lean/III/01/ArraySpace.log) |
| [III/01/BridgeCore](src/III/01/BridgeCore.lean) | 621 | 0 | [Replay](../evidence/lean/III/01/BridgeCore.log) |
| [III/01/Bridge](src/III/01/Bridge.lean) | 242 | 0 | [Replay](../evidence/lean/III/01/Bridge.log) |
| [III/01/ArrayPi](src/III/01/ArrayPi.lean) | 95 | 0 | [Replay](../evidence/lean/III/01/ArrayPi.log) |
| [III/01/StrictBridge](src/III/01/StrictBridge.lean) | 192 | 0 | [Replay](../evidence/lean/III/01/StrictBridge.log) |
| [III/01/Replacements](src/III/01/Replacements.lean) | 124 | 0 | [Replay](../evidence/lean/III/01/Replacements.log) |
| [III/01/Comparison](src/III/01/Comparison.lean) | 175 | 0 | [Replay](../evidence/lean/III/01/Comparison.log) |
| [III/01/PointTest](src/III/01/PointTest.lean) | 104 | 0 | [Replay](../evidence/lean/III/01/PointTest.log) |
| [III/01/PhasesBridge](src/III/01/PhasesBridge.lean) | 166 | 0 | [Replay](../evidence/lean/III/01/PhasesBridge.log) |
| [III/01/RealPhases](src/III/01/RealPhases.lean) | 163 | 0 | [Replay](../evidence/lean/III/01/RealPhases.log) |
| [III/01/ModelCriterion](src/III/01/ModelCriterion.lean) | 162 | 0 | [Replay](../evidence/lean/III/01/ModelCriterion.log) |
| [III/01/Collar](src/III/01/Collar.lean) | 165 | 0 | [Replay](../evidence/lean/III/01/Collar.log) |
| [III/01/DoubleBridge](src/III/01/DoubleBridge.lean) | 247 | 7 | [Replay](../evidence/lean/III/01/DoubleBridge.log) |
| [III/01/TagSpace](src/III/01/TagSpace.lean) | 101 | 0 | [Replay](../evidence/lean/III/01/TagSpace.log) |
| [III/01/StrictModel](src/III/01/StrictModel.lean) | 188 | 9 | [Replay](../evidence/lean/III/01/StrictModel.log) |
| [III/01/Audit](src/III/01/Audit.lean) | 69 | 49 | [Replay](../evidence/lean/III/01/Audit.log) |

## Group III/02

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [II/StabilizedCost](src/II/StabilizedCost.lean) | 1581 | 114 | [Replay](../evidence/lean/II/StabilizedCost.log) |
| [I/Bridge](src/I/Bridge.lean) | 1123 | 33 | [Replay](../evidence/lean/I/Bridge.log) |
| [III/02/PTGInterpolation](src/III/02/PTGInterpolation.lean) | 1301 | 136 | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |
| [III/02/PTGBridge](src/III/02/PTGBridge.lean) | 192 | 20 | [Replay](../evidence/lean/III/02/PTGBridge.log) |
| [III/02/PTGCoherence](src/III/02/PTGCoherence.lean) | 444 | 47 | [Replay](../evidence/lean/III/02/PTGCoherence.log) |

## Group III/03

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [II/FieldGap](src/II/FieldGap.lean) | 3469 | 62 | [Replay](../evidence/lean/II/FieldGap.log) |
| [III/03/FieldReflection](src/III/03/FieldReflection.lean) | 1972 | 44 | [Replay](../evidence/lean/III/03/FieldReflection.log) |
| [III/03/FieldGapApplication](src/III/03/FieldGapApplication.lean) | 241 | 9 | [Replay](../evidence/lean/III/03/FieldGapApplication.log) |

## Group III/07

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/07/Cyclic](src/III/07/Cyclic.lean) | 1172 | 22 | [Replay](../evidence/lean/III/07/Cyclic.log) |
| [III/07/Square](src/III/07/Square.lean) | 193 | 6 | [Replay](../evidence/lean/III/07/Square.log) |

## Group III/08

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/08/Radical](src/III/08/Radical.lean) | 1716 | 27 | [Replay](../evidence/lean/III/08/Radical.log) |

## Group III/09

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/09/FixedObservation](src/III/09/FixedObservation.lean) | 547 | 10 | [Replay](../evidence/lean/III/09/FixedObservation.log) |

## Group III/CellularLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/CubicLean/GridSplit](src/III/CubicLean/GridSplit.lean) | 151 | 7 | [Replay](../evidence/lean/III/CubicLean/GridSplit.log) |
| [III/CubicLean/GridFree](src/III/CubicLean/GridFree.lean) | 134 | 9 | [Replay](../evidence/lean/III/CubicLean/GridFree.log) |
| [III/CubicLean/Coordinates](src/III/CubicLean/Coordinates.lean) | 125 | 8 | [Replay](../evidence/lean/III/CubicLean/Coordinates.log) |
| [III/CubicLean/KernelLift](src/III/CubicLean/KernelLift.lean) | 160 | 6 | [Replay](../evidence/lean/III/CubicLean/KernelLift.log) |
| [III/CubicLean/WindowQuotient](src/III/CubicLean/WindowQuotient.lean) | 88 | 5 | [Replay](../evidence/lean/III/CubicLean/WindowQuotient.log) |
| [III/CubicLean/Hooks](src/III/CubicLean/Hooks.lean) | 205 | 13 | [Replay](../evidence/lean/III/CubicLean/Hooks.log) |
| [III/CubicLean/HookProjective](src/III/CubicLean/HookProjective.lean) | 134 | 7 | [Replay](../evidence/lean/III/CubicLean/HookProjective.log) |
| [III/CubicLean/WindowMaps](src/III/CubicLean/WindowMaps.lean) | 136 | 7 | [Replay](../evidence/lean/III/CubicLean/WindowMaps.log) |
| [III/CubicLean/Diagonal](src/III/CubicLean/Diagonal.lean) | 130 | 9 | [Replay](../evidence/lean/III/CubicLean/Diagonal.log) |
| [III/CubicLean/RankExact](src/III/CubicLean/RankExact.lean) | 121 | 5 | [Replay](../evidence/lean/III/CubicLean/RankExact.log) |
| [III/CubicLean/DiagonalExact](src/III/CubicLean/DiagonalExact.lean) | 138 | 9 | [Replay](../evidence/lean/III/CubicLean/DiagonalExact.log) |
| [III/CubicLean/Endpoint](src/III/CubicLean/Endpoint.lean) | 96 | 6 | [Replay](../evidence/lean/III/CubicLean/Endpoint.log) |
| [III/CubicLean/Resolution](src/III/CubicLean/Resolution.lean) | 132 | 5 | [Replay](../evidence/lean/III/CubicLean/Resolution.log) |
| [III/CubicLean/KernelGrid](src/III/CubicLean/KernelGrid.lean) | 117 | 7 | [Replay](../evidence/lean/III/CubicLean/KernelGrid.log) |
| [III/CubicLean/ProductResolution](src/III/CubicLean/ProductResolution.lean) | 101 | 6 | [Replay](../evidence/lean/III/CubicLean/ProductResolution.log) |
| [III/CubicLean/LocalSquares](src/III/CubicLean/LocalSquares.lean) | 84 | 5 | [Replay](../evidence/lean/III/CubicLean/LocalSquares.log) |
| [III/CubicLean/SliceCost](src/III/CubicLean/SliceCost.lean) | 95 | 4 | [Replay](../evidence/lean/III/CubicLean/SliceCost.log) |
| [III/CubicLean/ProductInput](src/III/CubicLean/ProductInput.lean) | 131 | 7 | [Replay](../evidence/lean/III/CubicLean/ProductInput.log) |
| [III/CubicLean/FiniteSource](src/III/CubicLean/FiniteSource.lean) | 150 | 7 | [Replay](../evidence/lean/III/CubicLean/FiniteSource.log) |
| [III/CubicLean/Births](src/III/CubicLean/Births.lean) | 191 | 8 | [Replay](../evidence/lean/III/CubicLean/Births.log) |
| [III/CubicLean/BirthBudget](src/III/CubicLean/BirthBudget.lean) | 125 | 7 | [Replay](../evidence/lean/III/CubicLean/BirthBudget.log) |
| [III/CubicLean/GoodPairs](src/III/CubicLean/GoodPairs.lean) | 118 | 6 | [Replay](../evidence/lean/III/CubicLean/GoodPairs.log) |
| [III/CubicLean/FullMinors](src/III/CubicLean/FullMinors.lean) | 103 | 5 | [Replay](../evidence/lean/III/CubicLean/FullMinors.log) |
| [III/CubicLean/CubicBound](src/III/CubicLean/CubicBound.lean) | 73 | 2 | [Replay](../evidence/lean/III/CubicLean/CubicBound.log) |
| [III/CellularLean/CellFrame](src/III/CellularLean/CellFrame.lean) | 135 | 4 | [Replay](../evidence/lean/III/CellularLean/CellFrame.log) |
| [III/CellularLean/CellLine](src/III/CellularLean/CellLine.lean) | 194 | 10 | [Replay](../evidence/lean/III/CellularLean/CellLine.log) |
| [III/CellularLean/CellGrid](src/III/CellularLean/CellGrid.lean) | 165 | 11 | [Replay](../evidence/lean/III/CellularLean/CellGrid.log) |
| [III/CellularLean/CellTop](src/III/CellularLean/CellTop.lean) | 256 | 14 | [Replay](../evidence/lean/III/CellularLean/CellTop.log) |
| [III/CellularLean/CellBasis](src/III/CellularLean/CellBasis.lean) | 141 | 4 | [Replay](../evidence/lean/III/CellularLean/CellBasis.log) |
| [III/CellularLean/CellBudget](src/III/CellularLean/CellBudget.lean) | 89 | 6 | [Replay](../evidence/lean/III/CellularLean/CellBudget.log) |
| [III/CellularLean/CellMap](src/III/CellularLean/CellMap.lean) | 181 | 9 | [Replay](../evidence/lean/III/CellularLean/CellMap.log) |
| [III/CellularLean/CellSeries](src/III/CellularLean/CellSeries.lean) | 115 | 5 | [Replay](../evidence/lean/III/CellularLean/CellSeries.log) |
| [III/CellularLean/CellResolution](src/III/CellularLean/CellResolution.lean) | 123 | 8 | [Replay](../evidence/lean/III/CellularLean/CellResolution.log) |
| [III/CellularLean/CellGrowth](src/III/CellularLean/CellGrowth.lean) | 90 | 5 | [Replay](../evidence/lean/III/CellularLean/CellGrowth.log) |
| [III/CellularLean/CellFloor](src/III/CellularLean/CellFloor.lean) | 168 | 9 | [Replay](../evidence/lean/III/CellularLean/CellFloor.log) |
| [III/CellularLean/CellAxes](src/III/CellularLean/CellAxes.lean) | 81 | 5 | [Replay](../evidence/lean/III/CellularLean/CellAxes.log) |
| [III/CellularLean/CellSample](src/III/CellularLean/CellSample.lean) | 92 | 5 | [Replay](../evidence/lean/III/CellularLean/CellSample.log) |
| [III/CellularLean/CellPlane](src/III/CellularLean/CellPlane.lean) | 116 | 5 | [Replay](../evidence/lean/III/CellularLean/CellPlane.log) |
| [III/CellularLean/CellCompare](src/III/CellularLean/CellCompare.lean) | 207 | 8 | [Replay](../evidence/lean/III/CellularLean/CellCompare.log) |
| [III/CellularLean/CellCount](src/III/CellularLean/CellCount.lean) | 123 | 5 | [Replay](../evidence/lean/III/CellularLean/CellCount.log) |
| [III/CellularLean/CellNatural](src/III/CellularLean/CellNatural.lean) | 128 | 9 | [Replay](../evidence/lean/III/CellularLean/CellNatural.log) |
| [III/CellularLean/CellResult](src/III/CellularLean/CellResult.lean) | 133 | 6 | [Replay](../evidence/lean/III/CellularLean/CellResult.log) |
| [III/CellularLean/Bridge/CellPresentation](src/III/CellularLean/Bridge/CellPresentation.lean) | 155 | 9 | [Replay](../evidence/lean/III/CellularLean/Bridge/CellPresentation.log) |
| [III/CellularLean/Bridge/ChangeTarget](src/III/CellularLean/Bridge/ChangeTarget.lean) | 91 | 3 | [Replay](../evidence/lean/III/CellularLean/Bridge/ChangeTarget.log) |
| [III/CellularLean/Bridge/BOOS](src/III/CellularLean/Bridge/BOOS.lean) | 112 | 5 | [Replay](../evidence/lean/III/CellularLean/Bridge/BOOS.log) |
| [III/CellularLean/Cover/Rank](src/III/CellularLean/Cover/Rank.lean) | 68 | 2 | [Replay](../evidence/lean/III/CellularLean/Cover/Rank.log) |

## Group III/ClauseLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/ClauseLean/ClauseMasks](src/III/ClauseLean/ClauseMasks.lean) | 82 | 0 | [Replay](../evidence/lean/III/ClauseLean/ClauseMasks.log) |
| [III/ClauseLean/ClauseCompletion](src/III/ClauseLean/ClauseCompletion.lean) | 100 | 2 | [Replay](../evidence/lean/III/ClauseLean/ClauseCompletion.log) |
| [III/ClauseLean/ClauseDecode](src/III/ClauseLean/ClauseDecode.lean) | 159 | 5 | [Replay](../evidence/lean/III/ClauseLean/ClauseDecode.log) |
| [III/ClauseLean/ClauseCounts](src/III/ClauseLean/ClauseCounts.lean) | 50 | 6 | [Replay](../evidence/lean/III/ClauseLean/ClauseCounts.log) |
| [III/ClauseLean/ClauseEncode](src/III/ClauseLean/ClauseEncode.lean) | 179 | 7 | [Replay](../evidence/lean/III/ClauseLean/ClauseEncode.log) |
| [III/ClauseLean/ClauseInverse](src/III/ClauseLean/ClauseInverse.lean) | 47 | 4 | [Replay](../evidence/lean/III/ClauseLean/ClauseInverse.log) |
| [III/ClauseLean/ClauseIntegral](src/III/ClauseLean/ClauseIntegral.lean) | 214 | 11 | [Replay](../evidence/lean/III/ClauseLean/ClauseIntegral.log) |
| [III/ClauseLean/ClauseTernary](src/III/ClauseLean/ClauseTernary.lean) | 239 | 7 | [Replay](../evidence/lean/III/ClauseLean/ClauseTernary.log) |
| [III/ClauseLean/ClauseBounds](src/III/ClauseLean/ClauseBounds.lean) | 167 | 9 | [Replay](../evidence/lean/III/ClauseLean/ClauseBounds.log) |
| [III/ClauseLean/ClauseBinary](src/III/ClauseLean/ClauseBinary.lean) | 220 | 8 | [Replay](../evidence/lean/III/ClauseLean/ClauseBinary.log) |
| [III/ClauseLean/ClauseValues](src/III/ClauseLean/ClauseValues.lean) | 135 | 6 | [Replay](../evidence/lean/III/ClauseLean/ClauseValues.log) |
| [III/ClauseLean/ClauseSelection](src/III/ClauseLean/ClauseSelection.lean) | 110 | 4 | [Replay](../evidence/lean/III/ClauseLean/ClauseSelection.log) |
| [III/ClauseLean/ClauseForward](src/III/ClauseLean/ClauseForward.lean) | 296 | 11 | [Replay](../evidence/lean/III/ClauseLean/ClauseForward.log) |
| [III/ClauseLean/ClauseOriented](src/III/ClauseLean/ClauseOriented.lean) | 138 | 5 | [Replay](../evidence/lean/III/ClauseLean/ClauseOriented.log) |

## Group III/CompactLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/CompactLean/Compact](src/III/CompactLean/Compact.lean) | 1680 | 36 | [Replay](../evidence/lean/III/CompactLean/Compact.log) |

## Group III/ConvexLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/ConvexLean/ConvexEmbedding](src/III/ConvexLean/ConvexEmbedding.lean) | 166 | 1 | [Replay](../evidence/lean/III/ConvexLean/ConvexEmbedding.log) |
| [III/ConvexLean/ConvexBarcodes](src/III/ConvexLean/ConvexBarcodes.lean) | 183 | 3 | [Replay](../evidence/lean/III/ConvexLean/ConvexBarcodes.log) |
| [III/ConvexLean/ConvexGraph](src/III/ConvexLean/ConvexGraph.lean) | 188 | 3 | [Replay](../evidence/lean/III/ConvexLean/ConvexGraph.log) |
| [III/ConvexLean/ConvexStability](src/III/ConvexLean/ConvexStability.lean) | 159 | 4 | [Replay](../evidence/lean/III/ConvexLean/ConvexStability.log) |
| [III/ConvexLean/ConvexTruncate](src/III/ConvexLean/ConvexTruncate.lean) | 124 | 2 | [Replay](../evidence/lean/III/ConvexLean/ConvexTruncate.log) |
| [III/ConvexLean/ConvexExtension](src/III/ConvexLean/ConvexExtension.lean) | 138 | 2 | [Replay](../evidence/lean/III/ConvexLean/ConvexExtension.log) |
| [III/ConvexLean/ConvexWindow](src/III/ConvexLean/ConvexWindow.lean) | 142 | 3 | [Replay](../evidence/lean/III/ConvexLean/ConvexWindow.log) |
| [III/ConvexLean/ConvexProbes](src/III/ConvexLean/ConvexProbes.lean) | 153 | 4 | [Replay](../evidence/lean/III/ConvexLean/ConvexProbes.log) |
| [III/ConvexLean/ConvexCompact](src/III/ConvexLean/ConvexCompact.lean) | 163 | 4 | [Replay](../evidence/lean/III/ConvexLean/ConvexCompact.log) |

## Group III/CoordLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/ClauseLean/ClauseMasks](src/III/ClauseLean/ClauseMasks.lean) | 82 | 0 | [Replay](../evidence/lean/III/ClauseLean/ClauseMasks.log) |
| [III/CoordLean/CoordLabels](src/III/CoordLean/CoordLabels.lean) | 162 | 10 | [Replay](../evidence/lean/III/CoordLean/CoordLabels.log) |
| [III/ClauseLean/ClauseCompletion](src/III/ClauseLean/ClauseCompletion.lean) | 100 | 2 | [Replay](../evidence/lean/III/ClauseLean/ClauseCompletion.log) |
| [III/ClauseLean/ClauseDecode](src/III/ClauseLean/ClauseDecode.lean) | 159 | 5 | [Replay](../evidence/lean/III/ClauseLean/ClauseDecode.log) |
| [III/ClauseLean/ClauseCounts](src/III/ClauseLean/ClauseCounts.lean) | 50 | 6 | [Replay](../evidence/lean/III/ClauseLean/ClauseCounts.log) |
| [III/ClauseLean/ClauseEncode](src/III/ClauseLean/ClauseEncode.lean) | 179 | 7 | [Replay](../evidence/lean/III/ClauseLean/ClauseEncode.log) |
| [III/ClauseLean/ClauseInverse](src/III/ClauseLean/ClauseInverse.lean) | 47 | 4 | [Replay](../evidence/lean/III/ClauseLean/ClauseInverse.log) |
| [III/CoordLean/FourCoordinates](src/III/CoordLean/FourCoordinates.lean) | 312 | 18 | [Replay](../evidence/lean/III/CoordLean/FourCoordinates.log) |
| [III/CoordLean/IntegerCorners](src/III/CoordLean/IntegerCorners.lean) | 124 | 8 | [Replay](../evidence/lean/III/CoordLean/IntegerCorners.log) |
| [III/CoordLean/OrderedCNF](src/III/CoordLean/OrderedCNF.lean) | 230 | 9 | [Replay](../evidence/lean/III/CoordLean/OrderedCNF.log) |
| [III/CoordLean/SharpThreshold](src/III/CoordLean/SharpThreshold.lean) | 248 | 7 | [Replay](../evidence/lean/III/CoordLean/SharpThreshold.log) |
| [III/RectLean/Rectangles](src/III/RectLean/Rectangles.lean) | 1046 | 39 | [Replay](../evidence/lean/III/RectLean/Rectangles.log) |
| [III/CoordLean/ExactDistances](src/III/CoordLean/ExactDistances.lean) | 139 | 8 | [Replay](../evidence/lean/III/CoordLean/ExactDistances.log) |
| [III/CoordLean/CopyCycles](src/III/CoordLean/CopyCycles.lean) | 165 | 8 | [Replay](../evidence/lean/III/CoordLean/CopyCycles.log) |
| [III/CoordLean/EventRanks](src/III/CoordLean/EventRanks.lean) | 205 | 7 | [Replay](../evidence/lean/III/CoordLean/EventRanks.log) |
| [III/CoordLean/FixedLayout](src/III/CoordLean/FixedLayout.lean) | 229 | 6 | [Replay](../evidence/lean/III/CoordLean/FixedLayout.log) |
| [III/CoordLean/MaskDimension](src/III/CoordLean/MaskDimension.lean) | 132 | 5 | [Replay](../evidence/lean/III/CoordLean/MaskDimension.log) |
| [III/CoordLean/MatchingDistance](src/III/CoordLean/MatchingDistance.lean) | 213 | 9 | [Replay](../evidence/lean/III/CoordLean/MatchingDistance.log) |
| [III/CoordLean/RankVariation](src/III/CoordLean/RankVariation.lean) | 258 | 6 | [Replay](../evidence/lean/III/CoordLean/RankVariation.log) |
| [III/CoordLean/RankedCells](src/III/CoordLean/RankedCells.lean) | 262 | 9 | [Replay](../evidence/lean/III/CoordLean/RankedCells.log) |
| [III/CoordLean/RefinedDistances](src/III/CoordLean/RefinedDistances.lean) | 142 | 8 | [Replay](../evidence/lean/III/CoordLean/RefinedDistances.log) |
| [III/CoordLean/OnePairing](src/III/CoordLean/OnePairing.lean) | 152 | 9 | [Replay](../evidence/lean/III/CoordLean/OnePairing.log) |

## Group III/CubicLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/CubicLean/GridSplit](src/III/CubicLean/GridSplit.lean) | 151 | 7 | [Replay](../evidence/lean/III/CubicLean/GridSplit.log) |
| [III/CubicLean/GridFree](src/III/CubicLean/GridFree.lean) | 134 | 9 | [Replay](../evidence/lean/III/CubicLean/GridFree.log) |
| [III/CubicLean/Coordinates](src/III/CubicLean/Coordinates.lean) | 125 | 8 | [Replay](../evidence/lean/III/CubicLean/Coordinates.log) |
| [III/CubicLean/KernelLift](src/III/CubicLean/KernelLift.lean) | 160 | 6 | [Replay](../evidence/lean/III/CubicLean/KernelLift.log) |
| [III/CubicLean/WindowQuotient](src/III/CubicLean/WindowQuotient.lean) | 88 | 5 | [Replay](../evidence/lean/III/CubicLean/WindowQuotient.log) |
| [III/CubicLean/WindowMaps](src/III/CubicLean/WindowMaps.lean) | 136 | 7 | [Replay](../evidence/lean/III/CubicLean/WindowMaps.log) |
| [III/CubicLean/Diagonal](src/III/CubicLean/Diagonal.lean) | 130 | 9 | [Replay](../evidence/lean/III/CubicLean/Diagonal.log) |
| [III/CubicLean/RankExact](src/III/CubicLean/RankExact.lean) | 121 | 5 | [Replay](../evidence/lean/III/CubicLean/RankExact.log) |
| [III/CubicLean/DiagonalExact](src/III/CubicLean/DiagonalExact.lean) | 138 | 9 | [Replay](../evidence/lean/III/CubicLean/DiagonalExact.log) |
| [III/CubicLean/Hooks](src/III/CubicLean/Hooks.lean) | 205 | 13 | [Replay](../evidence/lean/III/CubicLean/Hooks.log) |
| [III/CubicLean/HookProjective](src/III/CubicLean/HookProjective.lean) | 134 | 7 | [Replay](../evidence/lean/III/CubicLean/HookProjective.log) |
| [III/CubicLean/Endpoint](src/III/CubicLean/Endpoint.lean) | 96 | 6 | [Replay](../evidence/lean/III/CubicLean/Endpoint.log) |
| [III/CubicLean/KernelGrid](src/III/CubicLean/KernelGrid.lean) | 117 | 7 | [Replay](../evidence/lean/III/CubicLean/KernelGrid.log) |
| [III/CubicLean/Resolution](src/III/CubicLean/Resolution.lean) | 132 | 5 | [Replay](../evidence/lean/III/CubicLean/Resolution.log) |
| [III/CubicLean/Births](src/III/CubicLean/Births.lean) | 191 | 8 | [Replay](../evidence/lean/III/CubicLean/Births.log) |
| [III/CubicLean/BirthBudget](src/III/CubicLean/BirthBudget.lean) | 125 | 7 | [Replay](../evidence/lean/III/CubicLean/BirthBudget.log) |
| [III/CubicLean/GoodPairs](src/III/CubicLean/GoodPairs.lean) | 118 | 6 | [Replay](../evidence/lean/III/CubicLean/GoodPairs.log) |
| [III/CubicLean/FullMinors](src/III/CubicLean/FullMinors.lean) | 103 | 5 | [Replay](../evidence/lean/III/CubicLean/FullMinors.log) |
| [III/CubicLean/LocalSquares](src/III/CubicLean/LocalSquares.lean) | 84 | 5 | [Replay](../evidence/lean/III/CubicLean/LocalSquares.log) |
| [III/CubicLean/ProductResolution](src/III/CubicLean/ProductResolution.lean) | 101 | 6 | [Replay](../evidence/lean/III/CubicLean/ProductResolution.log) |
| [III/CubicLean/SliceCost](src/III/CubicLean/SliceCost.lean) | 95 | 4 | [Replay](../evidence/lean/III/CubicLean/SliceCost.log) |
| [III/CubicLean/ProductInput](src/III/CubicLean/ProductInput.lean) | 131 | 7 | [Replay](../evidence/lean/III/CubicLean/ProductInput.log) |
| [III/CubicLean/FiniteSource](src/III/CubicLean/FiniteSource.lean) | 150 | 7 | [Replay](../evidence/lean/III/CubicLean/FiniteSource.log) |
| [III/CubicLean/CubicBound](src/III/CubicLean/CubicBound.lean) | 73 | 2 | [Replay](../evidence/lean/III/CubicLean/CubicBound.log) |

## Group III/FlagLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/FlagLean/FlagCube](src/III/FlagLean/FlagCube.lean) | 157 | 3 | [Replay](../evidence/lean/III/FlagLean/FlagCube.log) |
| [III/FlagLean/FlagGeometry](src/III/FlagLean/FlagGeometry.lean) | 193 | 4 | [Replay](../evidence/lean/III/FlagLean/FlagGeometry.log) |
| [III/FlagLean/FlagPencil](src/III/FlagLean/FlagPencil.lean) | 195 | 5 | [Replay](../evidence/lean/III/FlagLean/FlagPencil.log) |
| [III/FlagLean/FlagField](src/III/FlagLean/FlagField.lean) | 180 | 5 | [Replay](../evidence/lean/III/FlagLean/FlagField.log) |
| [III/FlagLean/FlagCharge](src/III/FlagLean/FlagCharge.lean) | 123 | 2 | [Replay](../evidence/lean/III/FlagLean/FlagCharge.log) |
| [III/FlagLean/FlagJump](src/III/FlagLean/FlagJump.lean) | 170 | 3 | [Replay](../evidence/lean/III/FlagLean/FlagJump.log) |
| [III/FlagLean/FlagRows](src/III/FlagLean/FlagRows.lean) | 173 | 5 | [Replay](../evidence/lean/III/FlagLean/FlagRows.log) |
| [III/FlagLean/FlagGrid](src/III/FlagLean/FlagGrid.lean) | 105 | 3 | [Replay](../evidence/lean/III/FlagLean/FlagGrid.log) |
| [III/FlagLean/FlagSteps](src/III/FlagLean/FlagSteps.lean) | 66 | 2 | [Replay](../evidence/lean/III/FlagLean/FlagSteps.log) |
| [III/FlagLean/FlagExact](src/III/FlagLean/FlagExact.lean) | 101 | 4 | [Replay](../evidence/lean/III/FlagLean/FlagExact.log) |
| [III/FlagLean/FlagAmbient](src/III/FlagLean/FlagAmbient.lean) | 169 | 4 | [Replay](../evidence/lean/III/FlagLean/FlagAmbient.log) |
| [III/FlagLean/FlagCost](src/III/FlagLean/FlagCost.lean) | 133 | 2 | [Replay](../evidence/lean/III/FlagLean/FlagCost.log) |
| [III/FlagLean/FlagSplit](src/III/FlagLean/FlagSplit.lean) | 94 | 2 | [Replay](../evidence/lean/III/FlagLean/FlagSplit.log) |
| [III/FlagLean/FlagLocal](src/III/FlagLean/FlagLocal.lean) | 145 | 6 | [Replay](../evidence/lean/III/FlagLean/FlagLocal.log) |
| [III/FlagLean/FlagRefine](src/III/FlagLean/FlagRefine.lean) | 86 | 2 | [Replay](../evidence/lean/III/FlagLean/FlagRefine.log) |
| [III/FlagLean/FlagProduct](src/III/FlagLean/FlagProduct.lean) | 127 | 4 | [Replay](../evidence/lean/III/FlagLean/FlagProduct.log) |
| [III/FlagLean/FlagTarget](src/III/FlagLean/FlagTarget.lean) | 151 | 3 | [Replay](../evidence/lean/III/FlagLean/FlagTarget.log) |
| [III/FlagLean/FourFlags](src/III/FlagLean/FourFlags.lean) | 39 | 2 | [Replay](../evidence/lean/III/FlagLean/FourFlags.log) |
| [III/FlagLean/FlagImage](src/III/FlagLean/FlagImage.lean) | 152 | 4 | [Replay](../evidence/lean/III/FlagLean/FlagImage.log) |
| [III/FlagLean/FlagTransport](src/III/FlagLean/FlagTransport.lean) | 146 | 2 | [Replay](../evidence/lean/III/FlagLean/FlagTransport.log) |
| [III/FlagLean/PlanarFourFlags](src/III/FlagLean/PlanarFourFlags.lean) | 91 | 4 | [Replay](../evidence/lean/III/FlagLean/PlanarFourFlags.log) |
| [III/FlagLean/FlagDifferential](src/III/FlagLean/FlagDifferential.lean) | 119 | 4 | [Replay](../evidence/lean/III/FlagLean/FlagDifferential.log) |

## Group III/HookLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/HookLean/HookDescent/Core](src/III/HookLean/HookDescent/Core.lean) | 581 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Core.log) |
| [III/HookLean/HookDescent/Diagrams](src/III/HookLean/HookDescent/Diagrams.lean) | 463 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Diagrams.log) |
| [III/HookLean/HookDescent/Intervals](src/III/HookLean/HookDescent/Intervals.lean) | 251 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Intervals.log) |
| [III/HookLean/HookDescent/Examples](src/III/HookLean/HookDescent/Examples.lean) | 565 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Examples.log) |
| [III/HookLean/HookDescent/Summands](src/III/HookLean/HookDescent/Summands.lean) | 173 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Summands.log) |
| [III/HookLean/HookDescent/Paths](src/III/HookLean/HookDescent/Paths.lean) | 226 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Paths.log) |
| [III/HookLean/HookDescent/Family](src/III/HookLean/HookDescent/Family.lean) | 502 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Family.log) |
| [III/HookLean/HookDescent/Sharpness](src/III/HookLean/HookDescent/Sharpness.lean) | 311 | 0 | [Replay](../evidence/lean/III/HookLean/HookDescent/Sharpness.log) |
| [III/HookLean/HookDescent/Audit](src/III/HookLean/HookDescent/Audit.lean) | 307 | 298 | [Replay](../evidence/lean/III/HookLean/HookDescent/Audit.log) |

## Group III/JoinedLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/07/Cyclic](src/III/07/Cyclic.lean) | 1172 | 22 | [Replay](../evidence/lean/III/07/Cyclic.log) |
| [III/08/Radical](src/III/08/Radical.lean) | 1716 | 27 | [Replay](../evidence/lean/III/08/Radical.log) |
| [III/JoinedLean/OneStep](src/III/JoinedLean/OneStep.lean) | 204 | 8 | [Replay](../evidence/lean/III/JoinedLean/OneStep.log) |
| [III/JoinedLean/RankSystem](src/III/JoinedLean/RankSystem.lean) | 173 | 5 | [Replay](../evidence/lean/III/JoinedLean/RankSystem.log) |
| [III/JoinedLean/Comparison](src/III/JoinedLean/Comparison.lean) | 208 | 8 | [Replay](../evidence/lean/III/JoinedLean/Comparison.log) |
| [III/JoinedLean/Matrices](src/III/JoinedLean/Matrices.lean) | 129 | 6 | [Replay](../evidence/lean/III/JoinedLean/Matrices.log) |
| [III/JoinedLean/QuiverSystem](src/III/JoinedLean/QuiverSystem.lean) | 187 | 4 | [Replay](../evidence/lean/III/JoinedLean/QuiverSystem.log) |
| [III/JoinedLean/Diagrams](src/III/JoinedLean/Diagrams.lean) | 128 | 4 | [Replay](../evidence/lean/III/JoinedLean/Diagrams.log) |
| [III/JoinedLean/Arrays](src/III/JoinedLean/Arrays.lean) | 147 | 4 | [Replay](../evidence/lean/III/JoinedLean/Arrays.log) |
| [III/JoinedLean/Sizes](src/III/JoinedLean/Sizes.lean) | 131 | 3 | [Replay](../evidence/lean/III/JoinedLean/Sizes.log) |
| [III/JoinedLean/Weights](src/III/JoinedLean/Weights.lean) | 196 | 5 | [Replay](../evidence/lean/III/JoinedLean/Weights.log) |
| [III/JoinedLean/Summands](src/III/JoinedLean/Summands.lean) | 178 | 6 | [Replay](../evidence/lean/III/JoinedLean/Summands.log) |
| [III/JoinedLean/Multiplicity](src/III/JoinedLean/Multiplicity.lean) | 79 | 2 | [Replay](../evidence/lean/III/JoinedLean/Multiplicity.log) |

## Group III/OrbitLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/OrbitLean/OrbitBound](src/III/OrbitLean/OrbitBound.lean) | 2932 | 78 | [Replay](../evidence/lean/III/OrbitLean/OrbitBound.log) |

## Group III/RectLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/RectLean/Rectangles](src/III/RectLean/Rectangles.lean) | 1046 | 39 | [Replay](../evidence/lean/III/RectLean/Rectangles.log) |
| [III/RectLean/RectCritical](src/III/RectLean/RectCritical.lean) | 275 | 9 | [Replay](../evidence/lean/III/RectLean/RectCritical.log) |

## Group III/SelectorLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/SelectorLean/SelectorBasis](src/III/SelectorLean/SelectorBasis.lean) | 95 | 5 | [Replay](../evidence/lean/III/SelectorLean/SelectorBasis.log) |
| [III/SelectorLean/SelectorStep](src/III/SelectorLean/SelectorStep.lean) | 117 | 8 | [Replay](../evidence/lean/III/SelectorLean/SelectorStep.log) |
| [III/SelectorLean/SelectorIterate](src/III/SelectorLean/SelectorIterate.lean) | 177 | 8 | [Replay](../evidence/lean/III/SelectorLean/SelectorIterate.log) |
| [III/ThinLean/ThinSlice](src/III/ThinLean/ThinSlice.lean) | 139 | 11 | [Replay](../evidence/lean/III/ThinLean/ThinSlice.log) |
| [III/ThinLean/ThinPattern](src/III/ThinLean/ThinPattern.lean) | 162 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinPattern.log) |
| [III/ThinLean/ThinLinear](src/III/ThinLean/ThinLinear.lean) | 144 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinLinear.log) |
| [III/ThinLean/ThinTransform](src/III/ThinLean/ThinTransform.lean) | 112 | 7 | [Replay](../evidence/lean/III/ThinLean/ThinTransform.log) |
| [III/ThinLean/ThinRestriction](src/III/ThinLean/ThinRestriction.lean) | 109 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinRestriction.log) |
| [III/ThinLean/ThinSupport](src/III/ThinLean/ThinSupport.lean) | 102 | 6 | [Replay](../evidence/lean/III/ThinLean/ThinSupport.log) |
| [III/SelectorLean/SelectorRows](src/III/SelectorLean/SelectorRows.lean) | 186 | 11 | [Replay](../evidence/lean/III/SelectorLean/SelectorRows.log) |
| [III/SelectorLean/SelectorRank](src/III/SelectorLean/SelectorRank.lean) | 88 | 3 | [Replay](../evidence/lean/III/SelectorLean/SelectorRank.log) |
| [III/SelectorLean/SelectorSeparation](src/III/SelectorLean/SelectorSeparation.lean) | 83 | 3 | [Replay](../evidence/lean/III/SelectorLean/SelectorSeparation.log) |
| [III/ThinLean/ThinInteger](src/III/ThinLean/ThinInteger.lean) | 68 | 2 | [Replay](../evidence/lean/III/ThinLean/ThinInteger.log) |
| [III/ThinLean/ThinSeparation](src/III/ThinLean/ThinSeparation.lean) | 79 | 4 | [Replay](../evidence/lean/III/ThinLean/ThinSeparation.log) |
| [III/ThinLean/ThinScalings](src/III/ThinLean/ThinScalings.lean) | 97 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinScalings.log) |
| [III/ThinLean/ThinBlocks](src/III/ThinLean/ThinBlocks.lean) | 72 | 3 | [Replay](../evidence/lean/III/ThinLean/ThinBlocks.log) |
| [III/ThinLean/ThinOrbits](src/III/ThinLean/ThinOrbits.lean) | 100 | 4 | [Replay](../evidence/lean/III/ThinLean/ThinOrbits.log) |
| [III/ThinLean/ThinQuiver](src/III/ThinLean/ThinQuiver.lean) | 105 | 2 | [Replay](../evidence/lean/III/ThinLean/ThinQuiver.log) |
| [III/ThinLean/ThinVertices](src/III/ThinLean/ThinVertices.lean) | 132 | 9 | [Replay](../evidence/lean/III/ThinLean/ThinVertices.log) |
| [III/ThinLean/ThinPosets](src/III/ThinLean/ThinPosets.lean) | 105 | 3 | [Replay](../evidence/lean/III/ThinLean/ThinPosets.log) |
| [III/SelectorLean/SelectorRecovery](src/III/SelectorLean/SelectorRecovery.lean) | 120 | 5 | [Replay](../evidence/lean/III/SelectorLean/SelectorRecovery.log) |
| [III/SelectorLean/SelectorDescent](src/III/SelectorLean/SelectorDescent.lean) | 102 | 4 | [Replay](../evidence/lean/III/SelectorLean/SelectorDescent.log) |
| [III/ThinLean/ThinNatural](src/III/ThinLean/ThinNatural.lean) | 133 | 6 | [Replay](../evidence/lean/III/ThinLean/ThinNatural.log) |
| [III/ThinLean/ThinComplete](src/III/ThinLean/ThinComplete.lean) | 100 | 5 | [Replay](../evidence/lean/III/ThinLean/ThinComplete.log) |
| [III/SelectorLean/SelectorTransfer](src/III/SelectorLean/SelectorTransfer.lean) | 112 | 5 | [Replay](../evidence/lean/III/SelectorLean/SelectorTransfer.log) |
| [III/SelectorLean/SelectorFields](src/III/SelectorLean/SelectorFields.lean) | 82 | 6 | [Replay](../evidence/lean/III/SelectorLean/SelectorFields.log) |
| [III/ThinLean/ThinParts](src/III/ThinLean/ThinParts.lean) | 86 | 5 | [Replay](../evidence/lean/III/ThinLean/ThinParts.log) |
| [III/ThinLean/ThinPaths](src/III/ThinLean/ThinPaths.lean) | 121 | 7 | [Replay](../evidence/lean/III/ThinLean/ThinPaths.log) |
| [III/ThinLean/ThinSplit](src/III/ThinLean/ThinSplit.lean) | 98 | 5 | [Replay](../evidence/lean/III/ThinLean/ThinSplit.log) |
| [III/SelectorLean/SelectorComplete](src/III/SelectorLean/SelectorComplete.lean) | 74 | 5 | [Replay](../evidence/lean/III/SelectorLean/SelectorComplete.log) |
| [III/SelectorLean/SelectorFour](src/III/SelectorLean/SelectorFour.lean) | 40 | 2 | [Replay](../evidence/lean/III/SelectorLean/SelectorFour.log) |

## Group III/SignedLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/SignedLean/SignedCounts](src/III/SignedLean/SignedCounts.lean) | 96 | 4 | [Replay](../evidence/lean/III/SignedLean/SignedCounts.log) |
| [III/SignedLean/SignedRuns](src/III/SignedLean/SignedRuns.lean) | 104 | 5 | [Replay](../evidence/lean/III/SignedLean/SignedRuns.log) |
| [III/SignedLean/SignedMatching](src/III/SignedLean/SignedMatching.lean) | 175 | 12 | [Replay](../evidence/lean/III/SignedLean/SignedMatching.log) |
| [III/SignedLean/SignedParity](src/III/SignedLean/SignedParity.lean) | 75 | 5 | [Replay](../evidence/lean/III/SignedLean/SignedParity.log) |
| [III/SignedLean/SignedLines](src/III/SignedLean/SignedLines.lean) | 163 | 13 | [Replay](../evidence/lean/III/SignedLean/SignedLines.log) |
| [III/SignedLean/SignedEndpoints](src/III/SignedLean/SignedEndpoints.lean) | 116 | 7 | [Replay](../evidence/lean/III/SignedLean/SignedEndpoints.log) |
| [III/SignedLean/SignedCancellation](src/III/SignedLean/SignedCancellation.lean) | 115 | 5 | [Replay](../evidence/lean/III/SignedLean/SignedCancellation.log) |
| [III/SignedLean/SignedSharp](src/III/SignedLean/SignedSharp.lean) | 238 | 12 | [Replay](../evidence/lean/III/SignedLean/SignedSharp.log) |
| [III/SignedLean/SignedEvents](src/III/SignedLean/SignedEvents.lean) | 262 | 10 | [Replay](../evidence/lean/III/SignedLean/SignedEvents.log) |
| [III/SignedLean/SignedExtremal](src/III/SignedLean/SignedExtremal.lean) | 164 | 7 | [Replay](../evidence/lean/III/SignedLean/SignedExtremal.log) |
| [III/SignedLean/SignedPresentation](src/III/SignedLean/SignedPresentation.lean) | 124 | 4 | [Replay](../evidence/lean/III/SignedLean/SignedPresentation.log) |
| [III/SignedLean/SignedWitness](src/III/SignedLean/SignedWitness.lean) | 136 | 3 | [Replay](../evidence/lean/III/SignedLean/SignedWitness.log) |

## Group III/ThinLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/ThinLean/ThinSlice](src/III/ThinLean/ThinSlice.lean) | 139 | 11 | [Replay](../evidence/lean/III/ThinLean/ThinSlice.log) |
| [III/ThinLean/ThinPattern](src/III/ThinLean/ThinPattern.lean) | 162 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinPattern.log) |
| [III/ThinLean/ThinLinear](src/III/ThinLean/ThinLinear.lean) | 144 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinLinear.log) |
| [III/ThinLean/ThinTransform](src/III/ThinLean/ThinTransform.lean) | 112 | 7 | [Replay](../evidence/lean/III/ThinLean/ThinTransform.log) |
| [III/ThinLean/ThinInteger](src/III/ThinLean/ThinInteger.lean) | 68 | 2 | [Replay](../evidence/lean/III/ThinLean/ThinInteger.log) |
| [III/ThinLean/ThinRestriction](src/III/ThinLean/ThinRestriction.lean) | 109 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinRestriction.log) |
| [III/ThinLean/ThinSupport](src/III/ThinLean/ThinSupport.lean) | 102 | 6 | [Replay](../evidence/lean/III/ThinLean/ThinSupport.log) |
| [III/ThinLean/ThinSeparation](src/III/ThinLean/ThinSeparation.lean) | 79 | 4 | [Replay](../evidence/lean/III/ThinLean/ThinSeparation.log) |
| [III/ThinLean/ThinScalings](src/III/ThinLean/ThinScalings.lean) | 97 | 8 | [Replay](../evidence/lean/III/ThinLean/ThinScalings.log) |
| [III/ThinLean/ThinBlocks](src/III/ThinLean/ThinBlocks.lean) | 72 | 3 | [Replay](../evidence/lean/III/ThinLean/ThinBlocks.log) |
| [III/ThinLean/ThinOrbits](src/III/ThinLean/ThinOrbits.lean) | 100 | 4 | [Replay](../evidence/lean/III/ThinLean/ThinOrbits.log) |
| [III/ThinLean/ThinQuiver](src/III/ThinLean/ThinQuiver.lean) | 105 | 2 | [Replay](../evidence/lean/III/ThinLean/ThinQuiver.log) |
| [III/ThinLean/ThinVertices](src/III/ThinLean/ThinVertices.lean) | 132 | 9 | [Replay](../evidence/lean/III/ThinLean/ThinVertices.log) |
| [III/ThinLean/ThinPosets](src/III/ThinLean/ThinPosets.lean) | 105 | 3 | [Replay](../evidence/lean/III/ThinLean/ThinPosets.log) |
| [III/ThinLean/ThinNatural](src/III/ThinLean/ThinNatural.lean) | 133 | 6 | [Replay](../evidence/lean/III/ThinLean/ThinNatural.log) |
| [III/ThinLean/ThinComplete](src/III/ThinLean/ThinComplete.lean) | 100 | 5 | [Replay](../evidence/lean/III/ThinLean/ThinComplete.log) |
| [III/ThinLean/ThinParts](src/III/ThinLean/ThinParts.lean) | 86 | 5 | [Replay](../evidence/lean/III/ThinLean/ThinParts.log) |
| [III/ThinLean/ThinPaths](src/III/ThinLean/ThinPaths.lean) | 121 | 7 | [Replay](../evidence/lean/III/ThinLean/ThinPaths.log) |
| [III/ThinLean/ThinSplit](src/III/ThinLean/ThinSplit.lean) | 98 | 5 | [Replay](../evidence/lean/III/ThinLean/ThinSplit.log) |

## Group III/TightLean

| Input | Lines | Reports | Kernel evidence |
|---|---:|---:|---|
| [III/03/FieldReflection](src/III/03/FieldReflection.lean) | 1972 | 44 | [Replay](../evidence/lean/III/03/FieldReflection.log) |
| [III/TightLean/TightWindows](src/III/TightLean/TightWindows.lean) | 3021 | 56 | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| [III/TightLean/Flags](src/III/TightLean/Flags.lean) | 470 | 8 | [Replay](../evidence/lean/III/TightLean/Flags.log) |
| [III/TightLean/LocalExample](src/III/TightLean/LocalExample.lean) | 426 | 6 | [Replay](../evidence/lean/III/TightLean/LocalExample.log) |
| [III/TightLean/Powers](src/III/TightLean/Powers.lean) | 404 | 5 | [Replay](../evidence/lean/III/TightLean/Powers.log) |
| [III/TightLean/Scalar](src/III/TightLean/Scalar.lean) | 170 | 6 | [Replay](../evidence/lean/III/TightLean/Scalar.log) |
| [III/TightLean/Stairs](src/III/TightLean/Stairs.lean) | 793 | 11 | [Replay](../evidence/lean/III/TightLean/Stairs.log) |
| [III/TightLean/Third](src/III/TightLean/Third.lean) | 579 | 10 | [Replay](../evidence/lean/III/TightLean/Third.log) |
