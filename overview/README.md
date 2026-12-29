# Research catalog, report and formalization companion

[One-page statement guides](../guides/README.md) · [Review guide](../REVIEW.md) · [Lean statements](../lean/STATEMENTS.md)

[Research catalog](Catalog.pdf) · [LaTeX](Catalog.tex) · [Manuscript map by family](../FAMILIES.md) · [Article index](../families/README.md) · [Published questions](../families/Questions.md)

The 11-page research catalog gives one page to each of ten subjects after the contents. Family headings link to reading notes. Paper titles open individual manuscripts and Lean links open their coverage notes. The PDF links open the manuscript collection on GitHub. In a local checkout the Markdown map links to files by relative path.

[Research report](Report.pdf) · [LaTeX](Report.tex) · [Report notes](Report-notes.md) · [Proof map](ProofMap.pdf) · [LaTeX](ProofMap.tex) · [Proof map notes](ProofMap-notes.md)

The report develops the main mathematical comparisons. The formalization companion locates selected statements and describes the hypotheses and omissions of the machine-checked arguments. Each source link below resolves the file and declaration line printed in the companion. The replay link is the module log. Dependency reports for a declaration may appear in another module, especially in a final audit file.

The table contains 78 entry points verified against the actual Lean source lines. The [full formal register](../lean/README.md) includes other declarations and proof files. See [reproduction](../REPRODUCE.md) and the [source guide](../sources/README.md).

## The planar cubic comparison

[Companion page 2](ProofMap.pdf#page=2)

| Declaration | Lean source | Evidence |
|---|---|---|
| `FreePresentation` | [CellPresentation.lean · 25](../lean/src/III/CellularLean/Bridge/CellPresentation.lean#L25) | [Replay](../evidence/lean/III/CellularLean/Bridge/CellPresentation.log) |
| `RightMinimal` | [CellCompare.lean · 24](../lean/src/III/CellularLean/CellCompare.lean#L24) | [Replay](../evidence/lean/III/CellularLean/CellCompare.log) |
| `ByCovers` | [CellCompare.lean · 168](../lean/src/III/CellularLean/CellCompare.lean#L168) | [Replay](../evidence/lean/III/CellularLean/CellCompare.log) |
| `FreePresentation.compare` | [BOOS.lean · 41](../lean/src/III/CellularLean/Bridge/BOOS.lean#L41) | [Replay](../evidence/lean/III/CellularLean/Bridge/BOOS.log) |
| `cubic_comparison` | [BOOS.lean · 94](../lean/src/III/CellularLean/Bridge/BOOS.lean#L94) | [Replay](../evidence/lean/III/CellularLean/Bridge/BOOS.log) |

## Construction before comparison

[Companion page 3](ProofMap.pdf#page=3)

| Declaration | Lean source | Evidence |
|---|---|---|
| `cellular_exact` | [CellTop.lean · 219](../lean/src/III/CellularLean/CellTop.lean#L219) | [Replay](../evidence/lean/III/CellularLean/CellTop.log) |
| `ordinary_exists` | [CellResolution.lean · 102](../lean/src/III/CellularLean/CellResolution.lean#L102) | [Replay](../evidence/lean/III/CellularLean/CellResolution.log) |
| `plane_growth` | [CellPlane.lean · 67](../lean/src/III/CellularLean/CellPlane.lean#L67) | [Replay](../evidence/lean/III/CellularLean/CellPlane.log) |
| `real_cubic` | [CellResult.lean · 107](../lean/src/III/CellularLean/CellResult.lean#L107) | [Replay](../evidence/lean/III/CellularLean/CellResult.log) |
| `FreePresentation.construct` | [BOOS.lean · 26](../lean/src/III/CellularLean/Bridge/BOOS.lean#L26) | [Replay](../evidence/lean/III/CellularLean/Bridge/BOOS.log) |
| `term_retract` | [CellCompare.lean · 184](../lean/src/III/CellularLean/CellCompare.lean#L184) | [Replay](../evidence/lean/III/CellularLean/CellCompare.log) |
| `comparison` | [CellCount.lean · 108](../lean/src/III/CellularLean/CellCount.lean#L108) | [Replay](../evidence/lean/III/CellularLean/CellCount.log) |

## The four-flags inequality

[Companion page 4](ProofMap.pdf#page=4)

| Declaration | Lean source | Evidence |
|---|---|---|
| `homology_formula` | [FlagPencil.lean · 160](../lean/src/III/FlagLean/FlagPencil.lean#L160) | [Replay](../evidence/lean/III/FlagLean/FlagPencil.log) |
| `image_homology_eq` | [FlagImage.lean · 127](../lean/src/III/FlagLean/FlagImage.lean#L127) | [Replay](../evidence/lean/III/FlagLean/FlagImage.log) |
| `planar_four_flags` | [PlanarFourFlags.lean · 71](../lean/src/III/FlagLean/PlanarFourFlags.lean#L71) | [Replay](../evidence/lean/III/FlagLean/PlanarFourFlags.log) |
| `imageBeta_signed` | [FlagDifferential.lean · 92](../lean/src/III/FlagLean/FlagDifferential.lean#L92) | [Replay](../evidence/lean/III/FlagLean/FlagDifferential.log) |
| `finite_expression` | [FlagDifferential.lean · 103](../lean/src/III/FlagLean/FlagDifferential.lean#L103) | [Replay](../evidence/lean/III/FlagLean/FlagDifferential.log) |

## The cost of restoring odd grades

[Companion page 5](ProofMap.pdf#page=5)

| Declaration | Lean source | Evidence |
|---|---|---|
| `match_of_countShift` | [SignedMatching.lean · 154](../lean/src/III/SignedLean/SignedMatching.lean#L154) | [Replay](../evidence/lean/III/SignedLean/SignedMatching.log) |
| `countShift_iff_diagonals` | [SignedLines.lean · 142](../lean/src/III/SignedLean/SignedLines.lean#L142) | [Replay](../evidence/lean/III/SignedLean/SignedLines.log) |
| `Sharp.sharp_free` | [SignedSharp.lean · 209](../lean/src/III/SignedLean/SignedSharp.lean#L209) | [Replay](../evidence/lean/III/SignedLean/SignedSharp.log) |
| `signed_count_bound` | [SignedParity.lean · 53](../lean/src/III/SignedLean/SignedParity.lean#L53) | [Replay](../evidence/lean/III/SignedLean/SignedParity.log) |
| `HasEvents.signed_bound` | [SignedEvents.lean · 224](../lean/src/III/SignedLean/SignedEvents.lean#L224) | [Replay](../evidence/lean/III/SignedLean/SignedEvents.log) |
| `cancel_equal_signed` | [SignedCancellation.lean · 98](../lean/src/III/SignedLean/SignedCancellation.lean#L98) | [Replay](../evidence/lean/III/SignedLean/SignedCancellation.log) |
| `Sharp.sharp_events` | [SignedWitness.lean · 102](../lean/src/III/SignedLean/SignedWitness.lean#L102) | [Replay](../evidence/lean/III/SignedLean/SignedWitness.log) |

## From hooks to rectangles

[Companion page 6](ProofMap.pdf#page=6)

| Declaration | Lean source | Evidence |
|---|---|---|
| `kernel_preserved` | [Core.lean · 457](../lean/src/III/HookLean/HookDescent/Core.lean#L457) | [Replay](../evidence/lean/III/HookLean/HookDescent/Core.log) |
| `hooks_to_rectangles` | [Core.lean · 562](../lean/src/III/HookLean/HookDescent/Core.lean#L562) | [Replay](../evidence/lean/III/HookLean/HookDescent/Core.log) |
| `Diagram.quotientIso` | [Diagrams.lean · 325](../lean/src/III/HookLean/HookDescent/Diagrams.lean#L325) | [Replay](../evidence/lean/III/HookLean/HookDescent/Diagrams.log) |
| `Diagram.hooks_to_rectangles` | [Diagrams.lean · 446](../lean/src/III/HookLean/HookDescent/Diagrams.lean#L446) | [Replay](../evidence/lean/III/HookLean/HookDescent/Diagrams.log) |
| `Gap.Planar.distances` | [Examples.lean · 322](../lean/src/III/HookLean/HookDescent/Examples.lean#L322) | [Replay](../evidence/lean/III/HookLean/HookDescent/Examples.log) |
| `Diagram.exact_unbounded_family` | [Family.lean · 484](../lean/src/III/HookLean/HookDescent/Family.lean#L484) | [Replay](../evidence/lean/III/HookLean/HookDescent/Family.log) |
| `Sharp.sharpness` | [Sharpness.lean · 296](../lean/src/III/HookLean/HookDescent/Sharpness.lean#L296) | [Replay](../evidence/lean/III/HookLean/HookDescent/Sharpness.log) |

## A gap for every barcode

[Companion page 7](ProofMap.pdf#page=7)

| Declaration | Lean source | Evidence |
|---|---|---|
| `convex_realization` | [ConvexEmbedding.lean · 156](../lean/src/III/ConvexLean/ConvexEmbedding.lean#L156) | [Replay](../evidence/lean/III/ConvexLean/ConvexEmbedding.log) |
| `of_deficit` | [ConvexGraph.lean · 163](../lean/src/III/ConvexLean/ConvexGraph.lean#L163) | [Replay](../evidence/lean/III/ConvexLean/ConvexGraph.log) |
| `closed_convex_examples` | [ConvexStability.lean · 118](../lean/src/III/ConvexLean/ConvexStability.lean#L118) | [Replay](../evidence/lean/III/ConvexLean/ConvexStability.log) |
| `exact_convex_gap` | [ConvexStability.lean · 125](../lean/src/III/ConvexLean/ConvexStability.lean#L125) | [Replay](../evidence/lean/III/ConvexLean/ConvexStability.log) |
| `botnan_lesnick_9_2_false` | [ConvexStability.lean · 142](../lean/src/III/ConvexLean/ConvexStability.lean#L142) | [Replay](../evidence/lean/III/ConvexLean/ConvexStability.log) |
| `Corner.cut_recovery` | [ConvexWindow.lean · 94](../lean/src/III/ConvexLean/ConvexWindow.lean#L94) | [Replay](../evidence/lean/III/ConvexLean/ConvexWindow.log) |
| `compact_convex_examples` | [ConvexCompact.lean · 99](../lean/src/III/ConvexLean/ConvexCompact.lean#L99) | [Replay](../evidence/lean/III/ConvexLean/ConvexCompact.log) |
| `exact_compact_gap` | [ConvexCompact.lean · 125](../lean/src/III/ConvexLean/ConvexCompact.lean#L125) | [Replay](../evidence/lean/III/ConvexLean/ConvexCompact.log) |

## One isomorphism on all tight windows

[Companion page 8](ProofMap.pdf#page=8)

| Declaration | Lean source | Evidence |
|---|---|---|
| `ImageIso` | [TightWindows.lean · 187](../lean/src/III/TightLean/TightWindows.lean#L187) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `W` | [TightWindows.lean · 208](../lean/src/III/TightLean/TightWindows.lean#L208) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `dR_le_dW` | [TightWindows.lean · 422](../lean/src/III/TightLean/TightWindows.lean#L422) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `dW_le_dI` | [TightWindows.lean · 425](../lean/src/III/TightLean/TightWindows.lean#L425) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `dW_triangle` | [TightWindows.lean · 434](../lean/src/III/TightLean/TightWindows.lean#L434) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `dI_le_factor_dW` | [TightWindows.lean · 781](../lean/src/III/TightLean/TightWindows.lean#L781) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `dW_critical` | [TightWindows.lean · 1829](../lean/src/III/TightLean/TightWindows.lean#L1829) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `Records.finite_test` | [TightWindows.lean · 2133](../lean/src/III/TightLean/TightWindows.lean#L2133) | [Replay](../evidence/lean/III/TightLean/TightWindows.log) |
| `Third.separation` | [Third.lean · 507](../lean/src/III/TightLean/Third.lean#L507) | [Replay](../evidence/lean/III/TightLean/Third.log) |

## Compactness and the choice of lattice

[Companion page 9](ProofMap.pdf#page=9)

| Declaration | Lean source | Evidence |
|---|---|---|
| `obsIso_iff_lower` | [Compact.lean · 483](../lean/src/III/CompactLean/Compact.lean#L483) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `cost_first` | [Compact.lean · 954](../lean/src/III/CompactLean/Compact.lean#L954) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `sampled_rank` | [Compact.lean · 1094](../lean/src/III/CompactLean/Compact.lean#L1094) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `necessity_false` | [Compact.lean · 1199](../lean/src/III/CompactLean/Compact.lean#L1199) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `line_theorem` | [Compact.lean · 1245](../lean/src/III/CompactLean/Compact.lean#L1245) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `align` | [Compact.lean · 1324](../lean/src/III/CompactLean/Compact.lean#L1324) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `robust_detect` | [Compact.lean · 1464](../lean/src/III/CompactLean/Compact.lean#L1464) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `simultaneous_counterexample` | [Compact.lean · 1558](../lean/src/III/CompactLean/Compact.lean#L1558) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |
| `metric_counterexample` | [Compact.lean · 1581](../lean/src/III/CompactLean/Compact.lean#L1581) | [Replay](../evidence/lean/III/CompactLean/Compact.log) |

## Three meanings of interleaving

[Companion page 10](ProofMap.pdf#page=10)

| Declaration | Lean source | Evidence |
|---|---|---|
| `Bridge.Delay.Whole.coherent` | [Bridge.lean · 119](../lean/src/III/01/Bridge.lean#L119) | [Replay](../evidence/lean/III/01/Bridge.log) |
| `Bridge.Delay.HI.compatible` | [Replacements.lean · 107](../lean/src/III/01/Replacements.lean#L107) | [Replay](../evidence/lean/III/01/Replacements.log) |
| `ArrayModel.whole_iff` | [ModelCriterion.lean · 149](../lean/src/III/01/ModelCriterion.lean#L149) | [Replay](../evidence/lean/III/01/ModelCriterion.log) |
| `Tagged.hi_iff` | [StrictModel.lean · 159](../lean/src/III/01/StrictModel.lean#L159) | [Replay](../evidence/lean/III/01/StrictModel.log) |
| `Tagged.double_hi` | [StrictModel.lean · 167](../lean/src/III/01/StrictModel.lean#L167) | [Replay](../evidence/lean/III/01/StrictModel.log) |
| `Phases.uniform_triple` | [RealPhases.lean · 136](../lean/src/III/01/RealPhases.lean#L136) | [Replay](../evidence/lean/III/01/RealPhases.log) |
| `Phases.no_factor` | [RealPhases.lean · 146](../lean/src/III/01/RealPhases.lean#L146) | [Replay](../evidence/lean/III/01/RealPhases.log) |

## The cost of a common summand

[Companion page 11](ProofMap.pdf#page=11)

| Declaration | Lean source | Evidence |
|---|---|---|
| `Grid` | [PTGInterpolation.lean · 30](../lean/src/III/02/PTGInterpolation.lean#L30) | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |
| `Grid.Link.image_mass_pair` | [PTGInterpolation.lean · 746](../lean/src/III/02/PTGInterpolation.lean#L746) | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |
| `interpolation` | [PTGInterpolation.lean · 945](../lean/src/III/02/PTGInterpolation.lean#L945) | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |
| `feasible` | [PTGInterpolation.lean · 1013](../lean/src/III/02/PTGInterpolation.lean#L1013) | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |
| `refine_witness` | [PTGInterpolation.lean · 1037](../lean/src/III/02/PTGInterpolation.lean#L1037) | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |
| `refinement` | [PTGInterpolation.lean · 1063](../lean/src/III/02/PTGInterpolation.lean#L1063) | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |
| `cost_limit` | [PTGInterpolation.lean · 1069](../lean/src/III/02/PTGInterpolation.lean#L1069) | [Replay](../evidence/lean/III/02/PTGInterpolation.log) |

## Width-one ranks of thin sums

[Companion page 12](ProofMap.pdf#page=12)

| Declaration | Lean source | Evidence |
|---|---|---|
| `probe_formula` | [ThinComplete.lean · 43](../lean/src/III/ThinLean/ThinComplete.lean#L43) | [Replay](../evidence/lean/III/ThinLean/ThinComplete.log) |
| `rank_complete_all` | [ThinSplit.lean · 79](../lean/src/III/ThinLean/ThinSplit.lean#L79) | [Replay](../evidence/lean/III/ThinLean/ThinSplit.log) |
| `rank_complete_gt_two` | [SelectorComplete.lean · 22](../lean/src/III/SelectorLean/SelectorComplete.lean#L22) | [Replay](../evidence/lean/III/SelectorLean/SelectorComplete.log) |
| `rank_complete_infinite` | [SelectorComplete.lean · 33](../lean/src/III/SelectorLean/SelectorComplete.lean#L33) | [Replay](../evidence/lean/III/SelectorLean/SelectorComplete.log) |
| `rank_complete_extension` | [SelectorComplete.lean · 41](../lean/src/III/SelectorLean/SelectorComplete.lean#L41) | [Replay](../evidence/lean/III/SelectorLean/SelectorComplete.log) |
| `rank_complete_ratFunc` | [SelectorComplete.lean · 54](../lean/src/III/SelectorLean/SelectorComplete.lean#L54) | [Replay](../evidence/lean/III/SelectorLean/SelectorComplete.log) |
| `rank_complete_binary` | [SelectorFour.lean · 27](../lean/src/III/SelectorLean/SelectorFour.lean#L27) | [Replay](../evidence/lean/III/SelectorLean/SelectorFour.log) |
