# Verification record for the three volumes

The register distinguishes mathematical arguments, formal statements, finite runs and file checks. None of these counts is a measure of originality.

## Manuscripts

| Check | Result |
|---|---:|
| Articles and introductions rebuilt separately | 125 |
| Merged pages | 2,304 |
| Individual and merged pages rendered in RGB | 4,608 |
| Bookmarks in the merged volumes | 1,973 |
| Internal or external link annotations in the merged volumes | 10,442 |
| Locations extracted from the auxiliary label files | 3,789 |
| Contribution locators assigned to individual pages | 439 |
| Of those, locators matched by an explicit LaTeX label | 418 |

The binder was replayed on the individual PDF files. The new copies agreed in extracted text on every page, outline structure, internal page targets and external URI targets. References to external articles are recorded destinations. This does not establish that every external site remains accessible.

The [typesetting record](TYPESETTING.md) retains 7,863 ChkTeX messages and 1,049 LaCheck lines. We checked mathematical half-open intervals, mixed text and math table columns, document terminators and missing destinations separately. Raw style feedback remains available.

## Lean

The [December 29 replay record](replay-20261229.txt) lists every successful step in the 23 group orders. The first column identifies the group. The remaining fields are the output of the [replay program](../lean/replay.py), including the module key and number of printed dependency reports. Each group used a fresh local build directory and a separate Lake provider pinned to the versions in the repository. The provider supplied the imported environment, including the earlier TDA library where required.

There are 277 rows because several groups share modules. The read-only integrity check compares the record with the inventory. To run the compiler and checker yourself, use the [Lean instructions](../REPRODUCE.md#lean-and-kernel-replay).

The [machine-readable register](../lean/modules.json) covers 220 unique project modules, 70,067 lines and 23 build groups. There are 2,603 axiom reports covering 2,602 distinct printed names. Some checks are collected downstream. A repeated report does not give a second theorem. The [public dependency list](../lean/support.json) contains 38 additional source files.

The release checks align declaration names and their dependency logs, including apostrophes in Lean identifiers. The allowed set is propext, Classical.choice and Quot.sound. Formal statements apply in their declared models. See [the formalization boundary](../lean/SCOPES.md) before interpreting a replay as a result about a literature problem.

## Finite runs

The [registered runs](replays.json) cover 255 invocations of 254 scripts. Volume II exercises one counting script twice with different arguments. The [ancillary evidence](auxiliary.json) records three more programs, excluded from the registered totals. All three can be checked independently using the auxiliary runner.

The [per-article index](../records/ByArticle.md) assigns direct Lean entry points to 24 papers and registered or auxiliary examples to 110 papers. An assignment is a reading route, not a completeness statement. A test that supports two papers is counted once in the program totals.

## Limits

Checking a proof term does not establish that its hypotheses were taken from the intended paper. Testing small fields does not establish the result over all fields. Matching the finite transcripts does not ensure an asymptotic estimate is correct. This record concerns the three volumes. The research catalog, editorial report, proof map and two one-page guides have a separate [render and compilation record](overview.json).

Use the [reproduction instructions](../REPRODUCE.md) to check an independent copy.
