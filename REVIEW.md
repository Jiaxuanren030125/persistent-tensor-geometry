# How to review a result

Choose a single statement. Read the cited question, check the class of inputs and then follow the proof or the corresponding Lean declaration. The formalization and the paper can use different presentations of the same mathematical object. The two examples below identify the places where this matters.

## 1. Generalized algebraic stability

[One page](guides/Convex.pdf) · [Manuscript III.05](preprints/III/05-Convex/paper.pdf) · [Family 001](families/001.md) · [Scope](lean/notes/III-ConvexLean.md)

[Botnan and Lesnick, Conjecture 9.2](https://msp.org/agt/2018/18-6/agt-v18-n6-p01-s.pdf#page=68) asks for a constant depending on dimension. In testing the negative answer, first check the [interval convention](https://msp.org/agt/2018/18-6/agt-v18-n6-p01-s.pdf#page=10) against the [encoded plane statement](lean/src/III/ConvexLean/ConvexBarcodes.lean#L172). The examples have finite barcodes. A sloping edge can have infinitely many minimal points, so no finite-presentation assumption is made.

1. Read Theorems 1.1 and 2.1 and Section 3. The key geometric claim is that directed costs can be realized by convex supports in a fixed plane, including compatibility of shifted maps with composition.
2. The matrix obstruction is [earlier work by Ren](https://doi.org/10.5281/zenodo.24545866). Identify the two places where its inverse matrices and its matching deficiency enter the argument.
3. Inspect the [compact gap](lean/src/III/ConvexLean/ConvexCompact.lean#L125) and the [negative plane statement](lean/src/III/ConvexLean/ConvexStability.lean#L142). In the formal parameterization the prescribed gap is $c+2$ for positive odd $c$. The formal proof of the compact case does not extend automatically to the analytic smoothing argument.

## 2. The full rank-exact Betti count

[One page](guides/Cubic.pdf) · [Manuscript III.01](preprints/III/01-Cubic/paper.pdf) · [Family 002](families/002.md) · [Scope](lean/notes/III-CellularLean.md)

[Botnan, Oppermann, Oudot and Scoccola, Conjecture 5.30](https://arxiv.org/pdf/2208.00300v3#page=24) concerns a finitely presented module on the real plane. Count the summands in every degree, with multiplicity. A bound on a signed table after cancellation does not suffice. The [survey by Bauer, Brüstle and Scoccola](https://arxiv.org/pdf/2604.07022v2#page=20) explains the distinction.

1. Read Lemmas 2.1 and 2.2 and Proposition 9.1 on pages 3 and 11. For $g$ generators and $r$ relations the proposed cellular count is at most $(4(g+r)^2+2)g$. A minimal presentation has $g+r\le B$, the total ordinary Betti count.
2. Compare the [cover definition and Theorem 2.7](https://arxiv.org/pdf/2208.00300v3#page=10) with the [free-presentation interface](lean/src/III/CellularLean/Bridge/CellPresentation.lean) and the [right-minimality condition](lean/src/III/CellularLean/CellCompare.lean#L24).
3. Read [cubic_comparison](lean/src/III/CellularLean/Bridge/BOOS.lean#L94). The finite set of ordinary degrees must include zero and one. The comparison in this model uses the published existence and projective description when it is interpreted as a result about minimal resolutions. The sharp constants, all equality cases and the higher-dimensional estimates require their own checks.

## 3. What a stronger measurement adds

[Comparison table](records/Comparisons.md) · [Paper I.S04](preprints/I/S04-AnalyticClouds/README.md) · [Family 014](families/014.md)

For the 64-point example, keep the precise list of earlier measurements fixed. Determine which common output spaces and which masks the tests use. Then try the simpler joint test by concatenating two contractions. The example establishes a separation from the specified individual observations. It does not establish that a spectral measurement is necessary. This paper has finite computations and a written argument, with no direct Lean entry in the index.

## Replaying the formal examples

After the [Lean setup](REPRODUCE.md#lean-and-kernel-replay), from the repository root run

~~~sh
python -B lean/replay.py III/ConvexLean
python -B lean/replay.py III/CellularLean
~~~

The groups include nine and 46 compilation steps respectively. The second includes 24 files from the earlier cubic argument. The [statement index](lean/STATEMENTS.md) covers all directly linked papers. [Recorded evidence](evidence/README.md) distinguishes axiom reports, program runs, manuscript builds and file integrity checks.

## Interpreting the counts

| Register | What a record means |
|---|---|
| [63 families](FAMILIES.md) | An editorial grouping of manuscripts on related questions |
| [43 literature records](PUBLIC-QUESTIONS.md) | Eight conjecture entries, 21 question entries, nine limited cases, two examples, one direct corollary and two earlier answers |
| [287 selected contributions](CONTRIBUTIONS.md) | A list for review, with direct answers to literature questions excluded |
| [24 manuscripts linked to Lean](lean/STATEMENTS.md) | A navigation index. Some links support only a lemma or example |
| [110 manuscripts linked to finite checks](records/ByArticle.md) | Some programs are shared. A successful run applies only to the specified input and range |

The lists have different units and overlap. Adding the totals or interpreting them as the number of first solutions would be misleading. Consult [corrections and earlier work](CORRECTIONS.md) before drawing conclusions about priority.

## Reporting an issue

A useful report identifies the manuscript ID, section, page and exact assertion. Please state the assumed field, indexing category, parameter range and finiteness convention when relevant. For an example, give the smallest input you can and the observed discrepancy. For a Lean issue, identify the declaration and whether the problem concerns the formal statement, its interpretation, a dependency or the build. For earlier work, a citation with a theorem or page number is especially helpful.
