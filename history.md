# History

## December 29, 2026

**Manuscript edition**

This date identifies the drafts and their accompanying mathematical files. The collection brings together 122 papers in three volumes. The introduction to each volume reflects its stage of the project. The [corrections](CORRECTIONS.md) and [public-question ledger](PUBLIC-QUESTIONS.md) give the current scope and known precedents.

Each paper has a dated citation linking to a fixed PDF. Use the [review guide](REVIEW.md) for a comparison of written arguments, Lean declarations and finite examples. The manuscript files and build instructions are self-contained apart from the listed software dependencies and cited external mathematics.

### Selected results in this edition

*Convex barcodes in the plane* ([family 001](families/001.md)). There is no uniform factor bounding the bottleneck distance by the interleaving distance for finite barcodes of compact convex intervals in the plane. A representation of directed costs by planar supports converts an earlier matrix construction into examples of arbitrarily large loss.

- [Convex intervals in the plane and generalized algebraic stability](preprints/III/05-Convex/paper.pdf) · [Description and proof](preprints/III/05-Convex/README.md)

*The size of rank-exact resolutions* ([family 002](families/002.md)). The first paper bounds the number of terms before cancellation. The second asks whether the scale of the bound can be attained when input size counts actual simplices. It constructs examples with many distinct signed rectangle coefficients in first homology.

- [Sharp bounds for rank-exact Betti tables in multiparameter persistence](preprints/III/01-Cubic/paper.pdf) · [Description and proof](preprints/III/01-Cubic/README.md)
- [How many signed rectangles can a filtration require?](preprints/III/02-Simplices/paper.pdf) · [Description](preprints/III/02-Simplices/README.md)

*Products across branches* ([family 014](families/014.md)). The first examples separate two ways of recording the images of cup products. The next constructions hold both kinds of images fixed and recover distances between point clouds from a measurement of multiplication itself.

- [Cup and partition barcodes with prescribed distances](preprints/I/S02-CupPartitions/paper.pdf) · [Description](preprints/I/S02-CupPartitions/README.md)
- [Finite metrics from an equilateral cup-product test](preprints/I/S03-RipsSpectrum/paper.pdf) · [Description](preprints/I/S03-RipsSpectrum/README.md)
- [Directional cup products on Euclidean Rips filtrations](preprints/I/S04-AnalyticClouds/paper.pdf) · [Description](preprints/I/S04-AnalyticClouds/README.md)

*Thin diagrams* ([family 008](families/008.md)). Joint matrix ranks recover the natural isomorphism class of a finite sum of thin diagrams on a finite poset. Each vertex space can occur at most once on either side of a test. Binary inputs may use a four-element test field.

- [Rank tests without repeated vertex spaces](preprints/III/42-Trees/paper.pdf) · [Description and proof](preprints/III/42-Trees/README.md)

See the [full manuscript map](FAMILIES.md) for all 63 families. The [corrections](CORRECTIONS.md) identify earlier solutions and distinguish results with different hypotheses.

## Editorial changes

The three volume introductions now carry reading directions on the title page. The individual research papers keep their original page numbers. The [one-page guides](guides/README.md) separate the compact planar example and planar cubic count from their additional manuscript claims. The [formal statement index](lean/STATEMENTS.md) gives one or more declaration locations for each directly linked paper.

## Reading the edition

The [research catalog](overview/Catalog.pdf) and [manuscript map](FAMILIES.md) organize the same 122 articles by question. The three [bound volumes](CONTENTS.md), individual manuscripts, Lean files, theorem labels and recorded experiments keep their identifiers and contents. The [reference guide](sources/Organization.md) describes the organizational model of the OpenAI mathematics repository. This collection has its own authorship, scope and editorial decisions.

### How to read a family

1. Start with the question and read the summary with its hypotheses. A number such as 002 identifies a family in this edition. It carries no rank or priority claim.
2. Read the first listed article for the principal argument. Companion articles supply constructions, quantitative refinements, counterexamples or additional regimes. When a later paper strengthens an earlier estimate, it can appear first.
3. For a published problem, follow its citation and read the qualification. The [question index](families/Questions.md) gives every record one primary home. For example, the homotopy comparison is filed in [025](families/025.md) and linked from [019](families/019.md).
4. For formal work, check the Lean scope, the source declarations and the replay log. A link may cover a lemma. Finite computations have separate links. The [proof map](overview/README.md) includes 78 selected declaration locations.

### What the numbers count

| Unit | Total | Meaning |
|---|---:|---|
| Subjects | 10 | One subject per page after the contents |
| Result families | 63 | 29 singles, 16 pairs, 11 triples and 7 groups of four |
| Manuscripts | 122 | 26 in volume I, 34 in II and 62 in III, excluding the three introductions |
| Published prompts and related records | 43 | 8 named conjecture records, 21 general questions and 14 records of other kinds |
| Families with a direct Lean entry | 21 | At least one linked paper in the existing evidence index |
| Manuscripts with a direct Lean entry | 24 | The scope varies by paper |
| Manuscripts with a finite check | 110 | Some scripts are shared |

These counts describe the arrangement of the research drafts. Whether a result is correct, original or a complete answer depends on its precise hypotheses, proof and prior literature. See the [corrections](CORRECTIONS.md) and [reproduction instructions](REPRODUCE.md#result-families).
