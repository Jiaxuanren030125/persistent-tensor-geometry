# Persistent Tensor Geometry

This repository contains mathematical manuscripts and supporting proofs on multiparameter persistence. The [catalog](overview/Catalog.pdf) describes **63 result families** across ten subjects. The [manuscript map](FAMILIES.md) gives short abstracts and links to all **122 papers**.

Two branches of a filtration meet at a common grade. Each contributes a line to the vector space there. Do the lines coincide, or do they span a plane? The incoming maps each have rank one in either case. Put the maps side by side and the rank becomes one in the first case and two in the second.

We study how far this observation extends. Which collections of maps and products have to be measured together? When do those measurements determine a persistence module? How stable is reconstruction, and how much does it cost?

## Selected results

**[Convex barcodes in the plane](preprints/III/05-Convex/README.md).** Two modules can have interleaving distance one and barcode bottleneck distance 101. The paper constructs such examples with any odd integer greater than one in place of 101, over every field, using finite sums of compact convex intervals in the plane. The number of supporting directions grows. This addresses [Botnan and Lesnick's Conjecture 9.2](https://msp.org/agt/2018/18-6/agt-v18-n6-p01-s.pdf#page=68). See the [one-page argument](guides/Convex.pdf) and the [formal compact example](lean/src/III/ConvexLean/ConvexCompact.lean#L125).

**[Counting hooks before cancellation](preprints/III/01-Cubic/README.md).** In a signed table, two identical terms of opposite parity can cancel. How large can the full table be? For a finitely presented planar module with total ordinary Betti count $B$, the proposed answer to [Conjecture 5.30](https://arxiv.org/pdf/2208.00300v3#page=24) bounds the total rank-exact count by $6B^3$. The [one-page argument](guides/Cubic.pdf) explains the count. The [Lean comparison](lean/notes/III-CellularLean.md) uses a free presentation and right-minimal covers. The exact maximum and higher-dimensional bounds are separate manuscript claims.

**[A product across branches](preprints/I/S04-AnalyticClouds/README.md).** Two clouds of 64 points agree on ordinary persistence, cup-power and partition images, and the individual analytic ranks tested in the paper. A single directional measurement of their degree-one products recovers the homotopy interleaving distance. The [comparison table](records/Comparisons.md) also identifies simpler joint tests that distinguish the same examples.

**[Ranks without repeated spaces](preprints/III/42-Trees/README.md).** For finite sums of thin diagrams on a finite poset, consider block rank tests using each vertex at most once on each side. Taken together, these ranks determine the sum up to natural isomorphism. The [binary case](lean/src/III/SelectorLean/SelectorFour.lean#L27) allows tests over the four-element field and recovers isomorphism over the original field.

## Navigating the collection

- [Research report](overview/Report.pdf) and [proof map](overview/ProofMap.pdf). The first develops the main examples. The second locates selected Lean declarations and their hypotheses.
- [Manuscripts](preprints/README.md). Each paper has a description, related results, a PDF, LaTeX source, build instructions and a citation.
- [Published questions](families/Questions.md) and [corrections](CORRECTIONS.md). Check the original formulation, earlier answers and any later refinements before citing a claim.
- [Lean statements](lean/STATEMENTS.md), [formalization scope](lean/SCOPES.md) and [reproduction](REPRODUCE.md). These separate kernel checks, finite experiments and written arguments.
- [Review guide](REVIEW.md). Start with a specific claim and compare its hypotheses with the cited question.

| Volume | Subject | Papers | Pages |
|---|---|---:|---:|
| [I](volumes/PTG-I.pdf) | Joint observations in multiparameter persistence | 26 | 314 |
| [II](volumes/PTG-II.pdf) | Realization, coefficients and computation | 34 | 680 |
| [III](volumes/PTG-III.pdf) | Reconstruction and comparison | 62 | 1,310 |

## How the research was conducted

The project began by asking how Euclidean tensor geometry, arithmetic tensor geometry and synthetic arithmetic cohomology could inform questions about filtered objects. The [source guide](sources/Core.md) identifies the mathematical inputs and where an analogy stops. Each new passage to persistence requires its own argument.

AI tools were used extensively to develop conjectures, propose and criticize proofs, search for counterexamples, write code and prepare the manuscripts. This collection is an independent research project. The cited authors and OpenAI have not endorsed these claims.

The manuscripts are research drafts at different stages of verification. Direct Lean entries are available for 24 papers, sometimes for one intermediate step. All 220 distinct project modules were compiled and replayed against their pinned imports. See the [verification record](evidence/README.md). A formal proof checks its encoded statement. Whether that statement matches a published conjecture requires a mathematical comparison.

The [43 literature records](PUBLIC-QUESTIONS.md) include restricted cases, examples and earlier solutions. The collection has not undergone external peer review, and priority is unconfirmed.

## Versions and citations

December 29, 2026 is the manuscript date. See the [edition history](history.md) and [notes on sources and attribution](NOTICES.md). Cite an individual paper using its directory entry or the [collected BibTeX records](CITATIONS.bib). To report a correction, please identify the paper, page and precise step in question as described in the [review guide](REVIEW.md#reporting-an-issue).
