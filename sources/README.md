# Source map and coverage

See [How the reference collection is organized](Organization.md) for the 17 subjects, the distribution of manuscripts per family and the individual paper links. The [PTG manuscript map](../FAMILIES.md) uses its own subject divisions and identifiers.

The OpenAI mathematics [catalogue revision](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md) is pinned at commit 0364b3e06d1c3b91010358658966a9ae79491f15. The source map separates external theorems, analogies and original bridge arguments. It carries no claim of approval by the authors of the external manuscripts.

| Evidence | Extent | Interpretation |
|---|---:|---|
| Catalogue | 382 groups and 764 titles | One specific repository revision. |
| Abstract-level review | 762 | Two entries were screened by title alone. |
| Originals indexed locally | 203 files and 14,222 pages | Includes the earlier 57. A page count is not evidence of a line-by-line review. |
| Core guide | 8 papers and 2,513 pages | Targeted definitions, hypotheses and transfer failures. |
| Third-volume reading log | 95 records across 73 papers | Includes all 27 high-priority titles. |
| Core or third-volume passage record | 78 distinct papers | A union with overlaps removed. Other sources appear directly in the papers. |
| Upstream formalization metadata | 210 exact source-path matches | A path match is not a certificate for the whole manuscript or for a PTG conclusion. |

## Where to start

* [Eight core sources](Core.md) covers Euclidean and arithmetic tensor geometry, adelic comparisons and the four synthetic arithmetic cohomology manuscripts. The assertions retained and the obstacles to direct transfer are explicit.
* [Third-volume readings](Reading.md) records exact theorem or page locations and decisions to use, adapt or exclude proposed inputs.
* [Positive transfer operators](Transfer.md) compares the Yang–Mills material with graph bifiltrations. The PTG theorem does not assert a continuum mass gap or require one.
* [Indexed metadata](indexed.json), [screening catalogue](catalogue.json), [reading log](reading-records.json), [related references](related.json) and [transfer references](transfer-references.json) contain metadata and checksums. The original external reading collection is separate from these manuscripts.

Families 383, 385, 386 and 387 contain related number-theoretic manuscripts. An implication in arithmetic geometry is not in itself a stability theorem on a persistence module. The core guide states, for instance, what the operator calculations recover when only filtered linear data are present. Each article must name any additional source it uses as a premise. The algorithmic transfers depend on their own models of field operations, presentation size and access to ranks.

The screening codes order the initial review. A indicates high priority, B indicates that a mathematical bridge was needed, C indicates a reserve source, D indicates deferred material, and a dash indicates a title-only check. A decision to defer does not evaluate validity. See [measured counts](measurements.json).
