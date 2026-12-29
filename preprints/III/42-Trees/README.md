# [Rank tests without repeated vertex spaces](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 008 · Thin sums without repeated spaces](../../../families/008.md)

A thin diagram has dimension at most one at every vertex. A direct sum of thin diagrams can have large fibres, and individual arrow ranks may hide which arrows belong to the same summand. Can rank tests recover the sum while using each vertex space at most once on either side?

On any finite poset the answer is positive. Coefficients in the original field suffice when it has more than two elements. For binary inputs the tests may use four elements and still detect isomorphism over the original field. The [general grid classification](../../I/S01-RepeatedGrades/README.md) shows why the thin-sum hypothesis matters.

## Lean formalization

The tests recover finite sums of thin diagrams in the indicated field models. Binary inputs may use a four-element test field. The integration argument and query lower bounds require paper review.

[rank_complete_gt_two](../../../lean/src/III/SelectorLean/SelectorComplete.lean#L22) · [rank_complete_binary](../../../lean/src/III/SelectorLean/SelectorFour.lean#L27) · [Scope and replay logs](../../../families/008.md#lean-for-iii42)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 790–801](../../../volumes/PTG-III.pdf#page=790) · [Finite checks](../../../families/008.md#checks-for-iii42)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.42
```

## Citation

```bibtex
@misc{PTG-III-42-2026,
  title = {{Rank tests without repeated vertex spaces}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.42},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/42-Trees/paper.pdf}
}
```
