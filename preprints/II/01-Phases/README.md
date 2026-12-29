# [The exact cost of rectifying finitely many time phases](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 025 · The price of homotopy rectification](../../../families/025.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** Earlier public formalization notes already identify a problem with the published rounding step. This paper studies the quantitative dependence on the number of phases.

For a pair of filtrations that change only finitely often, the times at which they change have a useful geometry. Reduce the two lists of critical times modulo twice the proposed delay, after shifting the second list by one delay. The largest empty arc lets one shorten the cost of rectification.

If there are $n$ distinct phases, this gives a sharp factor $3-2/n$ for the outer comparison, even for odd $n$. The [uniform comparison](../02-Triple/README.md) explains what happens as the phase count grows.

## Lean formalization

The linked real-indexed witnesses have delays $(1,3-2/n,3-2/n)$. The general phase upper bound and finite CW realization are separate steps.

[uniform_triple](../../../lean/src/III/01/RealPhases.lean#L136) · [Scope and replay logs](../../../families/025.md#lean-for-ii01)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 12–18](../../../volumes/PTG-II.pdf#page=12) · [Finite checks](../../../families/025.md#checks-for-ii01)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.01
```

## Citation

```bibtex
@misc{PTG-II-01-2026,
  title = {{The exact cost of rectifying finitely many time phases}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.01},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/01-Phases/paper.pdf}
}
```
