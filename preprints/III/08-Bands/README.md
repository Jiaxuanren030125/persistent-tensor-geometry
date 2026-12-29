# [Exact matching distances on diagonal bands](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 005 · Optimizing over lines and bands](../../../families/005.md)

Restricting a diagram to a diagonal band retains some comparisons between different lines. Dey and Xin proposed varying the band and its scale, then taking the supremum of the resulting bottleneck distances.

For finite presentations and finite cuts, the paper gives an exact polynomial-time algorithm under the specified interval-decomposition hypothesis and tests the hypothesis itself. Without it the supremum can fail to be attained, and threshold decision becomes NP-complete over fixed finite fields. The [positive-line problem](../07-Slices/README.md) has a separate attainment criterion.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 100–121](../../../volumes/PTG-III.pdf#page=100) · [Finite checks](../../../families/005.md#checks-for-iii08)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.08
```

## Citation

```bibtex
@misc{PTG-III-08-2026,
  title = {{Exact matching distances on diagonal bands}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.08},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/08-Bands/paper.pdf}
}
```
