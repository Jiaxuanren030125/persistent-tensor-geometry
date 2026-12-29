# [Sharp grouping budgets for sparse Euclidean tensor measurements](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 013 · Inverting Euclidean tensor measurements](../../../families/013.md)

A tensor measurement starts with all labelled legs at one point. Suppose the observer can move only a limited number of legs before taking each reading. How many must move to distinguish sparse sums?

For graph tensors with at most $s\geq2$ types, put $k=1+\lfloor\log_2 s\rfloor$. With at least $4k$ legs the exact budget is $2k$. The corresponding budget can be much larger for abelian codes. The [finite-precision problem](../../II/22-Precision/README.md) limits the accuracy of the readings instead.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 359–383](../../../volumes/PTG-III.pdf#page=359) · [Finite checks](../../../families/013.md#checks-for-iii21)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.21
```

## Citation

```bibtex
@misc{PTG-III-21-2026,
  title = {{Sharp grouping budgets for sparse Euclidean tensor measurements}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.21},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/21-Grouping/paper.pdf}
}
```
