# [The cost of detecting patterns in local persistence data](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 042 · Local tests and finite memory](../../../families/042.md)

A forbidden pattern may be certified by a few grades once their locations are known. How many observations does it take to find those grades?

At the specified resolution of order $1/(\log n)^2$, the paper gives a promise problem requiring order $\sqrt n$ local rank queries with a fixed list but only order $\log n$ queries with adaptation. Requiring access to the individual entries changes the cost again. The [finite-memory study](../49-Memory/README.md) considers limits on what an observer can store.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 1034–1058](../../../volumes/PTG-III.pdf#page=1034) · [Finite checks](../../../families/042.md#checks-for-iii52)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.52
```

## Citation

```bibtex
@misc{PTG-III-52-2026,
  title = {{The cost of detecting patterns in local persistence data}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.52},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/52-Removal/paper.pdf}
}
```
