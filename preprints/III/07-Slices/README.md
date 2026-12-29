# [Sampling the matching distance in any dimension](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 005 · Optimizing over lines and bands](../../../families/005.md)

The matching distance takes a supremum over lines with strictly positive direction. Could the best value occur only in the limit as a line becomes parallel to a coordinate face?

A common lower bound and stabilization in each coordinate suffice for attainment on a genuine positive line. For prescribed finite grids the paper describes the optimization with quadratically many hyperplanes in fixed dimension. The number of lines needed in a universal sampling list is a separate quantity. [Diagonal bands](../08-Bands/README.md) let each observation see more than one line.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 75–99](../../../volumes/PTG-III.pdf#page=75) · [Finite checks](../../../families/005.md#checks-for-iii07)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.07
```

## Citation

```bibtex
@misc{PTG-III-07-2026,
  title = {{Sampling the matching distance in any dimension}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.07},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/07-Slices/paper.pdf}
}
```
