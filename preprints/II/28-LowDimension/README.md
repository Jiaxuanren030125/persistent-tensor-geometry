# [Planar matching, tree distortion and a sharp doubling obstruction](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 055 · Comparing metric spaces under different constraints](../../../families/055.md)

Two planar point clouds have the same number of points. Find a bijection that changes every pairwise distance as little as possible. The algorithm here returns a witness whose maximum additive distortion is at most 48 times the optimum.

The paper gives a factor of 40 for unrestricted correspondences and studies trees and spaces of small doubling dimension. The [line algorithm](../31-Line/README.md) obtains the exact cost for unrestricted correspondences. The [corrections](../../../CORRECTIONS.md) explain why a smaller proposed planar factor is excluded.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 571–599](../../../volumes/PTG-II.pdf#page=571) · [Finite checks](../../../families/055.md#checks-for-ii28)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.28
```

## Citation

```bibtex
@misc{PTG-II-28-2026,
  title = {{Planar matching, tree distortion and a sharp doubling obstruction}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.28},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/28-LowDimension/paper.pdf}
}
```
