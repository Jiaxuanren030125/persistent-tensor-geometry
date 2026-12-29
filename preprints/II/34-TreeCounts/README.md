# [Counting low-distortion bijections between trees](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 055 · Comparing metric spaces under different constraints](../../../families/055.md)

Given two trees and a budget for the change in pairwise distances, how many bijections stay within budget? A diameter calculation permits a branch to be checked using a bounded number of distinguished labels.

Combining these local checks with a cited Boolean tensor contraction theorem gives a counting algorithm for marked weighted trees. For unweighted caterpillars the paper computes the whole histogram of distortions in subexponential time. The [decision problem](../31-Line/README.md) asks whether any admissible bijection exists.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 659–680](../../../volumes/PTG-II.pdf#page=659) · [Finite checks](../../../families/055.md#checks-for-ii34)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.34
```

## Citation

```bibtex
@misc{PTG-II-34-2026,
  title = {{Counting low-distortion bijections between trees}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.34},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/34-TreeCounts/paper.pdf}
}
```
