# [Polynomial peaks on grids and the precision of averaged persistence ranks](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 059 · Recovering ordered data after deletions](../../../families/059.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The observation credited to Carla Groenland in the published article is prior work. The ordered-array recovery question has one shared record with III.54.

Given a nonempty set of integer grid points, how large a degree is needed for a polynomial to outweigh all its other values at one point? On a side-$n$ cube in dimension $d$, the optimal degree has order $d n^{d/(d+1)}$ with absolute constants.

This concentration estimate controls how accurately certain averages must be known after levels are deleted. The complete collection of subarrays may identify an ordered array even when its exact means do not. The [deletion experiments](../54-Deletions/README.md) realize the information loss in persistence modules.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 1110–1138](../../../volumes/PTG-III.pdf#page=1110) · [Finite checks](../../../families/059.md#checks-for-iii55)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.55
```

## Citation

```bibtex
@misc{PTG-III-55-2026,
  title = {{Polynomial peaks on grids and the precision of averaged persistence ranks}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.55},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/55-Peaks/paper.pdf}
}
```
