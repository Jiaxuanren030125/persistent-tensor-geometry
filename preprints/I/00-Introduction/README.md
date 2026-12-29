# [Persistent Tensor Geometry](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Volume I](../README.md) · Introduction

Two branches of a filtration can agree on every measurement made along a chain. What happens when classes from the two branches meet? A product at their common target asks how the incoming maps fit together. This question leads from ranks of single arrows to ranks of matrices and then to multilinear operations.

Volume I develops these comparisons and tests them on finite grids, diagrams over rings and Euclidean point clouds. The [directional cup-product examples](../S04-AnalyticClouds/README.md) give a case where a joint observation detects a difference that survives several separate tests.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 1–11](../../../volumes/PTG-I.pdf#page=1)

The source includes the contents files [english1.inc](english1.inc), [english2.inc](english2.inc).

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.00
```

## Citation

```bibtex
@misc{PTG-I-00-2026,
  title = {{Persistent Tensor Geometry}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.00},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/00-Introduction/paper.pdf}
}
```
