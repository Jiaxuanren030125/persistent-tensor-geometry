# [Sharp recovery of staircase sums from joint ranks](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 009 · Joint ranks of staircases](../../../families/009.md)

Each staircase starts at a common source. An observation at several grades counts the staircases that survive at all those grades. How many grades must a single observation be able to join?

For $N$ staircases with $m$ rows and real thresholds, the order needed for exact recovery is the smaller of $m$ and $1+\lfloor\log_2 N\rfloor$. Below that threshold the worst error at order $r$ is $1/(2r+2)$ in the normalized model. The [thin-sum theorem](../42-Trees/README.md) restricts repeated vertex spaces instead of the number of sampled grades.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 309–334](../../../volumes/PTG-III.pdf#page=309) · [Finite checks](../../../families/009.md#checks-for-iii19)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.19
```

## Citation

```bibtex
@misc{PTG-III-19-2026,
  title = {{Sharp recovery of staircase sums from joint ranks}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.19},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/19-Orders/paper.pdf}
}
```
