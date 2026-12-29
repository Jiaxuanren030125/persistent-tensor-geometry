# [How many signed rectangles can a filtration require?](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 002 · The size of rank-exact resolutions](../../../families/002.md)

An algebraic presentation can hide the cost of realizing its relations by simplices. Can a filtration with only $N$ simplices already require a cubic number of signed rectangles in the plane?

The paper constructs simplex-wise filtrations with that many distinct nonzero coefficients in first homology. In every fixed dimension $d\geq2$, the corresponding examples on an $N$-by-$\cdots$-by-$N$ grid reach order $N^{2d-1}$. This complements the [bound for resolutions](../01-Cubic/README.md), in which a repeated summand is counted with its multiplicity.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 33–40](../../../volumes/PTG-III.pdf#page=33) · [Finite checks](../../../families/002.md#checks-for-iii02)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.02
```

## Citation

```bibtex
@misc{PTG-III-02-2026,
  title = {{How many signed rectangles can a filtration require?}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.02},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/02-Simplices/paper.pdf}
}
```
