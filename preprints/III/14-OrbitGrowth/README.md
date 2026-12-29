# [Factorial compression in tensor rank recovery](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 037 · The cost of external tensor probes](../../../families/037.md)

For $b$ distinct eigenvalues there are $b!$ possible orderings. The observer would like to move between these orderings without writing a separate system of equations for each one.

A mixed-radix construction implements the long shift with only polynomially many linear equations. In the normalization of the [tensor-order problem](../13-Orbit/README.md), this improves the upper constant for the logarithm of the expanded dimension from $2$ to $\sqrt{2}$. The construction uses the allowed permutations of tensor factors.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 203–220](../../../volumes/PTG-III.pdf#page=203) · [Finite checks](../../../families/037.md#checks-for-iii14)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.14
```

## Citation

```bibtex
@misc{PTG-III-14-2026,
  title = {{Factorial compression in tensor rank recovery}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.14},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/14-OrbitGrowth/paper.pdf}
}
```
