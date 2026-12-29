# [From inverse matrices to short reciprocal matchings](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 033 · Matching through directed paths](../../../families/033.md)

Two rectangular matrices multiply to the identity on the smaller space. Orient each allowed entry from its column to its row. Can each vertex on the smaller side be paired with a different vertex on the larger side by short paths in both directions?

The path bound grows as $O(\sqrt m\log(2m))$ in the number $m$ of distinct profiles on the smaller side. Arbitrary multiplicities are allowed. The [directed weakening problem](../../III/33-HardStairs/README.md) asks how hard it is to find the first radius for which the inverse equations themselves can be solved.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 228–243](../../../volumes/PTG-II.pdf#page=228) · [Finite checks](../../../families/033.md#checks-for-ii16)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.16
```

## Citation

```bibtex
@misc{PTG-II-16-2026,
  title = {{From inverse matrices to short reciprocal matchings}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.16},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/16-Staircase/paper.pdf}
}
```
