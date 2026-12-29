# [Large approximation gaps with bounded fibres and bounded lifetimes](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 031 · Hardness under restricted observations](../../../families/031.md)

Does a fixed bound on the number of classes present at any grade make interleavings easy to approximate? Even with a bound on the lifetime of every class, each fixed approximation factor admits hard instances. The size of the bounds depends on the factor.

Two cyclic group rings encode rows and columns of a grid. The paper follows the resulting local equations through the planar diagram. The [growing-width construction](../14-Width/README.md) strengthens the amount of local information that can be supplied without resolving the comparison.

## Lean formalization

The algebraic gap and local linear constraints are checked. The passage from those equations to every planar grade is a paper argument.

[ring_algebra_gap](../../../lean/src/II/CyclicPorts.lean#L1959) · [Scope and replay logs](../../../families/031.md#lean-for-ii13)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 181–187](../../../volumes/PTG-II.pdf#page=181) · [Finite checks](../../../families/031.md#checks-for-ii13)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.13
```

## Citation

```bibtex
@misc{PTG-II-13-2026,
  title = {{Large approximation gaps with bounded fibres and bounded lifetimes}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.13},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/13-LocalGaps/paper.pdf}
}
```
