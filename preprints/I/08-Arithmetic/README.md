# [Integral witnesses and the space of interleavings](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 022 · Spaces of interleavings](../../../families/022.md)

Fix a delay and retain every pair of maps that realizes an interleaving. As the input diagrams vary, what kinds of spaces can these witnesses form?

The comparison equations can encode integer polynomial systems, compatibly with change of coefficients. For sums of upset indicators the resulting spaces realize affine schemes of finite type over the integers up to explicit factors of units. The [study of successive delays](../../II/19-Progressions/README.md) asks which maps between witness spaces occur as the tolerance increases.

## Lean formalization

The multiplication gate and inverse identities are checked. The full realization of arbitrary schemes is a paper argument.

[multiplication](../../../lean/src/I/ArithmeticGate.lean#L36) · [Scope and replay logs](../../../families/022.md#lean-for-i08)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 88–98](../../../volumes/PTG-I.pdf#page=88) · [Finite checks](../../../families/022.md#checks-for-i08)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.08
```

## Citation

```bibtex
@misc{PTG-I-08-2026,
  title = {{Integral witnesses and the space of interleavings}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.08},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/08-Arithmetic/paper.pdf}
}
```
