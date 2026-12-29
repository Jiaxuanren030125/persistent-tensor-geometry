# [The largest stable distance after extension of scalars](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 026 · Universality after changing fields](../../../families/026.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The ordinary degree-zero counterexample is due to Kaiwen Jin. The question treated here is restricted to positive degrees, at least two parameters and realizable endpoints.

If two modules arise from sublevel sets, does interleaving give the largest distance stable under uniform perturbations of their defining functions? In at least two parameters and positive homological degree, the answer proposed here depends on whether the coefficient field is its own prime subfield.

The obstruction appears when changing coefficients permits maps that cannot be realized at the same geometric cost. A [companion estimate](../04-Windows/README.md) bounds how much a field extension can change the distance when fibre dimensions are bounded.

## Lean formalization

The real field-extension gap has an explicit model. The classification of topologically realizable inputs is a separate paper argument.

[primitive_separation](../../../lean/src/II/FieldGap.lean#L3049) · [Scope and replay logs](../../../families/026.md#lean-for-ii03)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 37–55](../../../volumes/PTG-II.pdf#page=37) · [Finite checks](../../../families/026.md#checks-for-ii03)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.03
```

## Citation

```bibtex
@misc{PTG-II-03-2026,
  title = {{The largest stable distance after extension of scalars}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.03},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/03-Universality/paper.pdf}
}
```
