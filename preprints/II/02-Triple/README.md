# [The optimal rectification factor for homotopy interleavings](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 025 · The price of homotopy rectification](../../../families/025.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The public proof notes precede this construction. The later comparison in [III.09](../../III/09-Middle/README.md) concerns the two stronger distances.

A pair of maps can commute up to homotopy at every time but fail to give a comparison between whole diagrams. For integer time, the examples here start with a homotopy commutative comparison at step $m$ and require step $3m-1$ even after passing to the localization of diagrams.

For real time the corresponding ratios approach three. The [later construction](../../III/09-Middle/README.md) isolates the difference between the two stronger distances by making the intermediate comparison cost only one.

## Lean formalization

Shares the real witnesses with II.01. Localization and sharp lower examples are formalized. The integer construction and the general upper bound require paper review.

[no_factor](../../../lean/src/III/01/RealPhases.lean#L146) · [Scope and replay logs](../../../families/025.md#lean-for-ii02)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 19–36](../../../volumes/PTG-II.pdf#page=19) · [Finite checks](../../../families/025.md#checks-for-ii02)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.02
```

## Citation

```bibtex
@misc{PTG-II-02-2026,
  title = {{The optimal rectification factor for homotopy interleavings}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.02},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/02-Triple/paper.pdf}
}
```
