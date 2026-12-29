# [What survives normalized stabilization?](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 044 · The mass of a common auxiliary](../../../families/044.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The later argument in [III.41](../41-DirectInverse/README.md) removes the one-sided rank factor for the global inverse estimate.

Divide the cost of stabilizing repeated copies by their number. Which parts of a diagram still force a positive cost? On a common grid, unmatched summands in each cell give a lower bound weighted by the volume left inside that cell.

For different grids the paper uses the number of ranks visible in centred windows, then resamples to improve the dependence on a one-sided dimension bound. The [direct inverse estimate](../41-DirectInverse/README.md) later removes this dependence for the global bound on bounded finite grids.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 734–750](../../../volumes/PTG-III.pdf#page=734) · [Finite checks](../../../families/044.md#checks-for-iii39)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.39
```

## Citation

```bibtex
@misc{PTG-III-39-2026,
  title = {{What survives normalized stabilization?}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.39},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/39-Uniform/paper.pdf}
}
```
