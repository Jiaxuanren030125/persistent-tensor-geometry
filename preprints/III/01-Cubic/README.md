# [Sharp bounds for rank-exact Betti tables in multiparameter persistence](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 002 · The size of rank-exact resolutions](../../../families/002.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The planar cubic estimate is the response to Conjecture 5.30. The sharp formula, the equality cases and the higher-dimensional bounds are additional manuscript claims.

The alternating sum of a resolution forgets every pair of identical terms that occurs with opposite signs. Counting what remains can therefore underestimate the work needed to write down the resolution itself. Botnan, Oppermann, Oudot and Scoccola asked for a cubic bound on the full count in two parameters.

If the ordinary minimal free resolution has $B$ summands, the planar comparison gives at most $6B^3$ hook summands before cancellation. The manuscript goes on to propose the exact planar maximum, with a different leading coefficient over the two-element field. The [simplicial construction](../02-Simplices/README.md) changes the unit of input size from Betti entries to simplices.

## Lean formalization

The formal comparison gives the planar cubic upper bound for the specified free presentation and right-minimal covers. The published categorical identification uses external results. The exact maximum and higher-dimensional sharpness require paper review.

[cubic_comparison](../../../lean/src/III/CellularLean/Bridge/BOOS.lean#L94) · [real_cubic](../../../lean/src/III/CellularLean/CellResult.lean#L107) · [Scope and replay logs](../../../families/002.md#lean-for-iii01)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 15–32](../../../volumes/PTG-III.pdf#page=15) · [Finite checks](../../../families/002.md#checks-for-iii01)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.01
```

## Citation

```bibtex
@misc{PTG-III-01-2026,
  title = {{Sharp bounds for rank-exact Betti tables in multiparameter persistence}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.01},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/01-Cubic/paper.pdf}
}
```
