# [Comparing all windows of equal rank in multiparameter persistence](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 011 · Agreement on rank windows](../../../families/011.md)

The rank of a map across a window cannot increase when that window grows. Sometimes the two ranks are exactly equal. At those windows, an interleaving forces isomorphisms of surviving images, and the isomorphisms have to agree with one another.

Collecting all these equalities gives a stable comparison stronger than ordinary rank erosion. A bound on the fibre dimensions of just one input controls its loss relative to interleaving. The [image approximation](../../II/04-Windows/README.md) gives a related algorithm based on a single test of diagram isomorphism.

## Lean formalization

The tight-window pseudometric, comparisons and candidate delays are covered in the formal model. The bit complexity of a complete implementation is a separate issue.

[dW_critical](../../../lean/src/III/TightLean/TightWindows.lean#L1829) · [Scope and replay logs](../../../families/011.md#lean-for-iii06)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 65–74](../../../volumes/PTG-III.pdf#page=65) · [Finite checks](../../../families/011.md#checks-for-iii06)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.06
```

## Citation

```bibtex
@misc{PTG-III-06-2026,
  title = {{Comparing all windows of equal rank in multiparameter persistence}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.06},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/06-Tight/paper.pdf}
}
```
