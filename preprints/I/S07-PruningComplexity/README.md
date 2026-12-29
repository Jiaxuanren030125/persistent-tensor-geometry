# [Graph colouring and the complexity of pruning distance](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 006 · Pruning and interleavings](../../../families/006.md)

Computing a pruning at a fixed scale is one step in comparing two modules. Determining the smallest delay allowed by all the pruning conditions is a different problem.

For explicit rational grids over a fixed finite field, deciding whether the pruning distance is at most one is NP-complete. A graph-colouring construction encodes a truncated chromatic number even when the ordinary interleaving distance is known in advance. The [two-bar examples](../02-Pruning/README.md) explain how the metrics can diverge already on small inputs.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 255–269](../../../volumes/PTG-I.pdf#page=255) · [Finite checks](../../../families/006.md#checks-for-is07)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.S07
```

## Citation

```bibtex
@misc{PTG-I-S07-2026,
  title = {{Graph colouring and the complexity of pruning distance}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.S07},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/S07-PruningComplexity/paper.pdf}
}
```
