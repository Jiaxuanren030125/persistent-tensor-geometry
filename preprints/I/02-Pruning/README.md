# [The pruning distance is discontinuous on two-bar diagrams](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 006 · Pruning and interleavings](../../../families/006.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The two qualitative comparisons have earlier counterexamples by Pineda Montoya. The two-bar computation is given here for its small size and explicit feasible scales.

On a family of diagrams built from two bars, the interleaving distance gives the usual metric on a closed interval. Pruning gives the same set a discrete metric. Thus a continuous path for one comparison can consist of isolated points for the other.

The computation follows the admissible submodules through every pruning scale. The [quadratic bound](../../II/17-Quadratic/README.md) treats the reverse ratio under a dimension bound.

## Lean formalization

The two-bar coordinate model and the two distances are checked over arbitrary fields. General decomposition theory is separate.

[exact_distances](../../../lean/src/I/TwoBars.lean#L1242) · [Scope and replay logs](../../../families/006.md#lean-for-i02)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 23–29](../../../volumes/PTG-I.pdf#page=23) · [Finite checks](../../../families/006.md#checks-for-i02)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.02
```

## Citation

```bibtex
@misc{PTG-I-02-2026,
  title = {{The pruning distance is discontinuous on two-bar diagrams}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.02},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/02-Pruning/paper.pdf}
}
```
