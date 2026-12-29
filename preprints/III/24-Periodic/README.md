# [Stable inversion of shifted tensor products and the cost of periodicity](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 016 · Recovering factors of tensor products](../../../families/016.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The variable-mask undecidability claim is conditional on the external tiling input. The small-error inversion argument is separate.

Take several integer translates of an unknown module and return their pointwise tensor product. If this observation is close to a target constant on the unit grid, must the target have an exact preimage?

At error below $1/4$, taking suitable images inside the grid cells gives an exact grid preimage. When the target fibres never vanish, the paper bounds the corresponding inverse loss. A separate undecidability statement for variable masks depends on the translational tiling theorem specified in the manuscript. [Symmetric powers](../18-Symmetry/README.md) retain different multiplication data.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 430–451](../../../volumes/PTG-III.pdf#page=430) · [Finite checks](../../../families/016.md#checks-for-iii24)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.24
```

## Citation

```bibtex
@misc{PTG-III-24-2026,
  title = {{Stable inversion of shifted tensor products and the cost of periodicity}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.24},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/24-Periodic/paper.pdf}
}
```
