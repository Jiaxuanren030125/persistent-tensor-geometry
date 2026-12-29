# [The cost of stabilization in multiparameter persistence](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 044 · The mass of a common auxiliary](../../../families/044.md)

Adding the same summand to two bounded finite-grid modules can bring their interleaving distance arbitrarily close to zero. How much integrated dimension must that summand have?

Multiply the least possible mass by the target delay and let the delay tend to zero. The limit gives a metric with a maximality property under direct sums. [Repeated copies](../../III/37-Homogeneity/README.md) can lower the cost per copy. A [uniform inverse estimate](../../III/41-DirectInverse/README.md) bounds how far this saving can go.

## Lean formalization

The analytic limit and maximality use explicit comparison laws. Complementary-time estimates and parts of the refinement argument are checked separately. The later uniform inverse bound needs paper review.

[stabilized_raw_formula](../../../lean/src/II/StabilizedCost.lean#L1443) · [Scope and replay logs](../../../families/044.md#lean-for-ii32)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 635–650](../../../volumes/PTG-II.pdf#page=635) · [Finite checks](../../../families/044.md#checks-for-ii32)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.32
```

## Citation

```bibtex
@misc{PTG-II-32-2026,
  title = {{The cost of stabilization in multiparameter persistence}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.32},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/32-Stabilization/paper.pdf}
}
```
