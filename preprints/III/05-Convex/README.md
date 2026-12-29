# [Convex intervals in the plane and generalized algebraic stability](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 001 · Convex barcodes in the plane](../../../families/001.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The inverse-matrix obstruction is a prior input. The step under review is its realization by geometrically convex intervals in a fixed plane. A finite barcode here does not imply an axis-aligned finite presentation.

An interleaving lets a class travel through a linear combination of several summands. A barcode matching must choose a distinct partner for each bar it keeps. Does geometric convexity prevent the two costs from drifting arbitrarily far apart?

In the product-ordered plane, two finite sums of compact convex interval modules can have interleaving distance one and bottleneck distance any prescribed odd integer at least three. The construction works over every field. It realizes an [earlier matrix obstruction](https://github.com/Jiaxuanren030125/no-uniform-weakening-lean/tree/1e698aad2cc4253c87d641ed9b58f96c757203c2) by planar convex supports whose number of defining directions grows. This addresses [Conjecture 9.2](https://msp.org/agt/2018/18-6/agt-v18-n6-p01-s.pdf#page=68) of Botnan and Lesnick.

## Lean formalization

The planar convex counterexample and exact compact gap are formalized using the earlier matrix theorem. Smoothing and computational assertions lie outside this proof.

[exact_compact_gap](../../../lean/src/III/ConvexLean/ConvexCompact.lean#L125) · [botnan_lesnick_9_2_false](../../../lean/src/III/ConvexLean/ConvexStability.lean#L142) · [Scope and replay logs](../../../families/001.md#lean-for-iii05)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 57–64](../../../volumes/PTG-III.pdf#page=57) · [Finite checks](../../../families/001.md#checks-for-iii05)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.05
```

## Citation

```bibtex
@misc{PTG-III-05-2026,
  title = {{Convex intervals in the plane and generalized algebraic stability}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.05},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/05-Convex/paper.pdf}
}
```
