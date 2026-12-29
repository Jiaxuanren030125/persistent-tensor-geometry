# [How tensor order changes the cost of reconstructing a persistence module](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 037 · The cost of external tensor probes](../../../families/037.md)

Four subspaces can hide an irreducible polynomial. The resulting modules agree on all generalized ranks, and at each fixed order at least two their pointwise tensor powers are isomorphic. External powers allow the grades of the tensor factors to vary independently.

With maximum fibre dimension $2n$ over a fixed field of $q$ elements, the expanded dimension needed for rank recovery at fixed order $k$ grows as $q^{n/k}$ up to polynomial factors in $n$ in this family. [Factorial compression](../14-OrbitGrowth/README.md) sharpens the optimized cost and [adaptive tests](../15-Adaptation/README.md) reveal a divisibility effect.

## Lean formalization

The matrix orbit bounds and identification costs use the formal algebraic hypotheses. The persistence realizations require additional arguments.

[irreducible_ground_lower](../../../lean/src/III/OrbitLean/OrbitBound.lean#L2690) · [Scope and replay logs](../../../families/037.md#lean-for-iii13)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 193–202](../../../volumes/PTG-III.pdf#page=193) · [Finite checks](../../../families/037.md#checks-for-iii13)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.13
```

## Citation

```bibtex
@misc{PTG-III-13-2026,
  title = {{How tensor order changes the cost of reconstructing a persistence module}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.13},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/13-Orbit/paper.pdf}
}
```
