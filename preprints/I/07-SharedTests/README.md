# [Reconstructing persistent operations over finite rings](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 019 · Finite probes for operations and complexes](../../../families/019.md)

Two equations can have the right number of solutions separately while imposing very different conditions on a variable they share. In a diagram with products, the shared variable can be a class used at several grades.

Counting joint solutions recovers finite diagrams with linear and bilinear operations over a fixed finite commutative ring. The modules need not be free. The paper also studies which kernel averages remain monotone under restriction. [Projective tests](../15-ProjectiveTests/README.md) address the additional information carried by complexes.

## Lean formalization

The mixed-product and common-kernel calculations include stability and dimension obstructions. The topological realizations require paper arguments.

[joint_stability](../../../lean/src/I/Bridge.lean#L878) · [Scope and replay logs](../../../families/019.md#lean-for-i07)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 76–87](../../../volumes/PTG-I.pdf#page=76) · [Finite checks](../../../families/019.md#checks-for-i07)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.07
```

## Citation

```bibtex
@misc{PTG-I-07-2026,
  title = {{Reconstructing persistent operations over finite rings}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.07},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/07-SharedTests/paper.pdf}
}
```
