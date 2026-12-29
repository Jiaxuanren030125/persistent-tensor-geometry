# [Comparing persistence modules with a constant number of matrix ranks](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 039 · Computing isomorphism and multiplicity](../../../families/039.md)

A quiver representation may have many indecomposable summands. Can one decide whether two such representations agree without finding either decomposition first?

For a fixed finite field, the paper expresses a weighted sum of squared differences of multiplicities using a constant number of ranks. The matrices have entries affine in the original arrows. The [joined formal calculation](../../../lean/notes/III-JoinedLean.md) combines terms into two rank queries. The [parallel algorithms](../26-Parallel/README.md) take up the separate problem of constructing decompositions and isomorphisms.

## Lean formalization

The joined construction reaches the quiver arrays and two explicit rank queries. Complexity bounds for the algorithms are separate claims.

[query_iff](../../../lean/src/III/JoinedLean/Arrays.lean#L102) · [Scope and replay logs](../../../families/039.md#lean-for-iii25)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 452–460](../../../volumes/PTG-III.pdf#page=452) · [Finite checks](../../../families/039.md#checks-for-iii25)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.25
```

## Citation

```bibtex
@misc{PTG-III-25-2026,
  title = {{Comparing persistence modules with a constant number of matrix ranks}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.25},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/25-Radical/paper.pdf}
}
```
