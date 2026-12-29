# [Two rank questions on finite grids](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 007 · Repeated vertices in rank tests](../../../families/007.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The linearization counterexample to Conjecture 12 has a public predecessor. The grid classification and the comparison of additive invariants are separate statements.

A four-vertex star already supports two diagrams of finite sets whose linearizations have the same multiranks but fail to be isomorphic over any field. A second construction uses a two-by-three ladder.

The paper also asks which additive information generalized rank captures on products of chains. A description by dimensions of Hom spaces compares kernels on the split Grothendieck group. Classifying the diagrams themselves requires a separate [analysis of repeated grades](../S01-RepeatedGrades/README.md).

## Lean formalization

The four-vertex star, comparison and failure of isomorphism are checked. Priority for the linearization example is excluded.

[counterexample](../../../lean/src/I/Multirank.lean#L230) · [Scope and replay logs](../../../families/007.md#lean-for-i03)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 30–38](../../../volumes/PTG-I.pdf#page=30) · [Finite checks](../../../families/007.md#checks-for-i03)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.03
```

## Citation

```bibtex
@misc{PTG-I-03-2026,
  title = {{Two rank questions on finite grids}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.03},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/03-GridRanks/paper.pdf}
}
```
