# [Fixed observations of hidden operators in multiparameter persistence](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 038 · Operators hidden in subspaces](../../../families/038.md)

An observer sees a tuple of matrices only through the relative positions of labelled subspaces. Which information about the generated algebra can be read by rank measurements fixed in advance?

Using a cited positive-characteristic nonvanishing theorem, a polynomial list of tests recovers the algebra with its generators and the simple multiplicities in its radical layers. This classifies single operators and several other classes of actions. A pair of examples shows why these data alone cannot classify arbitrary tuples. The [quiver comparison](../25-Radical/README.md) instead starts with explicit arrows.

## Lean formalization

Recovery uses a specified hitting property. The matrix nonvanishing theorem and its characteristic hypotheses are external.

[uniform_adjoin](../../../lean/src/III/09/FixedObservation.lean#L515) · [Scope and replay logs](../../../families/038.md#lean-for-iii17)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 279–288](../../../volumes/PTG-III.pdf#page=279) · [Finite checks](../../../families/038.md#checks-for-iii17)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.17
```

## Citation

```bibtex
@misc{PTG-III-17-2026,
  title = {{Fixed observations of hidden operators in multiparameter persistence}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.17},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/17-Frames/paper.pdf}
}
```
