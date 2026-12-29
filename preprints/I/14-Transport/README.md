# [Graph cuts and Gromov–Wasserstein distances](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 054 · Graph cuts and metric transport](../../../families/054.md)

A coupling may split mass among several partners. For the pairs of diameter-two graph metrics constructed here, every rational coupling can be rounded to a bijection without increasing its cost.

The optimum then records the least number of edges left uncut in a graph. Together with the cited hardness theorem this gives fixed-factor inapproximability for unregularized Gromov-Wasserstein distance at each fixed finite rational order at least one. The [presentation-distance reduction](../../II/15-PresentationPaths/README.md) encodes the same graph quantity in a different comparison.

## Lean formalization

The formal calculations cover couplings, optimal bijections and gap arithmetic. They do not implement the external hardness reduction as a Turing machine.

[from_min_uncut](../../../lean/src/I/Transport.lean#L1806) · [Scope and replay logs](../../../families/054.md#lean-for-i14)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 138–143](../../../volumes/PTG-I.pdf#page=138) · [Finite checks](../../../families/054.md#checks-for-i14)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.14
```

## Citation

```bibtex
@misc{PTG-I-14-2026,
  title = {{Graph cuts and Gromov--Wasserstein distances}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.14},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/14-Transport/paper.pdf}
}
```
