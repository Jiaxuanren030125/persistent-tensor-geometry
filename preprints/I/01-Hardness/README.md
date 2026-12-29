# [Approximation gaps for the interleaving distance](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 031 · Hardness under restricted observations](../../../families/031.md)

Two bifiltrations can have the same generalized ranks and the same multigraded Betti numbers. Even if all their arrows are injective, how closely can we estimate the cost of an interleaving?

Six flags of subspaces encode a promise graph-colouring problem. For every fixed approximation factor, the construction gives a fixed grid on which obtaining that factor is NP-hard over a fixed finite field. The flags are chosen so that each diagram is absolutely indecomposable. The [bounded-lifetime construction](../../II/13-LocalGaps/README.md) studies how much of the gap survives additional local restrictions.

## Lean formalization

The six-flag construction, its real shifts and its compatibility with the earlier TDA development are checked. The graph promise theorem and polynomial-time input construction remain external steps.

[promised_gap](../../../lean/src/I/SixCompatibility.lean#L71) · [Scope and replay logs](../../../families/031.md#lean-for-i01)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 12–22](../../../volumes/PTG-I.pdf#page=12) · [Finite checks](../../../families/031.md#checks-for-i01)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.01
```

## Citation

```bibtex
@misc{PTG-I-01-2026,
  title = {{Approximation gaps for the interleaving distance}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.01},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/01-Hardness/paper.pdf}
}
```
