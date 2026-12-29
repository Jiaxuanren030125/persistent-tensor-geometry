# [Interleaving distance with prescribed rectangle corners](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 032 · Rectangle sums and free modules](../../../families/032.md)

Specify every lower corner and every upper corner of a collection of planar rectangles. The remaining choice is which corners to pair. Even against a reference list fixed for each input size, this choice can encode a satisfiability problem.

The ordinary interleaving threshold is NP-complete over every fixed finite field while the bottleneck cost stays fixed. The paper also studies geodesics constrained to stay within rectangle sums. The [factor-three construction](../31-PlaneBoxes/README.md) uses another reduction to study approximation.

## Lean formalization

The constraint masks, varying pairing, integer corners and exact thresholds are checked in the supplied encoding. Polynomial runtime and complexity classifications need paper review.

[one_pairing](../../../lean/src/III/CoordLean/OnePairing.lean#L134) · [Scope and replay logs](../../../families/032.md#lean-for-iii30)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 564–585](../../../volumes/PTG-III.pdf#page=564) · [Finite checks](../../../families/032.md#checks-for-iii30)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.30
```

## Citation

```bibtex
@misc{PTG-III-30-2026,
  title = {{Interleaving distance with prescribed rectangle corners}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.30},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/30-FourBox/paper.pdf}
}
```
