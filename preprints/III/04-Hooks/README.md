# [From hooks to rectangles by quotients along coordinate faces](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 004 · Passing from hooks to rectangles](../../../families/004.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** Scoccola already supplied a counterexample to the printed direction. The result here concerns the exchanged implication.

A hook is obtained by removing one upper orthant from another. Its birth and death also determine a right-open rectangle. If two sums of hooks admit an interleaving, can we replace every hook by its rectangle without increasing the delay?

A quotient along coordinate faces does this for arbitrary algebraic sums with finite endpoints and strictly positive side lengths. The construction answers the question following Lemma 4.6 of Botnan and collaborators. The [earlier counterexample](../../../CORRECTIONS.md) concerns the opposite implication. The paper also studies when a quotient can be applied more than once.

## Lean formalization

The descent implication, gap examples and direct sharpness on a specified list are checked. The general list-length and classification results require paper review.

[hooks_to_rectangles](../../../lean/src/III/HookLean/HookDescent/Diagrams.lean#L446) · [Scope and replay logs](../../../families/004.md#lean-for-iii04)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 47–56](../../../volumes/PTG-III.pdf#page=47) · [Finite checks](../../../families/004.md#checks-for-iii04)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.04
```

## Citation

```bibtex
@misc{PTG-III-04-2026,
  title = {{From hooks to rectangles by quotients along coordinate faces}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.04},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/04-Hooks/paper.pdf}
}
```
