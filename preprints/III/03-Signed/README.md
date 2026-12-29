# [How far can signed Betti barcodes be from the matching distance?](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 003 · Signed Betti cost versus matching distance](../../../families/003.md)

One can compare two modules by matching the Betti grades of opposite parity across two lists. One can also restrict the modules to lines and take the largest weighted bottleneck distance. Oudot and Scoccola asked whether the second comparison controls the first.

Even for two free modules in the plane, a constant independent of the list size cannot work. For two lists of $K>0$ free generators the sharp factor is $2K-1$. For general crossed Betti lists of the same length before cancellation it is $2K$ in at least two parameters. One relation already realizes the extra unit.

## Lean formalization

The matching, parity correction and finite witnesses are checked. The passage from resolutions to the event data and the realization by modules remain on paper.

[match_of_countShift](../../../lean/src/III/SignedLean/SignedMatching.lean#L154) · [signed_bound](../../../lean/src/III/SignedLean/SignedEvents.lean#L224) · [Scope and replay logs](../../../families/003.md#lean-for-iii03)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 41–46](../../../volumes/PTG-III.pdf#page=41) · [Finite checks](../../../families/003.md#checks-for-iii03)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.03
```

## Citation

```bibtex
@misc{PTG-III-03-2026,
  title = {{How far can signed Betti barcodes be from the matching distance?}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.03},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/03-Signed/paper.pdf}
}
```
