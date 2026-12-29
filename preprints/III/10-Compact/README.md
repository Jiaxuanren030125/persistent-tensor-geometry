# [Precompactness of persistence modules and the choice of a sampling scale](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 046 · Sampling and finite presentation](../../../families/046.md)

Smoothing a module and then sampling it on a lattice seems a natural way to test compactness. Must a compact family give only finitely many sample types at each fixed scale?

A compact one-parameter family with fibres of dimension at most one already gives uncountably many nonisomorphic smoothed samples. A two-parameter construction over an infinite field handles all sufficiently fine translated lattices and sufficiently small positive smoothing times. The [integrated comparison](../11-Hilbert/README.md) averages disagreement over samples.

## Lean formalization

The one-parameter compact counterexample is checked, including the translated samples. The two-parameter family and positive criteria have separate arguments.

[line_theorem](../../../lean/src/III/CompactLean/Compact.lean#L1245) · [Scope and replay logs](../../../families/046.md#lean-for-iii10)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 149–158](../../../volumes/PTG-III.pdf#page=149)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.10
```

## Citation

```bibtex
@misc{PTG-III-10-2026,
  title = {{Precompactness of persistence modules and the choice of a sampling scale}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.10},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/10-Compact/paper.pdf}
}
```
