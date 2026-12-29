# [Finite precision and sharp query counts for Euclidean tensor measurements](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 013 · Inverting Euclidean tensor measurements](../../../families/013.md)

An exact scalar can encode a long list of tensor summands. How many readings suffice if every measurement has a small adversarial error?

At fixed arity and sparsity, logarithmically many fractional bits in the height bound suffice in the model studied here. For at most $s$ types, a fixed design needs $2s$ observations, while an adaptive one needs $s+1$ under the stated height and precision hypotheses. The [exact placement](../../I/06-ExplicitSites/README.md) and the [sparse placement problem](../../III/21-Grouping/README.md) impose different constraints on the observer.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 383–416](../../../volumes/PTG-II.pdf#page=383) · [Finite checks](../../../families/013.md#checks-for-ii22)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.22
```

## Citation

```bibtex
@misc{PTG-II-22-2026,
  title = {{Finite precision and sharp query counts for Euclidean tensor measurements}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.22},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/22-Precision/paper.pdf}
}
```
