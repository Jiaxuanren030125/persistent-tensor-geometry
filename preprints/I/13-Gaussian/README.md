# [Reconstruction from Gaussian persistence curves](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 053 · Recovering diagrams from Gaussian curves](../../../families/053.md)

Several intervals in a persistence diagram can share a midpoint. After smoothing, their contributions overlap along the whole real line. Can a single Gaussian persistence curve still distinguish their lengths?

At fixed positive bandwidth the reconstruction first separates the midpoints and then resolves the lengths at each midpoint. This gives injectivity for finite diagrams with the stated positive weights. The argument also bounds how many exact samples suffice. Normalization across an entire diagram can change the conclusion.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume I, pp. 133–137](../../../volumes/PTG-I.pdf#page=133)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py I.13
```

## Citation

```bibtex
@misc{PTG-I-13-2026,
  title = {{Reconstruction from Gaussian persistence curves}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, I.13},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/I/13-Gaussian/paper.pdf}
}
```
