# [Finite memory for Gaussian rank measurements](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 042 · Local tests and finite memory](../../../families/042.md)

Consider point clouds observed through two spatial cuts at one Rips threshold. The resulting diagrams can agree on every restriction of width at most two, as well as on generalized ranks and Betti numbers.

An integrated rank using three inputs recovers a coordinate that those observations miss. The paper then asks how much of the recovered information can be retained by a digital Gaussian sensor with finite memory. The [local pattern problem](../52-Removal/README.md) instead charges for the number of queries.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 953–983](../../../volumes/PTG-III.pdf#page=953) · [Finite checks](../../../families/042.md#checks-for-iii49)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.49
```

## Citation

```bibtex
@misc{PTG-III-49-2026,
  title = {{Finite memory for Gaussian rank measurements}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.49},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/49-Memory/paper.pdf}
}
```
