# [Interleavings of free modules in three parameters](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 032 · Rectangle sums and free modules](../../../families/032.md)

> **[Scope and attribution](../../../CORRECTIONS.md).** The finite-rank result in this paper runs through rank ten. The distinct computer-assisted rank-eleven argument has its own [scope note](../../../supplements/RankEleven.md). No general maximum is claimed.

For finite free modules the input is just a list of births. In one or two parameters the threshold question can be decided in polynomial time. With three parameters the proposed reduction gives NP-completeness over every fixed finite field.

A separate question asks how much a matching can overestimate interleaving distance. The finite calculation in the manuscript gives a maximum ratio of one through rank five and $5/3$ from rank six through rank ten. It does not determine the unrestricted optimum. The [rectangle gap](../31-PlaneBoxes/README.md) concerns a different class of inputs.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 603–623](../../../volumes/PTG-III.pdf#page=603) · [Finite checks](../../../families/032.md#checks-for-iii32)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.32
```

## Citation

```bibtex
@misc{PTG-III-32-2026,
  title = {{Interleavings of free modules in three parameters}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.32},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/32-Three/paper.pdf}
}
```
