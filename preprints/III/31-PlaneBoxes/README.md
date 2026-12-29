# [Sharp approximation hardness for interleavings of planar rectangle sums](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 032 · Rectangle sums and free modules](../../../families/032.md)

A matching of planar rectangles gives a factor-three approximation to interleaving distance. Can one improve the factor if the input already comes with its rectangle decomposition?

The reduction produces a pair with bottleneck distance three in both cases. Its interleaving distance is one for a satisfiable formula and three otherwise, over every field. Thus improving the worst-case factor would imply $\mathrm{P}=\mathrm{NP}$. The construction also applies to free modules in four parameters. The [three-parameter case](../32-Three/README.md) requires a separate decision argument.

## Lean formalization

The formal rectangle comparisons cover endpoints and costs. The constant relative gap uses a separate reduction in the paper.

[plane_real](../../../lean/src/III/RectLean/Rectangles.lean#L954) · [Scope and replay logs](../../../families/032.md#lean-for-iii31)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 586–602](../../../volumes/PTG-III.pdf#page=586) · [Finite checks](../../../families/032.md#checks-for-iii31)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.31
```

## Citation

```bibtex
@misc{PTG-III-31-2026,
  title = {{Sharp approximation hardness for interleavings of planar rectangle sums}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.31},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/31-PlaneBoxes/paper.pdf}
}
```
