# [Tensor order and adaptation for hidden matrix pencils](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 038 · Operators hidden in subspaces](../../../families/038.md)

Five labelled subspaces encode a pair of operators. Even if all four products of two operators vanish, recovering the pair from ranks can require a specific tensor order.

In the model allowing identity tensors and unchanged duals, suppose the sum of left minimal indices is bounded by $L$. The proposed minimum order for polynomial cost is $L+2$ with adaptation and $L+3$ with a fixed list. A [different set of tests](../17-Frames/README.md) targets the generated algebra and the multiplicity data of its layers.

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume III, pp. 245–278](../../../volumes/PTG-III.pdf#page=245) · [Finite checks](../../../families/038.md#checks-for-iii16)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py III.16
```

## Citation

```bibtex
@misc{PTG-III-16-2026,
  title = {{Tensor order and adaptation for hidden matrix pencils}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, III.16},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/III/16-Hierarchy/paper.pdf}
}
```
