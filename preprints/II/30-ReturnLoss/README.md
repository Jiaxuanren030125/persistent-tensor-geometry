# [Integrated return errors in multiparameter persistence](paper.pdf)

Persistent Tensor Geometry · December 29, 2026 · Research manuscript · [Family 043 · Repairing approximate comparison maps](../../../families/043.md)

Try a forward map and a backward map at a proposed delay. Their composites may fail to be the required structure maps. Integrating the ranks of the two discrepancies gives a cost for the failure.

In $d$ parameters a total error $u$ can be repaired with additional delay at most $u^{1/d}/2$. A single box shows that the exponent and the constant are sharp. A [different metric](../32-Stabilization/README.md) charges for an auxiliary summand that makes the comparison exact.

## Lean formalization

The return-error argument and the common-summand formula are checked in their respective concrete models. They use separate encodings.

[rank_repair](../../../lean/src/II/ReturnLoss.lean#L594) · [Scope and replay logs](../../../families/043.md#lean-for-ii30)

## Manuscript files

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Volume II, pp. 608–617](../../../volumes/PTG-II.pdf#page=608) · [Finite checks](../../../families/043.md#checks-for-ii30)

From this directory, [rebuild and compare](../../../REPRODUCE.md#rebuilding-the-manuscripts) the PDF in a temporary folder with Python, PyMuPDF and Tectonic. Add `--online` if the TeX bundle is not yet cached.

```sh
python -B ../../../tools/recompile.py II.30
```

## Citation

```bibtex
@misc{PTG-II-30-2026,
  title = {{Integrated return errors in multiparameter persistence}},
  howpublished = {Persistent Tensor Geometry, research manuscripts, II.30},
  year = {2026},
  month = dec,
  note = {December 29 manuscript version, AI-assisted research draft},
  url = {https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/efc4a0355b8b07b6ab7c1499dbb2b392540f484b/preprints/II/30-ReturnLoss/paper.pdf}
}
```
