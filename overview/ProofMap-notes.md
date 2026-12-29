# Rebuilding the proof map

Run these commands beside `ProofMap.tex` with Tectonic and its cached TeX bundle.

```sh
tectonic --only-cached --keep-logs ProofMap.tex
pdfinfo ProofMap.pdf
pdftoppm -r 110 -png ProofMap.pdf proof-page
```

The source is self-contained. The reference build uses Tectonic 0.17.0 and fits on 12 US Letter pages. Check the index, bookmarks and return links, and inspect the log for missing characters, overfull boxes and unresolved references.

From the edition root, locate a declaration or list the formal replay groups.

```sh
python -B tools/find.py --set lean cubic_comparison
python -B tools/find.py --set lean rank_complete_binary
python -B lean/replay.py --list
```

The tables cite declaration sites. Some proofs report their axioms in a separate `Audit.lean` file. For a definition without its own report, use the stated source line. This companion was checked against the edition sources and saved logs. To run the kernel again, follow `REPRODUCE.md` with the pinned dependencies, then run `python -B lean/replay.py III/CellularLean` from the edition root. Use `III/SelectorLean` for the integrated thin-sum proof.
