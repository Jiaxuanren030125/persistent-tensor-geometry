# Reading and rebuilding the overview

The 29 December 2026 overview is a self-contained mathematical report. The identifiers I.S04, II.32 and III.01–06, III.41–42 refer to the individual preprints in the same edition. The report has its own theorem numbering. Each named companion result carries its article identifier and original number. The bibliography records the external inputs.

## Rebuild

Run the following in the folder containing `Report.tex`. The source has no project-specific dependencies, external figures or separate bibliography file.

~~~sh
tectonic --only-cached --keep-logs Report.tex
pdfinfo Report.pdf
pdftoppm -png -scale-to 965 Report.pdf review
~~~

The build used Tectonic 0.17.0+20260731 with its cached bundle. On a fresh installation omit `--only-cached` to populate the cache. A Windows installation without a default Fontconfig configuration can point `FONTCONFIG_FILE` to the bundled Poppler `Library/etc/fonts/fonts.conf` for that process. PDF timestamps can change on recompilation.

The reviewed copy has 18 US Letter pages and an 11-point serif body. All pages were inspected after rendering. The log had no undefined references, missing glyphs, underfull or overfull boxes. The PDF embeds all fonts and all internal link destinations resolve. Every link border has width zero. The page streams select only black, and all three channels of every rendered pixel agreed.

## What is counted

The abstract and Sections 2–3 count every occurrence in the minimal resolutions before alternating cancellation. Contractible summands could otherwise enlarge a resolution without changing the module. Section 4 switches back to ordinary Betti grades. Its `K` is the size of one crossed list before deleting common points.

For the numerical rows in Section 3, the following Python check maximizes over possible relation counts. It checks the arithmetic of the displayed formula only.

~~~python
from math import comb

for c in (1, 2):
    def f(r):
        return r + 2 * c * comb(r + 1, 3)

    row = []
    for B in range(1, 501):
        m = B // 2
        by_relations = max(f(r) + (B if B > 2*r else 0)
                           for r in range(m + 1))
        by_parity = B + f(m) if B % 2 else max(f(m), B + f(m-1))
        assert by_relations == by_parity
        row.append(by_parity)
    print(row[:8])
~~~

The two rows are `1 2 4 5 9 11 18 24` and `1 2 4 6 11 19 26 44`. A separate finite check expanded the polynomial columns in Section 3.2 over fields of orders 2, 3 and 5 through ordinary size 12. For each pair of active intervals it computed the intersection dimension by projecting the selected columns to the complementary rows and subtracting the projected rank from the number of columns. The absolute fourth differences and terminal second differences reproduced the stated masses. These calculations leave the general proofs and equality classification to the mathematical arguments.

## Lean references

Section 8 distinguishes the numerical cubic comparison on real homogeneous presentations, the local four-flag inequality, and the global extremal formula. The latter and the classification have paper proofs. The direct transfer of the Euclidean copying inequality in Section 7 uses the 24 November 2026 manuscript, Theorems 1.1 and 5.3 and Proposition 5.2, at revision `0364b3e06d1c3b91010358658966a9ae79491f15`. The tensor restriction, the graph comparison and the Rips realization require separate arguments.

The editorial check matched the 17 selected local declarations in 12 source files against the catalogue, source hashes, saved kernel replay outcomes and printed axiom reports. For `HookDescent.Core` the printed reports are in the sibling `Audit.log`. The imported matrix theorem `TDA.inverse_counterexample` is in `lean/TDA/CI/Main.lean` and its file hash matches `lean/support.json`. This was an audit of the archived evidence. It made no fresh Lean build and confers no external certification.

For a fresh replay, prepare the pinned Lean 4.32.0 environment and the support library as described in the edition's `REPRODUCE.md`. From the edition root the relevant group names are as follows.

~~~sh
python -B lean/replay.py III/CellularLean III/FlagLean
python -B lean/replay.py III/SignedLean III/HookLean III/ConvexLean
python -B lean/replay.py III/TightLean III/ThinLean III/SelectorLean III/02
~~~

See `lean/SCOPES.md` for the definitions represented in each development. The binary-input theorem uses four-element tests, and the stabilization estimate uses a separate integration argument.
