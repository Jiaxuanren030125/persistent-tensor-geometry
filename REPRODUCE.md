# Reproducing the manuscript collection

Run commands from the repository root unless the command changes directory. Python examples assume Python 3.12 with assertions enabled. A current copy of the release should first pass the read-only checks below.

~~~sh
python -B tools/verify.py
~~~

Add `--strict` to check for extra files as well as missing or altered content in a fresh extraction or clone. A working tree where Lake caches have already been installed may have extra files. The command checks the SHA-256 list, article and source references, archive page ranges, internal record links, Lean input and log consistency, public support hashes and the connection between the contribution list and the compiled labels. Checksums protect the recorded bytes against unnoticed changes. They do not authenticate a mathematical statement. For a ZIP extraction, open the directory containing the root README and SHA256SUMS.

## Reading a manuscript

For a short starting point, use the [review guide](REVIEW.md). For a searchable index of the directly linked statements, see [Lean entry points](lean/STATEMENTS.md).

The [manuscript directories](preprints/README.md) contain a description, the PDF, the LaTeX source and a citation for the December 29 edition. The citation uses the series and paper identifier. It links to the exact PDF in the fixed manuscript snapshot. Each individual build command runs from its own manuscript directory.

## Result families

The [manuscript map](FAMILIES.md) and [research catalog](overview/Catalog.pdf) arrange the three volumes by mathematical question. The editorial sources are [families/catalogue.json](families/catalogue.json) and the individual manuscript README files. Each article belongs to one family. Each public record also has one primary home, with references to other groups when needed. A source or test attached to a paper can cover only a part of it.

Run the first command for a read-only consistency check. The other commands illustrate searching the catalogue, a particular family, or an existing article identifier.

~~~sh
python -B tools/families.py
python -B tools/statements.py
python -B tools/find.py --set families convex
python -B tools/find.py --family 002 --set questions
python -B tools/find.py --set families --article I.S04
python -B tools/overview.py Catalog
~~~

The statement check resolves the 28 selected declaration names, source lines and replay groups. It does not run the Lean kernel.

For editors, `python -B tools/families.py --write` regenerates the family pages, volume reading lists, reverse indexes, source organization guide and catalog LaTeX from the editorial data and existing registers. Edit the short narrative in each manuscript directory directly. To regenerate the selected statement index use `python -B tools/statements.py --write`. The checker verifies title, volume page, build command, formalization links and versioned citation against the registers and sources. When content changes, compile the PDF with Tectonic, review the pages and links, rerun the catalog checks and update the release hashes. The separate [source register](sources/organization.json) preserves the subject assignments and line numbers of the pinned reference collection.

## Find a statement

The local index works without a network connection. Combining the Lean and article filters selects the entry points listed in the evidence index for that article. Omit the article filter to search all declarations, including auxiliary files. It can search the selected and excluded records, the public questions, the Lean declaration reports and the source readings. A paper result returns both its individual PDF page and the position in the merged volume.

~~~sh
python -B tools/find.py --article III.01 --included
python -B tools/find.py --set questions --kind conjecture
python -B tools/find.py --set lean cubic_comparison
python -B tools/find.py --set reading tensor
~~~

## Finite mathematical checks

~~~sh
python -B tools/replay_checks.py --jobs 3
~~~

The runner copies each check set into a disposable directory, disables bytecode generation and does not edit the archive. It uses the Python standard library. To run a single volume, append `I`, `II` or `III`. Individual checks use the assumptions and models specified in their source. Some of the larger searches can take many minutes. For a faster first pass use the following commands.

~~~sh
python -B checks/III/scripts/finite.py --only lab/BettiPairs
python -B checks/III/scripts/finite.py --only lab/ThinRanks
python -B checks/III/scripts/finite.py --only review/CubicSharp
python -B checks/III/scripts/finite.py --only research/HookLean
~~~

* Volume I has 39 core checks plus 15 supplement checks. The original exploratory work also used a separate reading library. The collection runner tests the selected offline set only.
* Volume II has 87 recorded experiments. The comparison mode checks the normalized output against the retained transcripts.
* Volume III uses a [program manifest](checks/III/verification/finite.json) and one recorded transcript per selected experiment. Each experiment runs in its own temporary directory. Only the case-relevant script, local data and Python support files are supplied. A growing mathematical proof is never inferred from the extent of this finite coverage.
* The extended three-parameter search uses `--all` on the FreeUpper verifier. The fast command without that flag addresses rank eleven only. Read the [rank-eleven scope note](supplements/RankEleven.md) for where the independent certificate stops.

The [run summary](evidence/replays.json) covers 255 registered invocations of 254 scripts. Volume II runs the same Quadratic counting program with two different argument lists. The [evidence index by article](records/ByArticle.md) connects individual preprints to selected scripts and Lean modules. The [three ancillary programs](evidence/auxiliary.json) are listed separately. Run them with the following command.

~~~sh
python -B tools/auxiliary.py
~~~

These include the radius and Jacobian checks for I.S10, the finite encoding checks from the algorithm survey and the independent rank-eleven verification. The algorithm survey's separate upstream PDF check is opt-in with the option `--pdf PATH` of `checks/II/threads/07/verify.py`. The default run needs no paper or network connection.

For historical paths in Volume III, add `checks/III/` before `review/`, `research/` or `threads/` to locate the corresponding released programs. The local verification directories for II.25 and II.28 are `checks/II/audits/inverse/` and `checks/II/audits/lowdim/`. References to other historical working folders are archival notes.

The original per-volume logs identify the source checksums. No network or unpublished dependency is needed by the registered finite tests.

## Lean and kernel replay

The [mathematical scope](lean/SCOPES.md) identifies the formal statements and the remaining paper arguments. The [catalogue](lean/README.md) provides the precise module order and the log links. The complete group graph is in [modules.json](lean/modules.json).

The project requires Lean 4.32.0, its matching Lake, the pinned mathlib revision and the included public support library. Use a clean copy if you need to materialize the Lake dependencies. The cache command can download the pinned dependencies and their build cache.

~~~sh
cd lean
lake exe cache get
lake build TDA.General.Main
python -B replay.py --list
python -B replay.py III/CellularLean
python -B replay.py III/HookLean
python -B replay.py III/ThinLean III/SelectorLean
cd ..
~~~

Without group arguments the replay script checks all groups. It builds temporary object files, checks the printed dependency sets against the permitted standard axioms, and runs Lean's `leanchecker` on each local module. A separate, already built Lake project with exactly the same toolchain and mathlib revision can be selected by `--provider PATH`. The included support sources are those used by this project, not a copy of the entire earlier working tree. The imported library itself is not kernel-rebuilt by this script.

The order matters. Some groups share modules, and unrelated groups can use the same short module name. Replaying each group in its own directory prevents a name in one proof from silently satisfying an import in another.

## Rebuilding the manuscripts

The sources are separate LaTeX articles. Each introduction has its own contents inclusions. The [catalog, research report and proof map](overview/README.md) and the two [one-page statement guides](guides/README.md) are self-contained companions. Each can be compiled on its own. From the repository root run `python -B tools/overview.py` with Tectonic, PyMuPDF and Pillow to rebuild and compare all five without writing to the archive. To check one paper with Tectonic, PyMuPDF and the cached TeX bundle, run

~~~sh
python -B tools/recompile.py III.01
~~~

To check every paper and guide omit the article ID. The default command requires an existing Tectonic cache. Use `--online` if Tectonic must populate it. For just the two statement guides run `python -B tools/overview.py Convex Cubic`. The article command compiles in temporary folders, checks the logs for serious errors and compares the extracted text on every page with the retained file. The precise result may depend on the TeX bundle and fonts. The [label register](evidence/labels.json) records the successful source versions.

To reassemble the volumes from the individual PDFs, provide a new output directory. The binder preserves external links and converts the local destinations to page-specific destinations before combining files. It then checks the page text, bookmarks and links against the released books.

~~~sh
python -B tools/bind.py rebuilt
~~~

PyMuPDF and Pillow are required for the full rendering check. Run this in a working copy, since it writes the new audit reports in the evidence directory.

~~~sh
python -B tools/inspect_pdfs.py
~~~

With ChkTeX and LaCheck available, the command below records both sets of default diagnostics in a new output directory. It does not filter warning categories to make the totals smaller.

~~~sh
python -B tools/lint.py --out new-diagnostics
~~~

See [typesetting evidence](evidence/TYPESETTING.md) for the original counts and scope. Paper proofs, formal declarations, software checks, bibliographic priority and acceptance are different questions.

## Review sequence

1. Select a record in the [question ledger](PUBLIC-QUESTIONS.md) or [contribution ledger](CONTRIBUTIONS.md).
2. Read the source question and compare the domain, coefficient ring, multiplicities, endpoint convention and quantifiers.
3. Open the exact article statement and identify each external theorem and the new bridge to its hypotheses.
4. Read the accompanying proof note and the formal definition, if available. Check the complete theorem type, including its inputs.
5. Run a finite counterexample search or a formal replay relevant to that statement. Record any difference between the manuscript and the tested model.

The repository contains no public release instructions, publishing workflow or automatic upload.
