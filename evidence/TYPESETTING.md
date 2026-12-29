# Typesetting evidence

The release sources were compiled separately with Tectonic in fresh output folders. The retained label map contains numbers and local page references taken from the auxiliary files. Each page of the rebuilt PDFs was compared as extracted text to the corresponding released page. This does not assume byte-identical PDF serialization.

| Volume | Sources including guide | ChkTeX messages | LaCheck lines |
|---|---:|---:|---:|
| I | 27 | 1549 | 177 |
| II | 35 | 975 | 69 |
| III | 63 | 5339 | 803 |

The [default diagnostic inventory](lint/catalogue.json) includes return codes and categories. The individual logs retain the original messages, including warnings about mathematical half-open intervals, vertical rules, nonbreaking spaces, punctuation and typography. No warning category was suppressed. This is not a zero-warning claim. In the compilation pass, missing glyphs, broken references, undefined citations, duplicate labels and overfull boxes are checked separately.

Two math-mode messages in I.14 arise at the end of a displayed array whose first column is a text paragraph and whose second column is mathematical. The array and display are paired. The material after the document terminator in I.S02 and I.S09 consists of commented verification scripts. No paper text is missing there.

The [label map](labels.json) and the render audits for [I](layout-I.json), [II](layout-II.json) and [III](layout-III.json) refer to the released sources. The combined and individual PDFs were rendered in RGB. Each image had equal red, green and blue planes. Text runs were checked for black ink, and vector fill and stroke colors for black or white. The checker also tests internal page references and page text agreement. It does not make network requests to every external URL.

Preprints and the three volume PDFs are covered by these tables. Supplemental review documents, if present, are checked separately.
