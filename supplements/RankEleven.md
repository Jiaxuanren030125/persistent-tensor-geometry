# The rank-eleven computation

The ratio calculation in [III.32](../preprints/III/32-Three/README.md) runs through rank ten. This note identifies a separate finite check for the next rank. It should be read with Sections 6 and 7 of the [paper](../preprints/III/32-Three/paper.pdf). No general result for arbitrary rank is inferred from the search.

## The proposed reduction

Normalize a positive interleaving distance to one for two finite free modules in three parameters. At common rank eleven a failure of Hall's condition at the **closed** radius $5/3$ gives two selected sets, one on each side, of total size twelve. Every cross distance between them is strictly greater than $5/3$. The small-side argument of Theorem 7.1 forces each side to have at least six members, leaving a six-by-six obstruction.

The project examined the resulting support patterns by more than one enumeration. The reduction from the inverse matrices to the list of patterns, the completeness of that list and its interpretation over arbitrary fields are mathematical obligations. The script checks finite constraints within the reduction.

## Why the strict inequality matters

At the endpoint in Example 6.3, pad both lists with the same five isolated summands born at $(10j,10j,10j)$ for $1\le j\le5$. Use the three original $P$ indices and the last three padding indices on one side, and the three $Q$ indices, $K$ and the first two padding indices on the other. The original four-by-three distance block, multiplied by three, is

$$
\begin{pmatrix}
5&9&5\\5&5&9\\9&5&5\\5&5&5
\end{pmatrix}.
$$

Thus all 36 selected distances can be at least $5/3$. The inverse pair extends by an identity block and an endpoint matching is still possible. Replacing strict separation by weak separation would exclude a valid example.

## What can be rerun

The [standalone calculation](../checks/extra/RankEleven.py) uses integer inequalities, checks twelve-cycle and disjoint-cycle patterns, and branches on the remaining irregular paths. Its output in the [ancillary register](../evidence/auxiliary.json) includes 16,612 ordered terminal nodes and 19,674 attempted path systems. These are counts of cases, with different branches allowed to overlap.

From the repository root, run

~~~sh
python -B checks/extra/RankEleven.py
~~~

The separate [upper](../checks/III/review/FreeUpper/verify.py) and [lower](../checks/III/review/FreeLower/verify.py) programs investigate additional patterns. Their wider searches are outside this standalone check. No Lean proof of the rank-eleven exclusion is claimed.
