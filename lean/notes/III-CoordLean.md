# Four-coordinate masks, exact distances and one variable pairing

> [Proof group III/CoordLean](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

This folder gives the integer construction from [the box calculation](../../supplements/Boxes.md) and the separated version of [FourBox, Sections 3–5](../../preprints/III/30-FourBox/paper.tex). The latter uses a common translation of the upper corners by $8r$. The earlier version uses $8R+8$. Both placements are covered.

## Main statements

All local declarations are in the PTG.Coord namespace. The input to ThreeSAT is a function from a clause index and a position in Fin 3 to a variable index and a Boolean sign. It may contain repeated literals, complementary pairs and unused variables. The empty clause list is allowed.

| Lean declaration | Content |
|---|---|
| [Fixed.one_pairing](../src/III/CoordLean/OnePairing.lean) | For $h$ triples, $N=62h+3$ summands on each side and $r=2N$, the input changes only one pairing of two fixed lists. Both ordinary distances are $r-1$ if satisfiable and $r+1$ otherwise. The bottleneck distance is $r+1$ in both cases. |
| [Fixed.active_count and Fixed.fixed_off_active](../src/III/CoordLean/OnePairing.lean) | Only a prescribed set of $9h$ indices can move. The lower list, upper list and reference depend only on $h$ and $r$. |
| [Fixed.residues](../src/III/CoordLean/OnePairing.lean) | Each free axis gives the complete residue system modulo $r=2N$ across the two lists. The coordinates belong to $[0,3r)$. |
| [Ranked.endpoints and Ranked.common_region](../src/III/CoordLean/RefinedDistances.lean) | For any integer $r\ge 2N$, the $4N$ planar endpoints on each axis are distinct integers in $[0,11r)$. Every rectangle contains $[3r,8r)^2$. |
| [ordinary_values](../src/III/CoordLean/RefinedDistances.lean) | The original construction with $R=N+2$ gives $d_I=R$ if satisfiable and $R+1$ otherwise. In both cases $d_B=R+1$ for free generators and bounded rectangles. |
| [decision_triples and exact_triples](../src/III/CoordLean/ExactDistances.lean) | Direct threshold and equality statements for the standard construction with no assumption on the input triples. |
| [four_necessary and integer_radius](../src/III/CoordLean/MaskDimension.lean) | With at least two clauses the prescribed masks require four axes. In exactly four axes, $m\le 2t+1$ for integer coordinates and integer tested radius $t$. |

The statements about distances hold over every field. The same lists work for all fields. The two objects being compared are finite sums on the full real grading posets in four and two dimensions respectively. Distances take values in the extended nonnegative reals. [MatchingDistance.lean](../src/III/CoordLean/MatchingDistance.lean) defines the bottleneck infimum on the supplied labelled decompositions, allowing partial matchings, with singleton interleaving costs and costs to the empty sum. Even allowing omissions, the star and zero would both be forced to the same slot below the claimed bottleneck radius.

## Integer labels and both directions

The shared [ClauseMasks](../src/III/ClauseLean/ClauseMasks.lean) module defines the indices and support predicates independently of the coordinate construction. Inner indices label source columns and reverse rows. Outer indices label forward rows and reverse columns. The mask arguments are in outer, inner order on both sides. Every extra index remains separate, even when several points coincide.

For $n$ variables and $m$ ordered clauses, [CoordLabels](../src/III/CoordLean/CoordLabels.lean) proves that each list has $N=3n+2m+3$ indices with $n+m+1$ extra outer indices. Printed variable and clause labels are one more than the corresponding finite index. For a literal with first and last occurrences $l,b$ the two keys are $3+l$ and $3+m-b$. An absent sign has the two keys $m+4$. The theorem label_hull describes exactly what these bounds detect on an arbitrary list. They fill every hole between the first and last occurrences. Theorem masks_iff_contiguous proves that the full specified masks are recovered by this table if and only if every signed literal has order-convex incidence.

[FourCoordinates](../src/III/CoordLean/FourCoordinates.lean) constructs $p_x,L_y,q_y=L_y+R\mathbf1$ and translates both point lists by $R\mathbf1$. It proves every cell simultaneously, including all unrestricted cells. At the translated points $a_x,b_y$,


$$
  b_y\le a_x+R\mathbf1\ \Longleftrightarrow\ \mathrm{lower}(y,x),
  \qquad
  a_x\le b_y+R\mathbf1\ \Longleftrightarrow\ \mathrm{upper}(F,y,x).
$$


The clause tests give equality at the matching correction row and strict inequalities $i>c$ for the pre-corrections and $i<c$ for the post-corrections in the reverse direction. The sign tests include just the sign and middle in reverse. A forbidden entry misses a bound by at least one. [IntegerCorners](../src/III/CoordLean/IntegerCorners.lean) proves the strict overlap condition, both endpoint inequalities in their correct direction and stability for every positive denominator representing a shift in $[R,R+1)$.

The original formula-to-interval transformation is in [OrderedCNF](../src/III/CoordLean/OrderedCNF.lean). Sorting all occurrences by the old signed literal gives a permutation, so identical literals at different positions remain distinct occurrences. The formal first and second block tests give a restriction and extension of truth assignments. A formula with $n_0$ variables and $h$ triples gives $n=n_0+3h$, $m=4h$, $N=3n_0+17h+3$. Every fresh sign occurs exactly once. The two blocks have respectively three and two distinct signed literals per clause.

## Separation and the exact gap

[SharpThreshold](../src/III/CoordLean/SharpThreshold.lean) isolates the common proof. A nonzero diagonal product at zero must use the unique common slot $e$. Equality on one of its coordinates forces the claimed lower bound. At the upper radius one fixed permutation matches zero to $e$, star to $f$, each sign to its own literal and each clause to its pre-correction. The extras take $d$, the middles and the post-corrections. These exact permutations give inverse matrices over any field. At all smaller real thresholds the integer comparisons imply the prescribed masks. The theorem Sharp.feasible_iff classifies every real shift, including both boundary values.

[EventRanks](../src/III/CoordLean/EventRanks.lean) sorts the $2N$ point and test events separately on each axis. The final digit of a base-six key places a lower test before a point and an upper test after a point. Within point ties it places $f$ and the pre-corrections first and $e$ last. Private negative literals have their own priority. The fixed code used for remaining ties is independent of the formula. For a zero-based rank $j$, lower tests, points and upper tests have coordinates $2r+j,r+j,j$, respectively.

[RankedCells](../src/III/CoordLean/RankedCells.lean) verifies every directed scalar comparison, both masks on the whole interval $[r-1,r+1)$, and the precise adjacencies. In the first axis $e$ precedes the zero test immediately. In the last axis the star test immediately precedes $f$, and each clause test immediately precedes its own pre-correction. The tighter delay is therefore exact at $r-1$ and the universal matching is valid at $r+1$. The geometric argument uses the shared [Rectangles](../src/III/RectLean/Rectangles.lean) interleaving and infimum theorems, together with the [ClauseInverse](../src/III/ClauseLean/ClauseInverse.lean) theorem on the same masks.

## Why the template is fixed

[CopyCycles](../src/III/CoordLean/CopyCycles.lean) makes one copy per occurrence and uses cyclic implications to enforce consistency of the signed copies of each old variable. The list of copies is an explicit filtered list of positions. A truth value that propagates one step goes all the way round its cycle. This includes singletons. A permutation records the positive triple occurrence, the outgoing end of the implication and the incoming end for each copy.

[FixedLayout](../src/III/CoordLean/FixedLayout.lean) uses this permutation to arrange $12h$ variables and $13h$ clauses. In the final $9h$ implications, the two positive occurrences and one negative occurrence of each copy are in a fixed order. Choosing the private negative literal at each position is the sole remaining input dependence. The formal equivalence layout_iff returns to the unmodified triples.

[RankVariation](../src/III/CoordLean/RankVariation.lean) proves preservation of actual sorted ranks. For a movable literal, each of the last two keys determines its unique implication position. Its priority digit separates it from every other kind of event. Equal keys on these axes therefore only tie events that stay fixed. In the first two axes every key is independent of the input. [OnePairing](../src/III/CoordLean/OnePairing.lean) identifies the output with the fixed lower list joined to the permuted upper list and shows that the full reference is unchanged.

## Range and complexity

The original table stores $8N+1$ integers for the two labelled lists and the threshold. The upper endpoints are at most $11R+8$. The unsigned bit bound is $\lfloor\log_2 N\rfloor+6$. For the ranked construction with $2N\le r<4N$, the endpoints are below $11r$ and fit in $\lfloor\log_2 N\rfloor+7$ bits. These are Lean bounds on the numbers of labels and the sizes of the integers. Polynomial construction time follows on paper by grouping, evaluating the incidence table and sorting four lists. Computational complexity classes, a machine cost model and a verified polynomial-time compiler are outside this formalization.

The four-axis obstruction uses only the two support tables. For two distinct clauses the post-correction of the earlier clause forces two strict increases, and the pre-correction of the later clause forces two strict decreases. The common slot $d$ prevents the two increases from being witnessed by one axis, and likewise for the decreases. With exactly four axes, every coordinate of the clause points is injective in the clause index. Each such coordinate lies in the same integer interval of length $2t$ centered at the corresponding coordinate of $d$. This proves the radius lower bound for these masks. It gives no complexity classification for arbitrary three-dimensional inputs.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/CoordLean
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 22 source files, including any shared local dependencies.
