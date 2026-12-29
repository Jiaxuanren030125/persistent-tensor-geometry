# Persistent Tensor Geometry

## Manuscript map by result family

[Research catalog](overview/Catalog.pdf) · [Index by article](families/README.md) · [Public questions](PUBLIC-QUESTIONS.md) · [Proof map](overview/ProofMap.pdf) · [Formal scope](lean/SCOPES.md) · [Sources](sources/README.md)

The collection has **10 subjects, 63 result families and 122 manuscripts**. Choose a family for the question, an account of each paper, prior work, formal evidence and related results. The first manuscript is the suggested starting point. Titles open PDFs. Each description links the paper to related work and gives a citation and build instructions. The three volume introductions are indexed separately in the [volume contents](CONTENTS.md).

The descriptions summarize research drafts. A family can contain several papers on a single problem or several distinct consequences of one argument. The [question ledger](PUBLIC-QUESTIONS.md) includes partial cases, examples and prior answers. Neither a family count nor a question count measures independently confirmed solutions.

## Subjects

| Subject | Family IDs | Groups | Papers | Question records | Papers with Lean links |
|---|:---:|---:|---:|---:|---:|
| [01. Stability and rank decompositions](#01-stability-and-rank-decompositions) | 001–006 | 6 | 11 | 10 | 5 |
| [02. Reconstruction by rank tests](#02-reconstruction-by-rank-tests) | 007–012 | 6 | 9 | 2 | 3 |
| [03. Tensor measurements and cup products](#03-tensor-measurements-and-cup-products) | 013–018 | 6 | 13 | 1 | 0 |
| [04. Coefficients, derived diagrams and sheaves](#04-coefficients-derived-diagrams-and-sheaves) | 019–024 | 6 | 14 | 5 | 2 |
| [05. Homotopy and geometric realization](#05-homotopy-and-geometric-realization) | 025–030 | 6 | 11 | 4 | 3 |
| [06. Complexity of interleavings](#06-complexity-of-interleavings) | 031–036 | 6 | 14 | 2 | 4 |
| [07. Algorithms for recovering diagrams](#07-algorithms-for-recovering-diagrams) | 037–042 | 6 | 12 | 1 | 3 |
| [08. Stabilization, sampling and statistics](#08-stabilization-sampling-and-statistics) | 043–049 | 7 | 18 | 1 | 3 |
| [09. Point clouds and metric geometry](#09-point-clouds-and-metric-geometry) | 050–056 | 7 | 12 | 10 | 1 |
| [10. Combinatorics, geometry and physical models](#10-combinatorics-geometry-and-physical-models) | 057–063 | 7 | 8 | 7 | 0 |
| **Total** | | **63** | **122** | **43** | **24** |

Each paper and public-question record has one primary home. Related entries link across families. A direct Lean link may cover one step. Finite checks are listed separately. For comparison, see the [organization of the reference collection](sources/Organization.md).

## 01. Stability and rank decompositions

Start with distances between modules and the cost of writing down an invariant. The choice of support, multiplicity and input size changes the answer. [Catalog page 2](overview/Catalog.pdf#page=2)

<a name="family-001"></a>

### [001 · Convex barcodes in the plane](families/001.md)

Even for finite sums of compact convex intervals in the plane, the interleaving distance can be one while the bottleneck distance is any odd integer at least three. The construction works over every field. The number of supporting directions grows with the gap.

[Convex intervals in the plane and generalized algebraic stability](preprints/III/05-Convex/paper.pdf) · [III.05 · Description and files](preprints/III/05-Convex/README.md)

Realizes directed costs by planar convex sets and carries an earlier constrained-inverse obstruction into persistence. The compact case gives exact distances for all choices of barcode. The smooth variants require a separate argument.

<a name="family-002"></a>

### [002 · The size of rank-exact resolutions](families/002.md)

For ordinary Betti count $B$, the planar argument bounds the entire rank-exact table by $6B^3$, counting multiplicity. The papers propose sharp growth of order $B^{2d-1}$ in fixed dimension $d\geq 2$ and build sparse filtrations to test whether the same scale occurs in simplicial input size.

[Sharp bounds for rank-exact Betti tables in multiparameter persistence](preprints/III/01-Cubic/paper.pdf) · [III.01 · Description and files](preprints/III/01-Cubic/README.md)

Counts all terms of a minimal rank-exact resolution. The proposed planar maximum has leading coefficient $1/24$ over the binary field and $1/12$ over larger fields. The exact maximum and its equality cases go beyond the formal cubic comparison.

[How many signed rectangles can a filtration require?](preprints/III/02-Simplices/paper.pdf) · [III.02 · Description and files](preprints/III/02-Simplices/README.md)

Counts simplices directly, including the cost of realizing relations. In fixed dimension it constructs simplex-wise filtrations with many distinct nonzero signed rectangle coefficients already in first homology.

<a name="family-003"></a>

### [003 · Signed Betti cost versus matching distance](families/003.md)

No universal comparison constant works even for free modules in two parameters. In at least two parameters the proposed sharp factor is $2K$ for crossed Betti lists of equal size $K>0$ before cancellation. For free inputs it is $2K-1$. A single relation accounts for the difference.

[How far can signed Betti barcodes be from the matching distance?](preprints/III/03-Signed/paper.pdf) · [III.03 · Description and files](preprints/III/03-Signed/README.md)

Matches two lists assembled from even and odd Betti grades. A common shift of odd entries reduces the upper estimate to a free matching problem. Bounded rectangles supply another family with unbounded ratios.

<a name="family-004"></a>

### [004 · Passing from hooks to rectangles](families/004.md)

Every interleaving of algebraic sums of finite-diagonal hooks descends to the corresponding right-open rectangles with the same delay, when the birth is strictly below the death in each coordinate. A public counterexample already rules out the implication in the other direction.

[From hooks to rectangles by quotients along coordinate faces](preprints/III/04-Hooks/paper.pdf) · [III.04 · Description and files](preprints/III/04-Hooks/README.md)

Defines an intrinsic quotient on modules, computes it on hooks and studies repeated quotients. The paper distinguishes the exchanged implication from the printed lemma and examines how large the reverse loss can be.

<a name="family-005"></a>

### [005 · Optimizing over lines and bands](families/005.md)

Under bounds on the tails, a strictly positive line attains the matching supremum. For finite grids in fixed dimension the manuscript uses quadratically many hyperplanes to describe the optimization. Scaled bands admit an exact polynomial algorithm under a separate interval-decomposition hypothesis.

[Sampling the matching distance in any dimension](preprints/III/07-Slices/paper.pdf) · [III.07 · Description and files](preprints/III/07-Slices/README.md)

Separates the number of walls from the number of sample lines and from running time. Attainment allows infinitely many internal changes when the required lower bound and coordinate stabilization hold.

[Exact matching distances on diagonal bands](preprints/III/08-Bands/paper.pdf) · [III.08 · Description and files](preprints/III/08-Bands/README.md)

Computes the scaled-band bottleneck supremum on finite inputs and tests the decomposition assumption. Without it a positive direction need not attain the supremum, and the threshold problem can become NP-complete.

<a name="family-006"></a>

### [006 · Pruning and interleavings](families/006.md)

With both fibre dimensions bounded by $r$, the largest ratio of interleaving to positive finite pruning distance has order $r^2$ in two or more parameters. The reverse ratio can diverge in small examples. Prior work already refutes the proposed uniform comparisons.

[Sharp quadratic loss for the pruning distance](preprints/II/17-Quadratic/paper.pdf) · [II.17 · Description and files](preprints/II/17-Quadratic/README.md)

Builds bounded planar examples over every field with the same generalized ranks and agreement on restrictions of any prescribed finite width. These reach the quadratic scale in fibre dimension.

[The pruning distance is discontinuous on two-bar diagrams](preprints/I/02-Pruning/paper.pdf) · [I.02 · Description and files](preprints/I/02-Pruning/README.md)

Contrasts an interval of two-bar diagrams that is compact for interleavings with the discrete space seen by pruning. Read the priority corrections before using the earlier comparison claims.

[Nearly quadratic loss for pruning finite barcodes](preprints/I/S06-PruningGrowth/paper.pdf) · [I.S06 · Description and files](preprints/I/S06-PruningGrowth/README.md)

Uses dyadic groups of auxiliary bars to obtain a lower bound of order $r^2/\log r$. It also supplies realizations by bounded rectangles and by Rips homology.

[Graph colouring and the complexity of pruning distance](preprints/I/S07-PruningComplexity/paper.pdf) · [I.S07 · Description and files](preprints/I/S07-PruningComplexity/README.md)

On explicit finite rational grids over a fixed finite field the threshold problem is NP-complete and every fixed-factor approximation is NP-hard. Computing one pruning at a specified time is a separate task.

[Back to subjects](#subjects)

## 02. Reconstruction by rank tests

A rank test can inspect one arrow or a matrix of several arrows. The distinction matters whenever the same change of basis has to work at several grades. [Catalog page 3](overview/Catalog.pdf#page=3)

<a name="family-007"></a>

### [007 · Repeated vertices in rank tests](families/007.md)

On finite products of chains the proposed minimum number of copies per side is one on chains, the square and the two-by-three ladder, two on the two-by-four ladder, and unbounded otherwise. With a different observation model, two disjoint slices can recover prime-subfield block ranks.

[How many copies of a grade are needed?](preprints/I/S01-RepeatedGrades/paper.pdf) · [I.S01 · Description and files](preprints/I/S01-RepeatedGrades/README.md)

Varies the allowed number of copies of a grade in a matrix of structure maps. The test model permits independent scalar coefficients. A second version uses disjoint binary masks and known vertex dimensions.

[Two rank questions on finite grids](preprints/I/03-GridRanks/paper.pdf) · [I.03 · Description and files](preprints/I/03-GridRanks/README.md)

Separates multiranks from generalized rank and analyzes the kernels of invariants on a split Grothendieck group. The four-vertex linearization counterexample has an earlier public answer.

[Two disjoint slices on dense parameter spaces](preprints/I/04-ContinuumRanks/paper.pdf) · [I.04 · Description and files](preprints/I/04-ContinuumRanks/README.md)

For pointwise finite-dimensional modules locally constant in a box to the right of each grade, implements integer coefficients using unweighted disjoint slices and identity pivots. The conclusion concerns recovery over the prime subfield.

<a name="family-008"></a>

### [008 · Thin sums without repeated spaces](families/008.md)

On any finite poset, scalar block ranks determine finite sums of thin diagrams up to natural isomorphism. Coefficients in the ground field suffice when it has more than two elements. For binary inputs the tests may use the field with four elements.

[Rank tests without repeated vertex spaces](preprints/III/42-Trees/paper.pdf) · [III.42 · Description and files](preprints/III/42-Trees/README.md)

Uses tree tests for interval multiplicities and joint cycle data for thin diagrams. The recovered isomorphism is over the original field. The paper also treats the number of queries on stars and a stabilization bound for thin sums.

<a name="family-009"></a>

### [009 · Joint ranks of staircases](families/009.md)

For $N$ common-source staircases on $m$ rows, tests of order $\min(m,1+\lfloor\log_2 N\rfloor)$ give exact recovery in the real-threshold model. The paper computes the worst error below that order and studies fixed and adaptive measurements.

[Sharp recovery of staircase sums from joint ranks](preprints/III/19-Orders/paper.pdf) · [III.19 · Description and files](preprints/III/19-Orders/README.md)

A joint rank counts the summands surviving every selected grade. It yields matching and interleaving estimates and a count of nonadaptive observations at a prescribed positive accuracy.

<a name="family-010"></a>

### [010 · Pairing two flags](families/010.md)

If the prescribed margins leave $K$ possible integer tables, about $\log_2 K$ binary probes recover the joint orbit as $K$ grows. The tests act on the original boundary maps. Extra restrictions on cells and sums require a richer choice of probes.

[Recovering a pair of flags from binary rank probes](preprints/III/20-Margins/paper.pdf) · [III.20 · Description and files](preprints/III/20-Margins/README.md)

Models the ambiguity by rectangle sums with the same two sets of margins. With unrestricted cells it thresholds ranks of scalar block matrices. The constrained version uses interval quotients.

<a name="family-011"></a>

### [011 · Agreement on rank windows](families/011.md)

Equality on nested windows forces the visible images to share a common isomorphism. A distance built from these comparisons lies between ordinary rank erosion and interleaving. Inside a class with fixed diagonal ranks, even a chain of small comparisons has controlled total displacement.

[Comparing all windows of equal rank in multiparameter persistence](preprints/III/06-Tight/paper.pdf) · [III.06 · Description and files](preprints/III/06-Tight/README.md)

Compares complete image diagrams on all windows with equal ranks. Interpolation gives the triangle inequality, and finite grids give candidate delays for computation.

[Sharp chain bounds and observation costs on rank fibres](preprints/II/18-RankFibres/paper.pdf) · [II.18 · Description and files](preprints/II/18-RankFibres/README.md)

For a uniform fibre bound $r$ and fixed ranks on each diagonal line, the end-to-end interleaving cost is at most $2r-1$ times the largest interleaving step. Measuring steps by block-rank erosion gives the factor $2r$.

<a name="family-012"></a>

### [012 · Geometry inside a rank fibre](families/012.md)

A prescribed rank table on a square grid can have isomorphism classes parametrized by the field-valued points of an affine algebraic set. Within this fibre, a symmetric existential algebraic condition can decide whether two distinct points have interleaving distance one or two.

[Interleaving graphs of complete rank fibres](preprints/III/34-RealInputs/paper.pdf) · [III.34 · Description and files](preprints/III/34-RealInputs/README.md)

Constructs all the compatible classes, excluding extra isomorphism types. Over the reals the paper also studies the complexity of optimizing the distance subject to a specified rank table.

[Back to subjects](#subjects)

## 03. Tensor measurements and cup products

A single multiplication table can miss how classes from different branches interact. These papers specify which operations are retained and what can be recovered from them. [Catalog page 4](overview/Catalog.pdf#page=4)

<a name="family-013"></a>

### [013 · Inverting Euclidean tensor measurements](families/013.md)

For sums of abelian code tensors the observations recover a weighted distribution of cut-rank vectors up to scaling. Four explicit anchors suffice for a graph-tensor reconstruction. The companion papers ask how much measurement precision is needed and how many tensor legs must move.

[What Euclidean tensor prices recover in multiparameter persistence](preprints/I/05-Recovery/paper.pdf) · [I.05 · Description and files](preprints/I/05-Recovery/README.md)

Identifies the data determined by all Euclidean spectral values on finite sums of the specified codes. It also constructs filtrations with the same rings on every chain but different products across branches.

[Explicit algebraic placements for tensor measurements](preprints/I/06-ExplicitSites/paper.pdf) · [I.06 · Description and files](preprints/I/06-ExplicitSites/README.md)

Uses the origin and three coordinate points at distances $1,\sqrt{2},\sqrt{5}$ to read four-site graph tensors with multiplicity. The code version retains a weighted projective distribution.

[Finite precision and sharp query counts for Euclidean tensor measurements](preprints/II/22-Precision/paper.pdf) · [II.22 · Description and files](preprints/II/22-Precision/README.md)

Treats adversarial absolute error under sparsity and height bounds. Distinguishes fixed and adaptive query counts when the permitted error must be uniform in the multiplicities.

[Sharp grouping budgets for sparse Euclidean tensor measurements](preprints/III/21-Grouping/paper.pdf) · [III.21 · Description and files](preprints/III/21-Grouping/README.md)

Measures the cost of moving only some labelled legs away from a common site. For at most $s$ graph block types, the exact budget is twice $1+\lfloor\log_2 s\rfloor$ in the stated large-arity range.

<a name="family-014"></a>

### [014 · What separate cup products miss](families/014.md)

Finite Euclidean examples agree on ordinary persistence, cup-power and partition images, and the individual analytic ranks specified in the paper. A directional tensor measurement separates them. Concatenated contractions or a suitably chosen joint analytic-rank query can also distinguish these examples.

[Directional cup products on Euclidean Rips filtrations](preprints/I/S04-AnalyticClouds/paper.pdf) · [I.S04 · Description and files](preprints/I/S04-AnalyticClouds/README.md)

A pair of 64-point clouds realizes the homotopy interleaving distance through a degree-one product. A second pair of 239-point clouds with no distance ties also realizes the strict comparison and twice the Gromov-Hausdorff distance.

[Cup and partition barcodes with prescribed distances](preprints/I/S02-CupPartitions/paper.pdf) · [I.S02 · Description and files](preprints/I/S02-CupPartitions/README.md)

Exchanging the last two facets in a simplex-wise filtration separates cup powers from separately recorded partition barcodes in both directions. It matters whether all output spaces are kept together.

[Finite metrics from an equilateral cup-product test](preprints/I/S03-RipsSpectrum/paper.pdf) · [I.S03 · Description and files](preprints/I/S03-RipsSpectrum/README.md)

Embeds any finite metric in a collection of Euclidean clouds with the same distance multiset, ordinary persistence and specified product images. A spectral measurement of the cup product recovers the varying metric.

<a name="family-015"></a>

### [015 · Width bounds and surviving products](families/015.md)

Under the stated graph and width assumptions a Rips map factors up to homotopy through a graph. Surviving one-dimensional classes must admit simultaneous lifts with vanishing pairwise products. Branching filtrations test this condition beyond the data on any one chain.

[Spectral scalar curvature and persistent cup products](preprints/III/51-CupWidth/paper.pdf) · [III.51 · Description and files](preprints/III/51-CupWidth/README.md)

Derives Rips and intrinsic Čech tests from graph factorizations and gives a quantitative inverse estimate. The assumptions on ambient width, loop lengths and sampling scale are part of the obstruction.

<a name="family-016"></a>

### [016 · Recovering factors of tensor products](families/016.md)

For symmetric powers of degrees $d$ through $D$ with multiplication over the complex numbers, the sharp inverse factor changes from infinite to three at $D=2d+1$ and to one at $D=3d$, for $d\geq2$. Translated tensor factors give another inverse problem on a grid.

[Recovering interleavings from symmetric powers](preprints/III/18-Symmetry/paper.pdf) · [III.18 · Description and files](preprints/III/18-Symmetry/README.md)

Realizes both obstructions with planar inputs of fibre dimension at most two. The tests retain multiplication between the observed degrees. Polarization gives an alternative route to exact recovery.

[Stable inversion of shifted tensor products and the cost of periodicity](preprints/III/24-Periodic/paper.pdf) · [III.24 · Description and files](preprints/III/24-Periodic/README.md)

Uses images inside grid cells to construct an exact preimage from small observation error. Nonvanishing of the target fibres and the presence of a constant line summand lead to different inverse estimates.

<a name="family-017"></a>

### [017 · Nilpotence of line configurations](families/017.md)

Two inequivalent configurations of $k\geq4$ distinct labelled lines in a plane give a difference in the split Grothendieck ring. Its nilpotency index under pointwise tensor product is the largest odd integer below $k$. The ideal generated by these differences has separate behavior.

[How many tensor factors erase a configuration of lines?](preprints/II/33-Nilpotence/paper.pdf) · [II.33 · Description and files](preprints/II/33-Nilpotence/README.md)

Realizes the algebraic calculation by bifiltrations of maximum fibre dimension two at distance one. It distinguishes powers of one difference from products of several differences.

<a name="family-018"></a>

### [018 · Recovery after erasures](families/018.md)

In a model built from homogeneous forms, the number of sites needed to recover the homology module can differ from that for the cohomology algebra. In a second model, signed sums of ranks recover sparse box decompositions under specified noise and erasure budgets.

[Erasure thresholds for symmetric tensors in bipersistence](preprints/III/22-Jets/paper.pdf) · [III.22 · Description and files](preprints/III/22-Jets/README.md)

Represents Taylor data by products of degree-two classes on sublevel filtrations. At a threshold, deleting one site may hide a change of cohomology algebra while preserving all nested cup powers.

[Signed rank measurements for multipersistence with erasures and noisy prefixes](preprints/III/23-FixedSigns/paper.pdf) · [III.23 · Description and files](preprints/III/23-FixedSigns/README.md)

Separates constant absolute noise from uniform inverse Lipschitz control. A related Bernoulli restricted-isometry argument obtains a supremal fixed erasure fraction of one half for sparsity at least two.

[Back to subjects](#subjects)

## 04. Coefficients, derived diagrams and sheaves

Changing the coefficient ring can affect existence, uniqueness and limits. The arithmetic papers specify which external inputs enter the persistence argument. [Catalog page 5](overview/Catalog.pdf#page=5)

<a name="family-019"></a>

### [019 · Finite probes for operations and complexes](families/019.md)

Kernel counts over finite rings, orders of derived Hom groups and tests of multiplication recover different kinds of diagrams under their respective finiteness hypotheses. For a complex with cohomology in $w$ consecutive degrees, the projective probe length $w+1$ can be necessary.

[Finite projective tests for derived persistence](preprints/I/15-ProjectiveTests/paper.pdf) · [I.15 · Description and files](preprints/I/15-ProjectiveTests/README.md)

Over a finite cyclic coefficient ring and a finite poset, records the orders of derived Hom groups from bounded projective complexes. A six-by-six grid witnesses sharpness of the probe length.

[Reconstructing persistent operations over finite rings](preprints/I/07-SharedTests/paper.pdf) · [I.07 · Description and files](preprints/I/07-SharedTests/README.md)

Recovers diagrams of finite modules with linear and bilinear operations over a fixed finite commutative ring, including the use of the same input variable more than once.

[Finite tests and exact distances for multiplicative persistence](preprints/II/23-Cochains/paper.pdf) · [II.23 · Description and files](preprints/II/23-Cochains/README.md)

Gives finite scalar tests up to diagram quasi-isomorphism for bounded, simply connected cohomology over finite fields. A separate calculation treats a published five-stage example.

[Stable comparison of derived persistence by ranks of composition maps](preprints/III/29-DerivedRanks/paper.pdf) · [III.29 · Description and files](preprints/III/29-DerivedRanks/README.md)

Uses the simultaneous action of delayed precomposition on Hom spaces. With an input-dependent probe it bounds derived interleaving in terms of erosion and a shifted Hom dimension.

<a name="family-020"></a>

### [020 · Scalar projections and joint transforms](families/020.md)

Two local systems on a circle of radius $R$ can have separately isomorphic direct images for every continuous real function yet lie at convolution distance $2R$ in the plane. A joint system of closed half-space images retains every delay for ordinary sheaves under the stated direction condition.

[Scalar projections of circle-supported sheaves](preprints/I/10-Projections/paper.pdf) · [I.10 · Description and files](preprints/I/10-Projections/README.md)

Computes the separate and ambient comparisons for circle-supported local systems. An isomorphism chosen anew for each function can conceal the monodromy.

[Joint Radon transforms and the geometry of convolution distance](preprints/II/24-JointRadon/paper.pdf) · [II.24 · Description and files](preprints/II/24-JointRadon/README.md)

Works over the open dual unit ball and analyzes changes on the sphere and for hyperplane images. Compact complexes outside the recovery range give further failures.

<a name="family-021"></a>

### [021 · Zero distance over the integers](families/021.md)

Continuum many locally constructible sheaves on the line can have pairwise convolution distance zero and distinct isomorphism types. Their jumps escape to infinity. Pullback to a cylinder gives a second consequence of the same construction. Compact support changes the conclusion.

[Zero distance and integral coefficients](preprints/I/11-ZeroDistance/paper.pdf) · [I.11 · Description and files](preprints/I/11-ZeroDistance/README.md)

Approximates a common 2-adic slope by finite congruences with free rank-two stalks. Distinguishes the locally finite construction from a limit problem on a compact base, where jumps can accumulate.

<a name="family-022"></a>

### [022 · Spaces of interleavings](families/022.md)

Integral bifiltrations realize affine schemes of finite type up to specified unit factors. Following witnesses through increasing delays retains information lost by their counts. Reduction modulo a prime can admit a witness that fails to lift even to the square of that prime.

[Integral witnesses and the space of interleavings](preprints/I/08-Arithmetic/paper.pdf) · [I.08 · Description and files](preprints/I/08-Arithmetic/README.md)

Encodes integral polynomial equations in the two interleaving maps. The construction commutes with base change to a nonzero commutative ring and can preserve every chain restriction.

[Interleaving schemes, marked curves and arithmetic specialization](preprints/II/19-Progressions/paper.pdf) · [II.19 · Description and files](preprints/II/19-Progressions/README.md)

Describes a transition over a field by an affine projection followed by a closed immersion. It also realizes finite chains of closed immersions up to a common unit factor.

[Exceptional primes and the arithmetic of interleavings](preprints/II/20-Primes/paper.pdf) · [II.20 · Description and files](preprints/II/20-Primes/README.md)

Compares interleavings modulo a prime and its square. The quantitative lower bound on exceptional primes uses a cited explicit arithmetic inequality as an external theorem.

[Stable tests for the merging of interleaving witnesses](preprints/II/29-WitnessShapes/paper.pdf) · [II.29 · Description and files](preprints/II/29-WitnessShapes/README.md)

Shows that even counts at every delay and a linearized barcode can miss the way three distinct witnesses merge. A stable test detects the entire discrepancy in the example.

<a name="family-023"></a>

### [023 · Infinite inputs and attainment](families/023.md)

Solvability of countable polynomial systems links two questions. One concerns attainment for semicontinuous q-tame modules. The other concerns the descriptive complexity of feasibility on countable grids. Each statement uses its own coefficient and input conventions.

[Attaining the interleaving distance and sampling compact families](preprints/I/12-EndpointAndSampling/paper.pdf) · [I.12 · Description and files](preprints/I/12-EndpointAndSampling/README.md)

Relates attainment of finite interleaving distances in dimension at least two to a completeness property of the field. Over a countably infinite field feasible delays can form the open ray above one.

[A logical dichotomy for bounded-dimensional interleavings](preprints/II/10-Dichotomy/paper.pdf) · [II.10 · Description and files](preprints/II/10-Dichotomy/README.md)

Encodes countably many equations in bounded-dimensional planar diagrams with a fixed centre. In the discrete coding the feasibility set is closed or complete analytic according to the stated field criterion.

<a name="family-024"></a>

### [024 · Selmer filtrations and trace kernels](families/024.md)

For the specified family of cyclic trace kernels, a first-layer central value determines a range of the divisibility filtration of Selmer duals. This is an arithmetic application with explicit hypotheses on the tower and layer range. It makes no general claim about elliptic curves.

[Selmer persistence and cyclic trace kernels](preprints/II/21-Selmer/paper.pdf) · [II.21 · Description and files](preprints/II/21-Selmer/README.md)

Forms a persistence module from the character kernels of a cyclic action on an abelian variety. A separate integral reconstruction uses a modular element for primes at least five.

[Back to subjects](#subjects)

## 05. Homotopy and geometric realization

Realization asks whether algebraic comparisons come from actual spaces. For a family of comparisons, compatibility around loops can matter as much as the cost of each edge. [Catalog page 6](overview/Catalog.pdf#page=6)

<a name="family-025"></a>

### [025 · The price of homotopy rectification](families/025.md)

For real-indexed diagrams of unbased spaces the proposed optimal factor from the intermediate to the strong distance is three. Finite examples give triples $(1,1,3-1/d)$ for $d\geq2$. A locally finite example reaches $(1,1,3)$. The earlier papers treat the outer comparison.

[The sharp cost of rectifying interleavings in the homotopy category of diagrams](preprints/III/09-Middle/paper.pdf) · [III.09 · Description and files](preprints/III/09-Middle/README.md)

Constructs a higher coherence obstruction that persists on strict replacements. Finite-step examples can be realized by finite CW filtrations or ordinary Rips filtrations of finite Euclidean clouds.

[The exact cost of rectifying finitely many time phases](preprints/II/01-Phases/paper.pdf) · [II.01 · Description and files](preprints/II/01-Phases/README.md)

Uses the longest gap between the critical times modulo twice the delay. For a fixed number of distinct phases it gives a sharp improvement over the uniform outer bound.

[The optimal rectification factor for homotopy interleavings](preprints/II/02-Triple/paper.pdf) · [II.02 · Description and files](preprints/II/02-Triple/README.md)

Gives integer-indexed examples requiring step $3m-1$ from a homotopy commutative comparison at step $m$. It also treats localization of diagrams and alternating-chain bounds.

<a name="family-026"></a>

### [026 · Universality after changing fields](families/026.md)

For at least two parameters and positive homological degree, the proposed classification singles out prime fields under the stated extended-pseudometric convention. The zero-degree obstruction is prior work. A separate bound quantifies the effect of extending coefficients under fibre dimension constraints.

[The largest stable distance after extension of scalars](preprints/II/03-Universality/paper.pdf) · [II.03 · Description and files](preprints/II/03-Universality/README.md)

Compares stable distances on realizable endpoints with sublevel-set stability. Examples over nonprime fields can have injective arrows. The formal field-gap calculation covers only part of the topological argument.

[Linear approximation and coefficient distortion by local images](preprints/II/04-Windows/paper.pdf) · [II.04 · Description and files](preprints/II/04-Windows/README.md)

When both fibre dimensions are at most $r$, the proposed bound on contraction under field extension is $2r-1$. A separate image-diagram algorithm uses a bound on just one input.

<a name="family-027"></a>

### [027 · Lifting Rips barcodes](families/027.md)

Finite lists of graded barcodes in positive degrees admit simultaneous isometric lifts in the stated Rips model. Ordinary degree zero behaves differently. On nonempty finite metric spaces the relevant stable distance is computed by sorted, zero-padded lists of finite death times.

[Exact metric lifts of Vietoris–Rips persistence](preprints/II/05-RipsLifts/paper.pdf) · [II.05 · Description and files](preprints/II/05-RipsLifts/README.md)

Separates the all-degrees formulation from its positive-degree restriction. The Rips convention compares edge lengths with twice the filtration scale.

<a name="family-028"></a>

### [028 · Simultaneous realizations and monodromy](families/028.md)

Finite monodromy on colimits characterizes the stated finite simultaneous realization up to simplicial relabelling. For positive rational homology with prescribed comparisons on one fixed polyhedron, preservation of full integral lattices takes its place. Size bounds explain a further cost of requiring simultaneous lifts.

[Simultaneous geometric lifts and their monodromy](preprints/II/06-Simultaneous/paper.pdf) · [II.06 · Description and files](preprints/II/06-Simultaneous/README.md)

Uses a finite cover of the comparison graph to kill monodromy while retaining short paths. Zero colimits and finite prime coefficients give positive cases.

[The size of simultaneous inverse persistent homology](preprints/II/07-SizeBounds/paper.pdf) · [II.07 · Description and files](preprints/II/07-SizeBounds/README.md)

Constructs lifts over finite prime fields with an upper bound independent of the spread of grades. Compares the number of vertices needed for one pair with the cost for several linked comparisons.

[Integral monodromy and simultaneous sublevel realizations](preprints/II/08-Lattice/paper.pdf) · [II.08 · Description and files](preprints/II/08-Lattice/README.md)

Asks for homeomorphisms realizing the two specified maps at every edge with positive delay. The criterion keeps track of integral lattices in the rational colimit transports.

<a name="family-029"></a>

### [029 · Ambient dimension for sublevel realizations](families/029.md)

For positive degree $h$ over a prime field, two finitely presented modules with zero colimit admit piecewise linear realizations on a common ball or sphere of dimension $h+3$ at the interleaving cost. A converse for fixed ambient manifolds has additional field and parameter hypotheses.

[Sharp ambient dimension for multiparameter persistence](preprints/II/09-Dimension/paper.pdf) · [II.09 · Description and files](preprints/II/09-Dimension/README.md)

Builds a common domain for a pair and studies universality of a fixed compact manifold. The sharp converse over finite prime fields already uses four parameters and requires vanishing homology in degree $h$.

<a name="family-030"></a>

### [030 · Testing coherent changes of coordinates](families/030.md)

On the specified bounded-degree complexes a triangle test gives linear soundness uniformly in the number of bars and delays. For binary barcodes the obstruction depends on the multiplicity of a surviving interval. The accompanying quotient-sheaf questions depend on the allowed weights.

[Local tests for coherent persistent comparisons](preprints/III/28-Coherence/paper.pdf) · [III.28 · Description and files](preprints/III/28-Coherence/README.md)

Compares surviving images after the later endpoint delay. It treats unrestricted-weight obstructions and a separate logarithmic estimate for controlled weights. The partite variants have additional hypotheses.

[Back to subjects](#subjects)

## 06. Complexity of interleavings

Distinguish a threshold decision from an approximation, and a general presentation from a decomposed input. The complexity statements use the encodings of the cited manuscripts. [Catalog page 7](overview/Catalog.pdf#page=7)

<a name="family-031"></a>

### [031 · Hardness under restricted observations](families/031.md)

The reductions encode a fixed-factor gap for ordinary bipersistence interleavings even when generalized ranks agree. Variants impose injectivity, bounded lifetimes or agreement on subdiagrams of growing width. A separate construction transfers hardness to degree-Rips components of Euclidean clouds.

[Approximation gaps for the interleaving distance](preprints/I/01-Hardness/paper.pdf) · [I.01 · Description and files](preprints/I/01-Hardness/README.md)

Encodes a promise graph-colouring instance by six subspace flags. The hard inputs share generalized ranks and Betti numbers. The cited graph hardness theorem and the bit complexity of the encoding are separate inputs.

[Large approximation gaps with bounded fibres and bounded lifetimes](preprints/II/13-LocalGaps/paper.pdf) · [II.13 · Description and files](preprints/II/13-LocalGaps/README.md)

Keeps dimensions and lifetimes bounded in terms of the desired factor. It can arrange agreement on all restrictions of any prescribed fixed finite width.

[Interleaving hardness at fixed rank and growing observation width](preprints/II/14-Width/paper.pdf) · [II.14 · Description and files](preprints/II/14-Width/README.md)

Makes all restrictions of width up to a fixed positive fraction of the side of the grid isomorphic in hard pairs. The fraction depends on the gap.

[Approximation hardness for degree-Rips components](preprints/I/S05-DegreeRips/paper.pdf) · [I.S05 · Description and files](preprints/I/S05-DegreeRips/README.md)

Encodes the gap in ordinary and reduced degree-zero degree-Rips homology of rational Euclidean point clouds, with the same pair working over all fields.

<a name="family-032"></a>

### [032 · Rectangle sums and free modules](families/032.md)

For bounded half-open planar rectangles, the hard instances have bottleneck distance three and interleaving distance one or three over every field. The gap gives the optimal approximation threshold under $\mathrm{P}\ne\mathrm{NP}$. A separate construction reaches the decision problem for free modules in three parameters.

[Sharp approximation hardness for interleavings of planar rectangle sums](preprints/III/31-PlaneBoxes/paper.pdf) · [III.31 · Description and files](preprints/III/31-PlaneBoxes/README.md)

Maps a Boolean formula to two planar rectangle sums. Satisfiability determines whether compatible crossing maps exist at delay one. The gap also applies to free modules in four parameters.

[Interleaving distance with prescribed rectangle corners](preprints/III/30-FourBox/paper.pdf) · [III.30 · Description and files](preprints/III/30-FourBox/README.md)

Fixes one list of rectangles and varies a pairing of lower and upper corners in the other. Studies threshold decision, geodesics within rectangle sums and the effect of common repetitions.

[Interleavings of free modules in three parameters](preprints/III/32-Three/paper.pdf) · [III.32 · Description and files](preprints/III/32-Three/README.md)

Proposes NP-completeness over each fixed finite field with integer coordinates. Its separate finite-rank ratio calculation runs through rank ten in the paper. The unrestricted optimal ratio remains a different question.

<a name="family-033"></a>

### [033 · Matching through directed paths](families/033.md)

For a one-sided inverse pair, the smaller side admits an injection controlled by the number of distinct profiles, independently of their multiplicities. A separate gap theorem concerns the first radius of solvability under directed weakening. The two statements use different input promises.

[From inverse matrices to short reciprocal matchings](preprints/II/16-Staircase/paper.pdf) · [II.16 · Description and files](preprints/II/16-Staircase/README.md)

Bounds the directed distances in both directions by order $\sqrt{m}\log(2m)$ for $m$ distinct incoming and outgoing profiles on the smaller side. Rectangular matrices and unequal multiplicities are allowed.

[The factor three under directed weakening](preprints/III/33-HardStairs/paper.pdf) · [III.33 · Description and files](preprints/III/33-HardStairs/README.md)

Studies radii $a$ and $3a$ for positive odd $a$. The obstruction survives bounded degree. A six-step identity prevents the proposed amplification by tensor, symmetric and exterior powers.

<a name="family-034"></a>

### [034 · Encoding algebraic feasibility](families/034.md)

Parametrized interleavings on finite grids express existential conditions over the field. A two-dimensional fibre bound suffices for a one-versus-two construction. For any prescribed larger integer gap, bounded fibres and bounded lifetimes can be retained with bounds depending on the gap.

[Existential sets as distance thresholds in bipersistence](preprints/I/09-ArithmeticGap/paper.pdf) · [I.09 · Description and files](preprints/I/09-ArithmeticGap/README.md)

Realizes existential sets by distance-one thresholds on fixed finite grids. The comparison uses a fixed centre and can keep generalized ranks constant.

[Polynomial equations in bipersistence of fibre dimension two](preprints/II/11-Small/paper.pdf) · [II.11 · Description and files](preprints/II/11-Small/README.md)

Implements polynomial equations by interleavings of planar modules of fibre dimension at most two. The reduction works for finite or countable systems and respects field extensions.

[Polynomial equations in bounded-dimensional bipersistence](preprints/II/12-Words/paper.pdf) · [II.12 · Description and files](preprints/II/12-Words/README.md)

Encodes feasibility by distances one and a prescribed integer at least two. The modules can agree on ranks, Betti numbers and all restrictions of a chosen bounded width.

<a name="family-035"></a>

### [035 · Finite-order presentation distances](families/035.md)

For the graph-derived inputs the ordinary interleaving distance is one, but a finite-order presentation distance records the minimum number of uncut edges. This gives hardness at fixed finite rational orders. Attainment and certificate bounds require their own hypotheses.

[Presentation distances, graph cuts and geodesics](preprints/II/15-PresentationPaths/paper.pdf) · [II.15 · Description and files](preprints/II/15-PresentationPaths/README.md)

Computes the finite-order comparison in terms of a graph optimum and treats order-one edit certificates over fixed finite fields. The general higher-order attainment and merge-tree approximation problems remain separate.

<a name="family-036"></a>

### [036 · Metric and polyhedral realizations](families/036.md)

Every finite rational metric embeds in a family of absolutely indecomposable bifiltrations with fixed ranks and Betti numbers. For a different family the convex hull of a normalized witness space realizes a perfect-matching polytope. Both constructions retain information beyond pairwise arrow ranks.

[Two algorithmic reductions for bifiltrations](preprints/I/16-Algorithms/paper.pdf) · [I.16 · Description and files](preprints/I/16-Algorithms/README.md)

Transfers a candidate-facility clustering problem to interleaving distance on the constructed family. The polyhedral construction separately tracks the feasible maps and their convex hull.

[Back to subjects](#subjects)

## 07. Algorithms for recovering diagrams

The input may be a matrix, a hidden configuration or an oracle returning a rank. The papers count different resources, including expanded dimension, queries and parallel complexity. [Catalog page 8](overview/Catalog.pdf#page=8)

<a name="family-037"></a>

### [037 · The cost of external tensor probes](families/037.md)

In the finite-field family with maximum fibre dimension $2n$, fixed external tensor order $k$ gives cost $q^{n/k}$ up to polynomial factors in $n$. Pointwise tensor powers of order at least two can agree throughout the family. Optimizing external probes leads to a different cost scale.

[How tensor order changes the cost of reconstructing a persistence module](preprints/III/13-Orbit/paper.pdf) · [III.13 · Description and files](preprints/III/13-Orbit/README.md)

Builds a fixed grid on which ordinary generalized ranks agree. Gives lower bounds allowing adaptive randomized probes and upper bounds using a list fixed before the input is known.

[Factorial compression in tensor rank recovery](preprints/III/14-OrbitGrowth/paper.pdf) · [III.14 · Description and files](preprints/III/14-OrbitGrowth/README.md)

Implements a shift on factorially many orderings by a polynomial number of equations. Improves the leading upper constant in the optimized logarithmic cost estimate.

[Adaptation and divisibility in tensor rank recovery](preprints/III/15-Adaptation/paper.pdf) · [III.15 · Description and files](preprints/III/15-Adaptation/README.md)

Studies a hidden irreducible polynomial and identifies when allowing arbitrarily many predetermined rank queries removes the gap from adaptive cost. The outcome depends on divisibility and field size.

<a name="family-038"></a>

### [038 · Operators hidden in subspaces](families/038.md)

Over a fixed finite field, a polynomial list of tests recovers the generated algebra and its radical-layer multiplicities under the cited hitting theorem. These data classify several specified actions. For pairs of operators with all length-two products zero, adaptation can lower the required tensor order.

[Fixed observations of hidden operators in multiparameter persistence](preprints/III/17-Frames/paper.pdf) · [III.17 · Description and files](preprints/III/17-Frames/README.md)

Recovers marked algebras and layer data. It classifies single operators, semisimple actions and projective modules over their image algebras. It gives a limitation for unrestricted tuples.

[Tensor order and adaptation for hidden matrix pencils](preprints/III/16-Hierarchy/paper.pdf) · [III.16 · Description and files](preprints/III/16-Hierarchy/README.md)

For a bound $L$ on the sum of left minimal indices, the proposed least polynomial-cost orders are $L+2$ adaptively and $L+3$ for a predetermined list in the stated model.

<a name="family-039"></a>

### [039 · Computing isomorphism and multiplicity](families/039.md)

Over a fixed finite field, a signed combination of a constant number of explicit matrix ranks measures a weighted squared difference of indecomposable multiplicities. A companion study treats parallel isomorphism, indecomposability and recognition of interval or rectangle decompositions in fixed characteristic.

[Comparing persistence modules with a constant number of matrix ranks](preprints/III/25-Radical/paper.pdf) · [III.25 · Description and files](preprints/III/25-Radical/README.md)

Uses the commutator quotient and finite-algebra splitting to reach two explicit rank queries for quiver arrays. The matrices have polynomial size and entries affine in the input arrows.

[Parallel isomorphism and decomposition of persistence modules](preprints/III/26-Parallel/paper.pdf) · [III.26 · Description and files](preprints/III/26-Parallel/README.md)

Classifies decision and counting tasks for explicitly given finite quiver representations over finite fields of a fixed characteristic. The input convention allows a variable number of parameters.

<a name="family-040"></a>

### [040 · Rank games and simultaneous similarity](families/040.md)

For the specified Dawar-Holm games, simultaneous similarity gives a strictly finer equivalence at the same legal parameters. The scalar rank game has different complexity when a move replaces every pebble and when some remain. Simulation with extra variables is a separate problem.

[Rank games, simultaneous similarity and persistence](preprints/III/27-Logic/paper.pdf) · [III.27 · Description and files](preprints/III/27-Logic/README.md)

Studies fixed pebble counts, replacement sizes and finite nonempty sets of primes. A three-pebble hardness example already occurs on presentations of isomorphic persistence modules on a fixed square.

<a name="family-041"></a>

### [041 · Information in joint computations](families/041.md)

Binary examples agree on generalized ranks and Betti data while a coherent rank query distinguishes them at a smaller expanded dimension than randomized classical queries. A separate construction places distinct survival polynomials on filtrations of the same three-layer lattice.

[Rank queries and quantum depth for persistence modules](preprints/III/35-Shallow/paper.pdf) · [III.35 · Description and files](preprints/III/35-Shallow/README.md)

Compares coherent and randomized identification on an explicit binary family. The accounting includes expanded dimension, and the conclusion depends on how queries access the module.

[Circuit complexity of survival in bipersistence](preprints/III/36-Circuits/paper.pdf) · [III.36 · Description and files](preprints/III/36-Circuits/README.md)

Forms a generating polynomial from the vanishing grades of classes. Four bifiltrations give strict complexity differences for these polynomials while sharing standard rank and Betti observations.

<a name="family-042"></a>

### [042 · Local tests and finite memory](families/042.md)

In one promise problem, a nonadaptive observer needs order $\sqrt n$ local rank queries while an adaptive observer needs order $\log n$ at the chosen resolution. In a geometric example, integrated ranks with three inputs recover coordinates hidden from all restrictions of width at most two.

[The cost of detecting patterns in local persistence data](preprints/III/52-Removal/paper.pdf) · [III.52 · Description and files](preprints/III/52-Removal/README.md)

Distinguishes local rank queries from access to the individual entries of a witness. The two access models have different costs for one-sided detection of a forbidden pattern.

[Finite memory for Gaussian rank measurements](preprints/III/49-Memory/paper.pdf) · [III.49 · Description and files](preprints/III/49-Memory/README.md)

Uses two spatial cuts of Euclidean point clouds at a fixed Rips threshold. The family keeps generalized ranks and Betti numbers fixed and tests what can be recovered by a digital sensor.

[Back to subjects](#subjects)

## 08. Stabilization, sampling and statistics

Three operations lead to different metrics. One can charge errors in comparison maps, add a common summand or compare samples. The last two entries pass from individual inputs to laws. [Catalog page 9](overview/Catalog.pdf#page=9)

<a name="family-043"></a>

### [043 · Repairing approximate comparison maps](families/043.md)

If $u$ is the integrated rank of the two return errors in $d$ parameters, an extra delay of at most $u^{1/d}/2$ repairs the comparison in the stated model. A single box gives the sharp constant and exponent. Optimizing delay plus error gives a family of stable metrics.

[Integrated return errors in multiparameter persistence](preprints/II/30-ReturnLoss/paper.pdf) · [II.30 · Description and files](preprints/II/30-ReturnLoss/README.md)

Interpolates between exact common summands and ordinary interleaving by charging integrated return errors. The examples distinguish the repair bound from a bound on the size of an added summand.

<a name="family-044"></a>

### [044 · The mass of a common auxiliary](families/044.md)

For bounded finite-grid modules the limiting cost per copy is at least $d_{\mathrm I}^{d+1}/(4(d+1))$ in $d$ parameters, even after arbitrary repetitions. This estimate does not depend on fibre dimensions or the number of grid cuts. Equal diagonal ranks improve the coefficient.

[A direct inverse bound for normalized stabilization](preprints/III/41-DirectInverse/paper.pdf) · [III.41 · Description and files](preprints/III/41-DirectInverse/README.md)

Reserves summands during successive restrictions and moves a lattice along diagonal lines. It removes the rank restrictions of the earlier estimate and gives exact costs in special cases.

[The cost of stabilization in multiparameter persistence](preprints/II/32-Stabilization/paper.pdf) · [II.32 · Description and files](preprints/II/32-Stabilization/README.md)

Multiplies the minimum integrated dimension of an auxiliary by the delay and passes to small delays. The resulting metric has a maximality property among direct-sum translation-invariant pseudometrics under a mass bound.

[What survives normalized stabilization?](preprints/III/39-Uniform/paper.pdf) · [III.39 · Description and files](preprints/III/39-Uniform/README.md)

Explains the role of unmatched summands on a common grid and the dependence on one-sided rank information in earlier inverse estimates. Use III.41 for the unrestricted bound on bounded finite grids.

<a name="family-045"></a>

### [045 · Repetition and cancellation](families/045.md)

Repeating a pair of absolutely indecomposable modules can reduce the auxiliary cost per copy for every multiplicity at least two. A family with fibre dimension at most three gives a limiting ratio of $5/3$ between the single-copy cost and the cost per repeated copy.

[Cancellation without homogeneity for the mass of stabilization](preprints/III/37-Homogeneity/paper.pdf) · [III.37 · Description and files](preprints/III/37-Homogeneity/README.md)

Uses a configuration of six lines and six planes to force extra rank loss in a common summand. The construction works over every field in dimension at least two.

[How much does a common summand cost? A pointwise bound for persistence modules](preprints/III/38-ShortCost/paper.pdf) · [III.38 · Description and files](preprints/III/38-ShortCost/README.md)

Computes the minimum possible maximum fibre dimension at a prescribed positive delay and the leading integrated cost. The ratio estimate is uniform over multiplicities at least two.

[Rank loss and repeated summands in two-parameter persistence](preprints/III/40-Vanishing/paper.pdf) · [III.40 · Description and files](preprints/III/40-Vanishing/README.md)

Shows on a two-by-five ladder how a single rank-one change can survive repetition. Pointwise rank losses at selected samples do not by themselves certify a global inverse estimate.

<a name="family-046"></a>

### [046 · Sampling and finite presentation](families/046.md)

Even a compact one-parameter family can have uncountably many smoothed samples at one scale. A different observation, the labelled family of parallel diagonal restrictions, determines the distance from a q-tame module to the finitely presented modules. Mesh size bounds the uncertainty.

[Precompactness of persistence modules and the choice of a sampling scale](preprints/III/10-Compact/paper.pdf) · [III.10 · Description and files](preprints/III/10-Compact/README.md)

Separates precompactness from finiteness of a fixed sample set. The planar translated-lattice example has additional field hypotheses and a separate proof.

[Distance to finite presentation and smooth sublevel samples](preprints/III/43-Tails/paper.pdf) · [III.43 · Description and files](preprints/III/43-Tails/README.md)

Gives a sharp Lipschitz constant of $r+1$ under a fibre bound $r$ in at least two parameters for uniform diagonal comparison. Restricting only the lower endpoint to a lattice halves the uncertainty.

<a name="family-047"></a>

### [047 · Hilbert features and finite coordinates](families/047.md)

Sampling eroded diagrams on translated lattices gives a Hilbert distance after taking a square root. On families with a bounded number of grid cuts, doubling characterizes finite-dimensional bi-Lipschitz embeddability for the stated metrics. Predicting all stable tests by one linear decoder is more restrictive.

[A computable Hilbert embedding of multiparameter persistence](preprints/III/11-Hilbert/paper.pdf) · [III.11 · Description and files](preprints/III/11-Hilbert/README.md)

Integrates disagreement of isomorphism classes. The resulting negative-type metric admits upper and lower bounds independent of the number of critical grades on the specified bounded-support inputs.

[Globally Lipschitz Hilbert features for multiparameter persistence](preprints/III/12-Global/paper.pdf) · [III.12 · Description and files](preprints/III/12-Global/README.md)

Constructs a bounded globally Lipschitz Hilbert feature for rectangular grids, allowing unbounded tails. Examines the small-scale loss associated with the choice of weights.

[Finite-dimensional embeddings of persistence modules](preprints/III/44-Embedding/paper.pdf) · [III.44 · Description and files](preprints/III/44-Embedding/README.md)

Treats interleaving distance and the metric quotient of continuous matching separately, with a uniform bound on grid cuts and no fibre dimension bound.

[Stable decoding of persistence modules and approximation in Lipschitz-free spaces](preprints/III/45-Extension/paper.pdf) · [III.45 · Description and files](preprints/III/45-Extension/README.md)

Uses finite families of thin sums of squares to exhibit a transition from low rank to rank proportional to sample size in common linear prediction of stable scalar tests.

<a name="family-048"></a>

### [048 · Probability laws of whole modules](families/048.md)

Bounded mean features metrize weak convergence of Radon laws under the stated hypotheses. Nested samples yield a metric with Wasserstein topology on finite-moment laws. Under finite-field and size constraints the papers give entropy estimates and minimax rates.

[Kernel means on the interleaving completion](preprints/III/46-Radon/paper.pdf) · [III.46 · Description and files](preprints/III/46-Radon/README.md)

Identifies the integration domain of the unweighted feature and its topology. The smaller radius from two independent draws controls the tail condition.

[Nested erosion samples for transport between laws of persistence modules](preprints/III/47-Nested/paper.pdf) · [III.47 · Description and files](preprints/III/47-Nested/README.md)

Chooses times and lattice phases jointly so that coarser samples are functions of finer samples. A single transport plan then controls errors at multiple radii.

[Statistical recovery of laws of persistence modules](preprints/III/48-Statistics/paper.pdf) · [III.48 · Description and files](preprints/III/48-Statistics/README.md)

Constructs large packings even with generalized ranks and higher pointwise tensor powers held fixed. Treats uniform and moment bounds on the input budget.

<a name="family-049"></a>

### [049 · Energy and distance covariance](families/049.md)

For the Hilbert energy kernel, two independent radii determine the additional convergence condition beyond weak convergence. For distance covariance the paper distinguishes the integrability threshold for the population statistic from the one forced by repeated observations in empirical estimates.

[Tail criteria for distance covariance](preprints/III/58-RadonDistance/paper.pdf) · [III.58 · Description and files](preprints/III/58-RadonDistance/README.md)

Studies the cyclic four-point statistic across exponent ranges, with necessity in the indicated Hilbert setting. Cases for general metric spaces carry separate hypotheses.

[Energy kernels, square tails and distance covariance](preprints/III/57-Energy/paper.pdf) · [III.57 · Description and files](preprints/III/57-Energy/README.md)

Characterizes convergence of energy means for exponents between zero and two and constructs a metric completion. Earlier literature already separates some of the topologies considered here.

[Back to subjects](#subjects)

## 09. Point clouds and metric geometry

A comparison of point clouds may allow a correspondence, a bijection or a coupling. These choices lead to different recovery guarantees and computational problems. [Catalog page 10](overview/Catalog.pdf#page=10)

<a name="family-050"></a>

### [050 · Reconstructing geometric configurations](families/050.md)

Open families of planar point clouds can be identified by Rips barcodes even when the critical graph lacks global rigidity. Other examples have the same circumsphere hypergraph and different rigidity behavior on two open sets. Sufficient conditions and converse failures depend on the ambient metric.

[Seven points suffice for planar Vietoris–Rips identification without global rigidity](preprints/I/S09-SevenPoints/paper.pdf) · [I.S09 · Description and files](preprints/I/S09-SevenPoints/README.md)

Uses seven or more planar points at fixed cardinality. Selected unlabelled Euler jumps determine the configuration in an open family without requiring global rigidity of the critical framework.

[Local and global rigidity from circumsphere radii](preprints/I/S10-Circumspheres/paper.pdf) · [I.S10 · Description and files](preprints/I/S10-Circumspheres/README.md)

A fixed four-point hypergraph in three-space has different global rigidity on two open sets. A separate result concerns local rigidity for complete uniform hypergraphs.

[Rigidity and reconstruction from persistence and circumradii](preprints/II/25-InversePersistence/paper.pdf) · [II.25 · Description and files](preprints/II/25-InversePersistence/README.md)

Gives rigid critical graph constructions in Euclidean dimensions at least two. In the maximum norm a different example separates labelled rigidity from recovery of the unlabelled barcode.

<a name="family-051"></a>

### [051 · Elder-rule staircodes](families/051.md)

Four-point examples rule out both proposed uniform inequalities. In one example equal staircodes hide a positive interleaving distance. In another, arbitrarily small changes to heights cause a jump in the staircode. The analysis separates the two failure mechanisms.

[Four-point obstructions to stability of elder-rule staircodes](preprints/I/S08-Staircodes/paper.pdf) · [I.S08 · Description and files](preprints/I/S08-Staircodes/README.md)

Works over every field and verifies both comparisons on at most three points. A related earlier example is recorded in the question ledger.

<a name="family-052"></a>

### [052 · The size of degree-Rips presentations](families/052.md)

In bounded doubling dimension, the worst-case presentation size of degree-Rips components on $n$ points has order $n\log n$. Examples on a line already force the lower bound. The paper also analyzes approximation, pointwise powers and the trade-off between generators and shared scales.

[Sharp size bounds for degree-Rips persistence](preprints/III/50-Pinned/paper.pdf) · [III.50 · Description and files](preprints/III/50-Pinned/README.md)

Compares additive degree error with multiplicative scale error. It treats first homology separately. Its shift-dimension comparison concerns specified upset sums and leaves more general interval classes outside the bound.

<a name="family-053"></a>

### [053 · Recovering diagrams from Gaussian curves](families/053.md)

For finite endpoints, a common fixed positive bandwidth and the stated positive point weights, a single Gaussian persistence curve determines the diagram. Separating midpoints and lengths gives an explicit reconstruction argument. Normalizing the entire diagram can destroy this separation.

[Reconstruction from Gaussian persistence curves](preprints/I/13-Gaussian/paper.pdf) · [I.13 · Description and files](preprints/I/13-Gaussian/README.md)

Adds a bound on exact samples and studies stability on separated parameter classes. Classical identifiability offers another route to the finite result.

<a name="family-054"></a>

### [054 · Graph cuts and metric transport](families/054.md)

For two uniform graph metrics of diameter two, the unregularized Gromov-Wasserstein cost encodes the minimum number of uncut edges. Rational couplings in this construction can be rounded to bijections without increasing cost. Approximation hardness uses an external graph theorem at fixed finite rational orders.

[Graph cuts and Gromov–Wasserstein distances](preprints/I/14-Transport/paper.pdf) · [I.14 · Description and files](preprints/I/14-Transport/README.md)

Computes costs for arbitrary couplings on the constructed graphs and gives two-distance Euclidean realizations. The external complexity reduction has its own input conventions.

<a name="family-055"></a>

### [055 · Comparing metric spaces under different constraints](families/055.md)

The proposed algorithm for rational subsets of a line finds an optimal Gromov-Hausdorff correspondence in polynomial time. Requiring a bijection gives an NP-complete threshold problem on the stated inputs. Further papers treat planar approximation, observations of graphs and counting on trees.

[Exact Gromov–Hausdorff distance and bijective distortion on the line](preprints/II/31-Line/paper.pdf) · [II.31 · Description and files](preprints/II/31-Line/README.md)

Allows many-to-many correspondences on rational line sets of possibly different sizes and on vertex metrics of unweighted caterpillars. The polynomial degree may be large.

[Graph distortion and persistent configurations](preprints/II/27-Graphs/paper.pdf) · [II.27 · Description and files](preprints/II/27-Graphs/README.md)

Relates persistent graph observations to bounded-treewidth homomorphism counts. It also supplies reductions for bijective alignment on the line and on caterpillar trees.

[Planar matching, tree distortion and a sharp doubling obstruction](preprints/II/28-LowDimension/paper.pdf) · [II.28 · Description and files](preprints/II/28-LowDimension/README.md)

Gives factor 48 for planar bijections and couplings and factor 40 for unrestricted correspondences under maximum additive distortion. The unconfirmed factor 28 is excluded.

[Counting low-distortion bijections between trees](preprints/II/34-TreeCounts/paper.pdf) · [II.34 · Description and files](preprints/II/34-TreeCounts/README.md)

Counts bounded-distortion bijections on trees by reducing verification to a small number of labels per branch. The stated runtime uses an external Boolean tensor contraction theorem.

<a name="family-056"></a>

### [056 · Transport maps from noisy moments](families/056.md)

A simplicial bifiltration represents the largest discrepancy among specified localized measurements of a Brenier map. A common sign reversal leaves generalized ranks fixed. Four-grade restrictions can miss the sign, while a suitable five-grade block rank recovers it.

[Recovering transport bifiltrations from noisy moments](preprints/III/59-Brenier/paper.pdf) · [III.59 · Description and files](preprints/III/59-Brenier/README.md)

Gives a nonexpansive retraction to the parameter box using a thresholded rank test. Studies integer realizations of the construction and recovery from noisy measurements.

[Back to subjects](#subjects)

## 10. Combinatorics, geometry and physical models

These applications include problems from neighboring subjects. An external theorem may enter as an assumption, or a persistence construction may express an observation problem from another field. [Catalog page 11](overview/Catalog.pdf#page=11)

<a name="family-057"></a>

### [057 · Coverage and random inclusion matrices](families/057.md)

For fixed subset sizes, the proposed hitting time for generation of the integer row lattice is the time the last smaller set is covered. The paper treats repeated coverage, erasures and a cross-characteristic subspace analogue. A related decoder reconstructs a metric table from sampled observations.

[Random inclusion matrices and unlabelled persistence](preprints/II/26-Inclusion/paper.pdf) · [II.26 · Description and files](preprints/II/26-Inclusion/README.md)

Separates integer generation and the Poisson window from earlier real-rank thresholds. The finite-vector-space result imposes a coefficient condition and has a separate equality classification.

<a name="family-058"></a>

### [058 · Filling, girth and torsion](families/058.md)

The proposed minimum essential edge density for two-torsion in flag complexes is $30/11$. This is a deterministic threshold. The paper also bounds binary volume distortion by hypercuts and gives a range with sharp two-dimensional girth estimates up to absolute factors.

[Sparse fillings and torsion in random filtrations](preprints/III/53-Threshold/paper.pdf) · [III.53 · Description and files](preprints/III/53-Threshold/README.md)

Studies fillings of one boundary and the first occurrence of torsion. The probabilistic threshold and other density questions have additional requirements.

<a name="family-059"></a>

### [059 · Recovering ordered data after deletions](families/059.md)

Two planar modules of maximum dimension two can agree on every proper product subgrid yet be one unit apart. Complete collections of subarrays can recover ordered binary data at sublinear side length. Averaged ranks alone may still lose information.

[Anonymous level deletions in persistence and array reconstruction](preprints/III/54-Deletions/paper.pdf) · [III.54 · Description and files](preprints/III/54-Deletions/README.md)

A pair on an $n$ by $n$ grid is revealed only when all levels survive, an event of probability $p^{2n}$ at retention probability $p$. A second construction models binary matrix deletion traces.

[Polynomial peaks on grids and the precision of averaged persistence ranks](preprints/III/55-Peaks/paper.pdf) · [III.55 · Description and files](preprints/III/55-Peaks/README.md)

Uses a polynomial concentrated at one grid point to bound recovery and precision for averaged samples. It distinguishes complete decks of subarrays from their means.

<a name="family-060"></a>

### [060 · Broadcasting on trees](families/060.md)

In the stated four-state ferromagnetic model, positive weighted capacity suffices for reconstruction on locally finite trees even when edge parameters approach one. For a related bifiltration, ranks on a tensor square test membership in the same class.

[Weighted reconstruction on trees and anonymous tensor comparisons](preprints/III/56-Channels/paper.pdf) · [III.56 · Description and files](preprints/III/56-Channels/README.md)

Connects error at each interleaving radius with a partition estimation problem. Compares terminal observations, correlated priors and fixed observation schedules under the specified noise models.

<a name="family-061"></a>

### [061 · Isoperimetric regions on a flat torus](families/061.md)

Using the cited classification of minimizers on the cubic three-torus, two line restrictions recover their pairwise interleaving distances. Volume and the largest eigenvalue of the surface normal moment matrix give a square-root estimate. Nearly minimizing competitors require additional geometric analysis.

[Two-sided persistence of isoperimetric regions in the cubic three-torus](preprints/III/60-Normal/paper.pdf) · [III.60 · Description and files](preprints/III/60-Normal/README.md)

Studies first homology of points simultaneously close to the region and to its exterior. The isoperimetric classification is an external input. A separate argument examines smooth competitors with small positive perimeter deficit.

<a name="family-062"></a>

### [062 · Precision of transfer-operator traces](families/062.md)

Two graph matchings define a permutation. Its orbits supply stable tests attaining the interleaving distance on these inputs. For distinct cycle lengths between $m$ and $2m$, scalar traces can have separation as small as $\exp(-\Theta(\sqrt m))$, even with the full time series.

[How accurately must we measure a positive transfer operator?](preprints/III/61-Transfer/paper.pdf) · [III.61 · Description and files](preprints/III/61-Transfer/README.md)

Compares discrete powers and heat flow, then studies bounded multiplicity and purity ratios. The positive contraction is finite-dimensional. No continuum mass-gap claim is needed.

<a name="family-063"></a>

### [063 · Distillation as a bifiltration](families/063.md)

Varying the number of target Bell pairs and the permitted fidelity defines a bifiltration stable in trace distance. Its persistence separates a triangle of Bell pairs from two GHZ states in the specified example. Recovery of stabilizer factors has an exception if edges are discarded.

[Distillation fidelity as a bifiltration of quantum states](preprints/III/62-Gapped/paper.pdf) · [III.62 · Description and files](preprints/III/62-Gapped/README.md)

Uses distillation under operations preserving positivity of the partial transpose. The example, the recovery statement and the complexity reductions concern different parts of the construction.

[Back to subjects](#subjects)

## Navigation and evidence

[Published questions by family](families/Questions.md) · [Reverse index](families/README.md) · [Editorial data](families/catalogue.json) · [How to rebuild](REPRODUCE.md#result-families) · [Priority notes](CORRECTIONS.md)
