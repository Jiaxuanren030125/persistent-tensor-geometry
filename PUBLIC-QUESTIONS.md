# Public questions and priority

The [question index](families/Questions.md) connects each record to one primary [result family](FAMILIES.md), including shared constructions, restricted cases and corrections of priority.

The collection contains candidate arguments and counterexamples. **No first solution has been certified by external peer review in this project.** Work recorded as prior is excluded. A question that appeared in print may already have been answered elsewhere. We report what the sources and the presented proofs support.

## How the count is organized

| Editorial category | Entries | What is being counted |
|---|---:|---|
| Conjecture | 8 | A proposed response to a named conjecture or a clearly specified remaining case. Some are negative. |
| Question | 21 | A proposed answer to the particular formulation cited, including computational questions. |
| Scoped | 9 | A sufficient condition, one clause, a stated input restriction or a part of a larger programme. |
| Example | 2 | A numerical or distinguishing example asked for in a public source. |
| Corollary | 1 | A second numbered conjecture handled directly by the same construction. |
| Prior | 2 | Previously answered questions retained to correct attribution. |

There are **43 records**. Eight conjecture records and 21 question records make **29 primary candidate responses**, including problems outside TDA. This is an editorial filing count. It does not certify that 29 problems were open on the date of the draft, that the arguments are all correct, or that their authorship or priority has been settled. The boundary of a question is the precise statement in its row. Nine limited responses, two test cases and one immediate corollary remain separate. The two exclusions do not exhaust the earlier work that may exist.

Volume I retains 14 source prompts. Volume II groups 11 topics. Volume III adds 10 topics on persistence or its applications and eight from neighboring areas. The adjacent results on broadcasting, combinatorics, logic and distance covariance should never be reported as eight new theorems of topology. The articles in the series also contain [other results](CONTRIBUTIONS.md). No addition of those two inventories gives a defensible total of solved problems.

## Suggested first audits

1. Read [the original cubic conjecture](https://arxiv.org/pdf/2208.00300v3#page=24) and [III.01](preprints/III/01-Cubic/paper.pdf). Count before cancelling any signs. Check the finite-grid diagonal quotient, the minimality step, the binary plane and the extremizing lists.
2. Compare [the question following Lemma 4.6](https://arxiv.org/pdf/2208.00300v3#page=16) with [III.04](preprints/III/04-Hooks/paper.pdf). The statement about hooks descending to rectangles goes in the other direction from the printed lemma. See the [formal scope](lean/SCOPES.md).
3. Read [Conjecture 9.2](https://msp.org/agt/2018/18-6/agt-v18-n6-p01-s.pdf#page=68) alongside [III.05](preprints/III/05-Convex/paper.pdf). Distinguish Euclidean convexity from a fixed set of facet normals, and closed support from a finite presentation.
4. In [III.02](preprints/III/02-Simplices/paper.pdf), independently check the expected number of nonzero projected kernel vectors. The proof needs only positive probability for a given pair of prefixes. It never assumes independence of the different prefix events.

## Volume I

### I.C1 · Bjerkevik, Conjecture 4.20

**Prior** · [Problem source](https://arxiv.org/pdf/2305.15550v3#page=22) · [I.02](preprints/I/02-Pruning/paper.pdf) · [I.S06](preprints/I/S06-PruningGrowth/paper.pdf)

Both comparisons fail. One family of two-bar examples has a Lean proof here.

[Pineda Montoya](https://doi.org/10.5281/zenodo.25142226) already covers both directions. The proposed quantitative refinement for arbitrary maps requires separate assessment.

### I.C2 · Chindris, Kang and Kline, Conjecture 12

**Prior** · [Problem source](https://arxiv.org/pdf/2510.22116v1#page=12) · [I.03](preprints/I/03-GridRanks/paper.pdf)

A linearized finite-set diagram admits multirank collisions over every field.

[ShaoweiWangGZHU and Boundless Research](https://doi.org/10.5281/zenodo.25704022) have an earlier answer. The ladder and grid classification are separate.

### I.C3 · Blanchette, Brüstle and Hanson, Conjecture 7.11

**Conjecture** · [Problem source](https://arxiv.org/pdf/2112.07632v3#page=22) · [I.03](preprints/I/03-GridRanks/paper.pdf)

A negative answer with a classification by the number of nontrivial chain factors for the two stated interpretations.

Equivalence concerns kernels on a split Grothendieck group. It does not imply that generalized rank classifies all diagrams.

### I.C4 · Petit, Conjecture 4.15

**Conjecture** · [Problem source](https://www.fpetit.org/HDR.pdf#page=64) · [I.10](preprints/I/10-Projections/paper.pdf)

Two circle-supported objects have isomorphic pushforwards separately for every continuous real function and ambient convolution distance twice the radius.

Includes the related [Berkouk–Petit Question 6.18](https://aif.centre-mersenne.org/item/10.5802/aif.3752.pdf#page=53). The isomorphisms are chosen separately.

### I.C5 · Chung et al., Gaussian curves

**Conjecture** · [Problem source](https://arxiv.org/pdf/2205.11353v1#page=18) · [I.13](preprints/I/13-Gaussian/paper.pdf)

Injectivity for finite endpoints with a common fixed positive bandwidth and the stated positive weights.

Classical identifiability provides another route. Whole-diagram normalization can destroy separation.

### I.C6 · Takiwaki, Conjecture 5.4

**Conjecture** · [Problem source](https://arxiv.org/pdf/2506.12046v1#page=29) · [I.11](preprints/I/11-ZeroDistance/paper.pdf)

Continuum many nonisomorphic locally finite constructible objects with free integral stalks can lie at zero distance.

The jumps escape to infinity. No failure of the compact-support theorem is claimed.

### I.C7 · Takiwaki, Conjecture 5.6

**Corollary** · [Problem source](https://arxiv.org/pdf/2506.12046v1#page=30) · [I.11](preprints/I/11-ZeroDistance/paper.pdf)

Pulling the preceding family to a cylinder gives a negative answer in the second stated category.

Uses I.C6 directly. This is a second numbered prompt and one shared construction.

### I.Q1 · Bjerkevik, Botnan and Kerber, final approximation question

**Question** · [Problem source](https://arxiv.org/pdf/1811.09165v2#page=24) · [I.01](preprints/I/01-Hardness/paper.pdf)

Any fixed constant factor is hard for the stated general graded-matrix inputs.

The earlier factor-three gap is a precedent. The bit reduction and the input [promise theorem](https://arxiv.org/pdf/1904.03214#page=9) have separate proof obligations.

### I.Q2 · Bjerkevik, pruning distance computation

**Question** · [Problem source](https://arxiv.org/pdf/2305.15550v3#page=23) · [I.S07](preprints/I/S07-PruningComplexity/paper.pdf)

Fixed-threshold decision is NP-complete and arbitrary fixed-factor approximation is hard on explicit rational grids over a fixed finite field.

Computing one pruning at one scale is a different problem with earlier algorithms.

### I.Q3 · Guillermou and Viterbo, Question B.9

**Question** · [Problem source](https://arxiv.org/pdf/2203.12977v2#page=47) · [I.11](preprints/I/11-ZeroDistance/paper.pdf)

The extension to integral coefficients fails in the indicated limit category.

The ambient base is compact here but the limits may have accumulating jumps. This is related to I.C6 and I.C7.

### I.Q4 · Cai, Kim, Mémoli and Wang, Question 4

**Question** · [Problem source](https://arxiv.org/pdf/2003.04523v2#page=32) · [I.S08](preprints/I/S08-Staircodes/paper.pdf)

Two four-point witnesses exclude both proposed comparison constants for the elder-rule staircode.

One direction already has close precedent in the authors’ Example 3.6. The responses are grouped.

### I.Q5 · Beers et al., Section 9, Question 2

**Question** · [Problem source](https://arxiv.org/pdf/2411.08201v1#page=28) · [I.S09](preprints/I/S09-SevenPoints/paper.pdf)

A planar seven-point open family shows global rigidity need not be necessary for identifiability from the Rips barcode.

Fixed cardinality and ambient dimension. Any minimality assertion uses the generic open-set convention.

### I.Q6 · Beers et al., Section 9, Question 4

**Question** · [Problem source](https://arxiv.org/pdf/2411.08201v1#page=28) · [I.S10](preprints/I/S10-Circumspheres/paper.pdf)

The same hypergraph has different global rigidity behavior on two nonempty open sets.

Uses the allowed hyperedge sizes and distinguishes local from global rigidity.

### I.Q7 · Breitung, Gervens and Pörzgen, Section 8

**Question** · [Problem source](https://arxiv.org/pdf/2610.16926v1#page=16) · [I.14](preprints/I/14-Transport/paper.pdf)

Every fixed rational finite order at least one admits constant-factor hardness for the stated unregularized Gromov–Wasserstein inputs.

Uses a [family 102 input](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/102.md). Euclidean dimension may grow. No tree or fixed-dimensional claim.

## Volume II

### II.A1 · Lanari and Scoccola, Section 3.2 and Remark 3.13

**Question** · [Problem source](https://arxiv.org/pdf/2010.05378v3#page=12) · [II.01](preprints/II/01-Phases/paper.pdf) · [II.02](preprints/II/02-Triple/paper.pdf) · [II.23](preprints/II/23-Cochains/paper.pdf) · [III.09](preprints/III/09-Middle/paper.pdf)

Both adjacent inequalities can be strict. The proposed sharp factor is three, including from the middle to the strong distance for real-indexed spaces.

The [public proof notes](https://github.com/LuisScoccola/autoformalization-lean/blob/2b63b0c453e77f4724fd73c2c0143ed3de080fff/P2010_05378/README.md) already discuss a defect in the published argument. The new middle comparison is a strengthening, not another prompt.

### II.A2 · Lesnick, Conjectures 5.7 and 5.9, positive degrees

**Conjecture** · [Problem source](https://arxiv.org/pdf/1106.5305v4#page=21) · [II.03](preprints/II/03-Universality/paper.pdf) · [II.04](preprints/II/04-Windows/paper.pdf)

With at least two parameters and positive homological degree, the proposed classification on realizable endpoints singles out prime fields under the stated extended-pseudometric convention.

The degree-zero answer by Kaiwen Jin is [already recorded at AIM 494](https://github.com/MColbrook/AIM/blob/29860350ae22fb3bd104cc0ba0c1051a9219b537/problems/494-interleaving-distance-universality.md). This project does not claim that resolution.

### II.A3 · Lesnick, Section 7, Question 2

**Question** · [Problem source](https://arxiv.org/pdf/1106.5305v4#page=33) · [II.05](preprints/II/05-RipsLifts/paper.pdf)

Ordinary degree zero gives a negative answer. Positive-degree finite graded barcode lists admit simultaneous isometric metric realization under the paper’s conventions.

Nonempty finite metric spaces with Rips threshold twice the scale. Earlier results address several restricted cases. No fixed Euclidean dimension is asserted.

### II.A4 · Bjerkevik and Botnan, Section 5

**Scoped** · [Problem source](https://arxiv.org/pdf/2403.07200#page=34) · [II.15](preprints/II/15-PresentationPaths/paper.pdf)

Hardness of any fixed-factor approximation for the specified finite rational orders, and certificates or attainment in particular first-order cases.

General higher-order module attainment, NP membership and constant-factor approximation for all merge trees remain outside the claims.

### II.A5 · Fairfax-Ball, a five-stage example

**Example** · [Problem source](https://github.com/jfairfaxball-348/Homology-Homotopy-and-Applications/blob/f35677b710df2de38b2ef237b40ca4ad7ff7298b/paper/C4_MANUSCRIPT.md) · [II.23](preprints/II/23-Cochains/paper.pdf)

A subdivided time grid supplies the upper bound giving the exact value five fourths.

The example, separation certificate and lower bound are prior work by Fairfax-Ball.

### II.A6 · Beers et al., Section 9, Question 1

**Scoped** · [Problem source](https://arxiv.org/pdf/2411.08201v1#page=28) · [II.25](preprints/II/25-InversePersistence/paper.pdf)

Explicit sufficient conditions for rigid critical graphs in each Euclidean dimension at least two, including a criterion readable from events.

The question asks for sufficient conditions. Earlier planar examples exist. No classification is claimed.

### II.B1 · Majhi, Vitter and Wenk on line metrics

**Question** · [Problem source](https://arxiv.org/pdf/1912.13008v3#page=36) · [II.27](preprints/II/27-Graphs/paper.pdf) · [II.31](preprints/II/31-Line/paper.pdf)

Proposed exact polynomial-time method for ordinary Gromov–Hausdorff distance of finite rational line sets with many-to-many correspondences.

The degree of the polynomial can be very large. The earlier rigidity estimate concerns a particular surrogate.

### II.B2 · Majhi, revised Section 6

**Question** · [Problem source](https://arxiv.org/pdf/2606.17051v2#page=16) · [II.28](preprints/II/28-LowDimension/paper.pdf)

A deterministic constant-factor planar bijection approximation under maximum additive distortion, with factor 48 in this volume.

The earlier planar bijection claim was withdrawn. The asserted factor 28 from a later internal note is excluded.

### II.B3 · Breitung, Gervens and Pörzgen on bijections

**Question** · [Problem source](https://arxiv.org/pdf/2610.16926v1#page=16) · [II.27](preprints/II/27-Graphs/paper.pdf) · [II.31](preprints/II/31-Line/paper.pdf)

Threshold hardness and NP membership for distinct integer line sets and unweighted caterpillar trees with every vertex included.

One reduction family. This concerns bijections, whereas II.B1 permits general correspondences. No time lower bound based on ETH is claimed.

### II.C1 · Grosu, Person and Szabó, Section 6.3

**Question** · [Problem source](https://arxiv.org/pdf/1306.2197#page=16) · [II.26](preprints/II/26-Inclusion/paper.pdf)

A leading threshold, covering-time statement and Poisson window for the stated random higher-inclusion model at fixed sizes r greater than s.

[Vojnović and Wang, Theorem 5.2](https://arxiv.org/pdf/2610.34443v1#page=23) already give the leading real-rank threshold for s equal to one. The arithmetic extensions require separate review.

### II.C2 · Plaza and Xiang, Section 4, second question

**Question** · [Problem source](https://arxiv.org/pdf/1612.08124#page=16) · [II.26](preprints/II/26-Inclusion/paper.pdf)

Proposed full cross-characteristic subspace result and equality classification.

The set version and positive support questions have earlier resolutions. The claim here concerns finite vector spaces.

## Volume III · Persistence and applications

### III.T1 · Botnan, Oppermann, Oudot and Scoccola, Conjecture 5.30

**Conjecture** · [Problem source](https://arxiv.org/pdf/2208.00300v3#page=24) · [III.01](preprints/III/01-Cubic/paper.pdf)

The full planar rank-exact Betti table has cubic size. At fixed ordinary size the leading maximum is one twenty-fourth over the binary field and one twelfth over every larger field.

The distinction from the signed Euler bound is explicit in [Bauer, Brüstle and Scoccola](https://arxiv.org/pdf/2604.07022v2#page=20). The exact extremum and full argument are manuscript claims.

### III.T2 · Clause et al., Section 6 of the earlier manuscript

**Question** · [Problem source](https://arxiv.org/pdf/2303.08270#page=15) · [III.02](preprints/III/02-Simplices/paper.pdf)

Simplex-wise bifiltrations can require cubic support for the minimal signed rectangle list. The argument controls the actual number of simplices.

The [later manuscript](https://sci.utah.edu/~beiwang/publications/DCG_Meta_Diagrams_BeiWang_2025.pdf#page=4) corrects the old runtime to quartic. [Morozov and Patel](https://arxiv.org/pdf/2112.03980v2#page=1) also mention cubic inversion output. No priority for that exponent is asserted.

### III.T3 · Oudot and Scoccola, Section 9

**Question** · [Problem source](https://arxiv.org/pdf/2112.11901v4#page=22) · [III.03](preprints/III/03-Signed/paper.pdf)

No uniform constant controls signed Betti bottleneck cost by matching distance. In dimension at least two the optimal factor for crossed lists of length K is 2K for general inputs and 2K minus 1 for free inputs.

Their negative statement goes the other way. This does not challenge their stability bound by interleaving.

### III.T4 · Botnan et al., after Lemma 4.6

**Question** · [Problem source](https://arxiv.org/pdf/2208.00300v3#page=16) · [III.04](preprints/III/04-Hooks/paper.pdf)

Interleavings of finite-diagonal hook sums descend at the same delay to the corresponding rectangle sums. This implication has a dedicated Lean proof.

[Scoccola’s public source](https://github.com/LuisScoccola/autoformalization-lean/blob/db7006a4903c311c984f782581dbf8a2a54bc9fa/P2208_00300/HookDistance.lean#L1073-L1082) already gives a counterexample to the printed direction. The reverse implication and the sharp replacements have different proofs.

### III.T5 · Botnan and Lesnick, Conjecture 9.2

**Conjecture** · [Problem source](https://msp.org/agt/2018/18-6/agt-v18-n6-p01-s.pdf#page=68) · [III.05](preprints/III/05-Convex/paper.pdf)

No dimension-only bottleneck factor exists even for finite sums of compact Euclidean convex supports in the plane over every field.

The number of directions grows. No claim of finite axis-aligned presentation. The realization uses Ren’s [earlier matrix theorem](https://github.com/Jiaxuanren030125/no-uniform-weakening-lean/tree/1e698aad2cc4253c87d641ed9b58f96c757203c2).

### III.T6 · Kerber, Lesnick and Oudot, higher dimensions

**Conjecture** · [Problem source](https://drops.dagstuhl.de/storage/00lipics/lipics-vol129-socg2019/LIPIcs.SoCG.2019.46/LIPIcs.SoCG.2019.46.pdf#page=14) · [III.07](preprints/III/07-Slices/paper.pdf)

Quadratically many hyperplanes suffice to encode exact matching distance at fixed dimension. The decision and optimization dimensions are 2d minus 2 and 2d minus 1.

Includes the [Bjerkevik–Kerber formulation](https://jocg.org/index.php/jocg/article/download/3341/3409#page=31). Counting walls alone does not establish the sharper algorithmic time bound.

### III.T7 · Bapat et al., final question

**Question** · [Problem source](https://arxiv.org/pdf/2210.12868v3#page=29) · [III.07](preprints/III/07-Slices/paper.pdf)

The matching supremum is attained by a genuine strictly positive line under the paper’s finite-critical-value hypothesis in higher dimension.

Property (P) includes the required lower-tail behavior. This fails without suitable tails.

### III.T8 · Dey and Xin, scaled bands

**Scoped** · [Problem source](https://arxiv.org/pdf/2108.07429v1#page=14) · [III.08](preprints/III/08-Bands/paper.pdf)

Exact finite-band bottleneck evaluation under the stated interval-decomposition hypothesis. Full joins give an isometry on the bands.

The ordinary interleaving version has different complexity. The input anchors, corrected scaling and actual interval promise matter.

### III.T9 · Hamilton and Leditzky, after equation (4.38)

**Example** · [Problem source](https://arxiv.org/pdf/2307.07492v2#page=17) · [III.62](preprints/III/62-Gapped/paper.pdf)

A persistence complex distinguishes the specified triangle of Bell pairs and two GHZ states even though all whole-party marginal spectra agree.

The motivating paper suggests a distinguishing observable. The contribution is construction of the indicated filtration with the stated normalization.

### III.T10 · Corbet, seminar question on shift-dimension

**Scoped** · [Problem source](https://psht-seminar.github.io/program.html) · [III.50](preprints/III/50-Pinned/paper.pdf)

For planar sums of finitely generated upset modules, optimizing separately loses a sharp factor two along one axis and at most six for a positive shift.

An explicitly restricted comparison. Arbitrary intervals with deaths can have unbounded loss.

## Volume III · Neighboring subjects

### III.N1 · First and Kaufman, Questions 8.1, 8.2 and 8.4

**Question** · [Problem source](https://arxiv.org/pdf/2208.01776v3#page=30) · [III.28](preprints/III/28-Coherence/paper.pdf)

The unrestricted assertions have obstructions. Controlled weights lead to a separate positive logarithmic bound.

One family of quotient-sheaf problems. A counterexample for unrestricted weights is not a disproof of all partite variants.

### III.N2 · Dawar and Holm, Section 6

**Scoped** · [Problem source](https://doi.org/10.3233/FI-2017-1471) · [III.27](preprints/III/27-Logic/paper.pdf)

Strict refinement by the invertible-map game at the same legal parameters and a complexity classification for the specified rank game.

No unconditional exclusion of polynomial time and no resolution of the stronger extra-variable simulation.

### III.N3 · Zhong and Zhang, Problem 1

**Question** · [Problem source](https://arxiv.org/pdf/2401.03906v1#page=22) · [III.54](preprints/III/54-Deletions/paper.pdf) · [III.55](preprints/III/55-Peaks/paper.pdf)

A common sublinear exponent works for both ordinary and principal ordered binary array decks in every fixed dimension.

Two proof routes to one problem. Problem 2 has an earlier answer in the [journal version](https://doi.org/10.1016/j.jcta.2024.105966) crediting Carla Groenland.

### III.N4 · Booms-Peot, Erman and Yang, Question 5.3

**Scoped** · [Problem source](https://arxiv.org/pdf/2007.13914v3#page=17) · [III.53](preprints/III/53-Threshold/paper.pdf)

The deterministic density threshold for two-torsion in the stated flag setting is 30 divided by 11.

The probabilistic clause and the full additional threshold questions remain distinct.

### III.N5 · Newman and Rabinovich, binary volume and girth

**Scoped** · [Problem source](https://cs.haifa.ac.il/~ilan/online-papers/SODA2012.pdf#page=16) · [III.53](preprints/III/53-Threshold/paper.pdf)

Matching order for binary hypercut distortion and a sharp range of the binary two-dimensional girth problem.

The smaller distortion exponent was an informal proposal. [Dotterrer, Guth and Kahle](https://arxiv.org/pdf/1509.03871v2#page=2) formulate the related inverse extremal problem. Not all densities are covered.

### III.N6 · Janson, distance covariance, Section 10

**Scoped** · [Problem source](https://alea.math.cnrs.fr/articles/v18/18-50.pdf#page=30) · [III.57](preprints/III/57-Energy/paper.pdf) · [III.58](preprints/III/58-RadonDistance/paper.pdf)

Sharp tail criteria, empirical consistency, comparisons of integrability domains and a negative-infinity example respond to several numbered problems.

Seven items are grouped into one programme. The hypotheses on the exponent, marginal tails and ambient metric space differ. See the detailed audit.

### III.N7 · Long, heterogeneous broadcasting

**Question** · [Problem source](https://github.com/long-mathematics/openai-math-extensions/blob/2d01d694ca241523b8563eadbb46dae9d076c5d6/output/pdf/heterogeneous-potts-capacity.pdf) · [III.56](preprints/III/56-Channels/paper.pdf)

Positive weighted capacity suffices for the stated four-state ferromagnetic reconstruction problem on locally finite trees without a uniform contraction assumption.

The converse direction is the contribution. Weighted necessity and special cases are in the cited preprint.

### III.N8 · Lu, Bernoulli strong restricted isometry

**Scoped** · [Problem source](https://arxiv.org/pdf/1702.01096v2#page=16) · [III.23](preprints/III/23-FixedSigns/paper.pdf)

The supremal fixed erasure fraction is one half at sparsity at least two, allowing constants depending on the fraction.

No uniform lower constant approaching the endpoint and no claim about the optimal row-count dependence.

## Additional exclusions and cross-references

* The [published remarks on stable barcode distances](https://arxiv.org/pdf/2601.16947v1#page=1) motivate III.06, III.11 and III.12. The computational model and separation property must be fixed before one can count a solved problem. They are not a new numbered entry.
* The compactness examples in I and III.10 address the same early formulation. This is one developing correction, not two independent conjectures.
* The [energy and fractional transport question](https://jmlr.org/papers/volume25/22-1338/22-1338.pdf#page=14) has an earlier [answer by Rosenzweig, Slepčev and Wang](https://arxiv.org/pdf/2608.01182v1#page=67). It is excluded.
* The assignment of rank tables to algebraic sets, the decision problems on free modules and rectangles, and the stabilized inverse estimate are mathematical contributions in their own right. They are not counted as named conjecture solutions solely because no earlier matching theorem was located.
* The [public record for AIM 494](https://github.com/MColbrook/AIM/blob/main/problems/494-interleaving-distance-universality.md) does not certify the positive-degree extension in II.A2. The [public code for the homotopy comparison](https://github.com/LuisScoccola/autoformalization-lean/tree/main/P2010_05378) does not certify the entire strengthened statement here.

The [machine-readable version](evidence/public-questions.json) records the actual source locations. See also the [review guide](REVIEW.md) and [source notes](supplements/README.md).
