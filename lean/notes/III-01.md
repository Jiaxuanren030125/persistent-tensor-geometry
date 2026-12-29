# From whole-diagram homotopy interleavings to fundamental groups

> [Proof group III/01](../README.md) · [Statement index](../STATEMENTS.md) · [Replay instructions](../../REPRODUCE.md#lean-and-kernel-replay)

**The localization bridge is proved in Lean.** The proof applies to arbitrary morphisms of the Gabriel–Zisman localization of the entire diagram category. It recovers strict natural maps of groups and one transported conjugating element for each return. It also proves exact returns in the point-prefix situation of *Phases*. For the explicit quotient models on a preorder with a least element, `Coherent` characterizes IHC and `Compatible` characterizes HI. The conjugator correction gives HI at delay $2s$ whenever IHC is feasible at $s$ on those models. The argument uses the universal property of localization directly. It does not require a projective model structure, representatives of localized morphisms by single maps, or chosen return homotopies.

**There are explicit topological witnesses.** In [RealPhases.lean](../src/III/01/RealPhases.lean), `Phases.uniform_triple` constructs, for every integer $n\ge 2$, two real-indexed diagrams of path-connected unbased spaces. Their sets of feasible nonnegative real delays are

| Comparison | Category and equations | Feasible delays |
|---|---|---|
| [HC](../src/III/01/Comparison.lean) | Diagrams in the localization of individual spaces | $[1,\infty)$ |
| [IHC](../src/III/01/BridgeCore.lean) | Localization of whole diagrams | $[3-2/n,\infty)$ |
| [HI](../src/III/01/Replacements.lean) | Strict interleaving after zigzags of objectwise weak equivalences | $[3-2/n,\infty)$ |

For $n=3$, [`Phases.witness`](../src/III/01/RealPhases.lean) gives HC at 1 and both stronger comparisons exactly from $7/3$. In particular, delay 2 fails even in the middle category. [`Phases.no_factor`](../src/III/01/RealPhases.lean) rules out every nonnegative constant below 3 for this implication over all diagrams in the stated setting. Lean proves feasibility predicates with all real delays quantified, so the endpoints are attained. Reading off the infima gives the distance triples. These results use an explicit topological realization of the R2 groups. The finite CW version, integer version and general upper bound lie outside this verification.

## Precise comparison with R2

I checked [Phases, lines 109–116 and 149–150](../../preprints/II/01-Phases/paper.tex) and [Triple, lines 64–75, 284–287 and 359–399](../../preprints/II/02-Triple/paper.tex). The distinction between the two group conditions in *Triple* is essential.

Let $T$ be any monotone inflationary endomap of a preorder with least element $o$. Write $A,B$ for the chosen group diagrams and $\eta_i$ for transport from $i$ to $T^2i$. The notation $T^k$ means iteration, including when the delay is zero.

* [`Delay.Whole.coherent`](../src/III/01/Bridge.lean) gives strictly natural $F_i:A_i\to B_{Ti}$ and $G_i:B_i\to A_{Ti}$, together with $a\in A_{T^2o}$ and $b\in B_{T^2o}$. For **the same** $F,G,a,b$ at every grade, the return laws are

$$
  G_{Ti}F_i=\operatorname{Ad}_{a_i}\eta_i^A,
  \qquad F_{Ti}G_i=\operatorname{Ad}_{b_i}\eta_i^B,
  \qquad a_i=A(T^2(o\le i))a,
  \qquad b_i=B(T^2(o\le i))b.
$$

  It suffices to have chosen compatible points and path connectedness at the two values at $To$. Later values and intermediate objects in the localization may be disconnected.
* [`Delay.Whole.restrict`](../src/III/01/BridgeCore.lean) descends restriction to the full upper ray, including when the original index set has no first element. [`Whole.ray`](../src/III/01/Bridge.lean) gives exact returns for initial points at $o$, path connectedness at $To$ and simple connectedness at $T^2o$. The algebraic condition is just triviality of the two twice-shifted vertex groups. [`Whole.pointRay`](../src/III/01/Bridge.lean) derives this for the point interval of *Phases*. It takes actual initial points and subsingleton values on the interval. Transport provides inhabitants, so an empty value cannot be mistaken for a point.
* [`Delay.HI.compatible`](../src/III/01/Replacements.lean) also gives $F_{T^2o}(a)=b_{To}$ and $G_{T^2o}(b)=a_{To}$ at $T^3o$, for HI at the given delay. Here the input values at $o$ and $To$ must be path connected. [`cross_loop`](../src/III/01/StrictBridge.lean) proves cancellation of the actual endpoint paths using the two strict returns. [`Zig.groups`](../src/III/01/Replacements.lean) and `Compatible.congr` transport the conclusion across any finite zigzag of objectwise weak equivalences. The two additional element equalities at the original delay are not assumed in the IHC argument.
* [`Delay.Whole.double_compatible`](../src/III/01/DoubleBridge.lean) obtains the additional element equalities from IHC **at the doubled delay**. This is the algebraic correction in [Triple, lines 453–475](../../preprints/II/02-Triple/paper.tex). To spell out its mechanism, put $A_j=A(T^jo)$, use analogous subscripts for $B$, and write $a_j,b_j$ for the two transports from grade 2. Let $p_j=G_{j-1}(b_{j-1})$ and $q_j=F_{j-1}(a_{j-1})$. Both crossings are delayed one further step. The new elements are $a_4^{-1}p_4a_4$ and $b_4$. The two associations of $GFG$ give the same conjugation on the transported image at grade 4. Applying the same threefold identity starting at grade 3 to $F_2(a_2)$ gives commutation of $a_6,p_6$, and symmetrically of $b_6,q_6$. These two commutations give both element equalities. The proof propagates both corrected elements from grade 4 and uses no inverse time shift.

## How localization preserves a single conjugator

[BridgeCore.lean](../src/III/01/BridgeCore.lean) defines a weak homotopy equivalence by bijectivity on path components and on classes of based cubes relative to the entire boundary, in every positive dimension and at every point. The cube maps are actual postcomposition. The proof of `Weak.paths` checks the square with mathlib's equivalence between the one-cube group and the fundamental group. Bijection on vertex groups and reflection of connected components give bijections on all path hom-sets.

For a fixed group diagram $K$, test a groupoid diagram $X$ by the set


$$
  \{(p,\ell)\mid p\text{ is a compatible choice of points},
         \ \ell:K\longrightarrow\pi_1(X,p)\text{ is natural}\}/\sim .
$$


Two pairs are equivalent if a family of groupoid arrows, compatible with all structure maps, carries the first choice of points and the map $\ell$ to the second. Traversal order is multiplication in `Groupoid.vertexGroup`. A path $u:p\to q$ sends a loop $x$ to $u^{-1}xu$. [`Base.Track.propagate`](../src/III/01/BridgeCore.lean) and `determined` show that each initial arrow has exactly one compatible propagation.

On a diagram with no compatible point the test is empty. Objectwise equivalences of groupoids induce bijections of tests. Surjectivity lifts the initial point up to a path, propagates that path and inverts the resulting isomorphism of vertex-group diagrams. Injectivity lifts a witnessing path at the initial grade and uses its unique propagation. This gives [`test_inverts`](../src/III/01/BridgeCore.lean) on the entire category.

Mathlib's `Localization.Construction.lift` now acts on tests for every localized morphism. The lemma [`afterLoc`](../src/III/01/BridgeCore.lean) uses `natTransExtension` to commute this action with reindexing **and** precomposition of $\ell$. Applying a crossing to the identity test and aligning the output point yields a strict map of group diagrams. [`orbit_return`](../src/III/01/Bridge.lean) identifies the test of the composite of the chosen maps with the test of the structure arrow. Quotient equality supplies a single compatible loop family. Its inverse at the root gives exactly the conjugation convention above. Independently chosen paths at different grades would lose this step.

## Topological realizations and the finite groups

[ArraySpace.lean](../src/III/01/ArraySpace.lean) constructs $E(G)$ as a subspace of $\mathbb R^{(\mathbb N\times\mathbb N)\times\mathcal P(G)}$. Each slot encodes one weighted label by its weight against every subset, with at least one nonzero weight somewhere. Pushforward by an arbitrary function on labels evaluates on inverse images of subsets. It is continuous and strictly functorial. This includes the noninjective maps that kill marks.

For slot $(m,n)$ at time $t\in[0,1]$, set $w=t(m+1)$. Interpolation uses weights $\max(1-w,0)$ on the old slot and $\max(w-1,0)$ on a copy of the new slot indexed by the unpairing of $n$. The two weights never overlap positively. At each positive time large $m$ supplies a nonzero new slot. The construction contracts the total space and interpolates equivariant maps. Left translation acts freely with disjoint translates of a neighborhood detected by one nonzero singleton coordinate. The quotient is a covering. [ArrayPi.lean](../src/III/01/ArrayPi.lean) proves naturality by mapping a lifted loop and comparing endpoints. Mathlib's opposite group in the covering calculation cancels its reversed endomorphism multiplication. The resulting [natural isomorphism](../src/III/01/ArrayPi.lean) identifies the based group diagram of the quotient functor $B$ with the original group diagram.

[ModelCriterion.lean](../src/III/01/ModelCriterion.lean) proves $\operatorname{IHC}_T(BA,BD)\iff\operatorname{Coherent}_T(A,D)$ for any two small group diagrams on a rooted preorder. For sufficiency the propagated elements make the equivariant interpolation natural. The cylinder projections are objectwise weak equivalences by an explicit relative cube homotopy. This gives equality inside the localization of whole diagrams.


### Strictification and the factor two for these models

[Tagged.hi_iff](../src/III/01/StrictModel.lean) proves $\operatorname{HI}_T(BA,BD)\iff\operatorname{Compatible}_T(A,D)$ on the same rooted preorders. The construction keeps one label at every grade and adds a second when $To\le i$. At grade $i$ take the quotient of weighted arrays labelled by $A_i\times L_i$ by left translation on the group coordinate. Crossings flip the label. When the second group diagram is $D$, the forward crossing sends

$$
  (x,l)\longmapsto (F_i(x)w_i(l),1-l),
  \qquad w_i(0)=1,\quad w_i(1)=D(T(To\le i))b .
$$

For the reverse direction exchange the roles of the groups and use $a$. When label 1 exists, naturality and the grade-three element identities give the required endpoint correction. On either label the composite differs from the structure map by a **single left translation on all slots**. Thus the maps on quotients have strict returns. This verifies the correction directly with the traversal-order convention.

The inclusion using label 0 is natural. Write $i$ for this inclusion and $r$ for the retraction forgetting labels. Two interpolation homotopies start at the identity and $ir$, coincide at the end, and agree on the image of $i$ at each time. Those homotopies can move basepoints. [Collar.relative](../src/III/01/Collar.lean) fits a copy of the original cube into the middle third in each coordinate, maps the surrounding collar to faces and slows time to zero at the outer boundary. At time one, the two compressed maps coincide because either full time elapsed or the input reached the boundary. This yields relative homotopies in every positive dimension, proving [the inclusion is a weak equivalence](../src/III/01/TagSpace.lean). Combining the strictification and the corrected conjugators gives [`Tagged.double_hi`](../src/III/01/StrictModel.lean)

$$
  \operatorname{IHC}_T(BA,BD)\ \Longrightarrow\ \operatorname{HI}_{T^2}(BA,BD).
$$

This is a theorem about actual space diagrams with these models. In additive time the new delay is $2s$.

### Connection with R2

[PhasesBridge.lean](../src/III/01/PhasesBridge.lean) independently exposes the exact interface for other realizations. Each diagram needs path connectedness on $[-8,-5)$ and a natural isomorphism from its based group diagram on $[-8,\infty)$ to the R2 fibres. When $s<3-\mathrm{gap}$, the two root returns are still before zero. At earlier grades the source groups are trivial, so the strict comparison extends by the unique homomorphisms to all real times. The input spaces before $-8$ are unrestricted. [`Phases.lower`](../src/III/01/PhasesBridge.lean) then invokes [R2's `group_triple`](../src/II/PhaseMarks.lean). [`Phases.realizes`](../src/III/01/RealPhases.lean) discharges both individual model conditions for the explicit spaces.

For HC below 1, [`ArrayModel.kills`](../src/III/01/PointTest.lean) shows that a model map factoring in the localization through the model of the trivial group must kill every group element. At time zero the opposite target is trivial while the return preserves a nonzero quotient coordinate. At and above 1, R2's strictly natural maps with individually conjugate returns give HC by free homotopies. At the larger threshold, exact R2 returns give strict space maps by functoriality. [`HI.whole`](../src/III/01/Comparison.lean) handles the other direction for arbitrary weak replacements.

## Scope and remaining topology

The real-parameter witnesses have no outstanding topological assumptions. For the general forward implications the precise connectivity assumptions appear above. The following claims require further work.

1. **The original finite realizations.** [Phases at line 140](../../preprints/II/01-Phases/paper.tex) and [Triple at line 273](../../preprints/II/02-Triple/paper.tex) prescribe nerves, point and empty stages, and increasing skeleta. The present examples apply the array quotient to the R2 *Phases* group diagram at every grade, using the model of a trivial group on inactive grades. This gives connected examples everywhere. To certify the prescribed nerve examples, identify their based groups and structure maps naturally, handle the prism homotopies and their skeletal dimensions, and check the transitions at the point and empty stages. Finite filtrations by inclusions, the Rips constructions and the separate interval schedule in *Triple* remain outside this verification.
2. **All homotopy one-types.** The necessity proof allows higher homotopy. To obtain the converse for every diagram of one-types one still needs a natural zigzag of objectwise weak equivalences to the chosen model, including a treatment of higher homotopy groups. The contractible covering and the degree-one identification are proved here. A Lean classification of all one-types is not asserted. Once two such zigzags are supplied on the rooted index, one can transport the compatible data by `Zig.groups` and `Compatible.congr`, apply `Tagged.hi_of_compatible`, and concatenate zigzags. This last reduction is described here as a proof route. The comparison of an arbitrary one-type with the explicit model is the missing input. The nerve-based strictification in the manuscript is a separate construction.
3. **Other comparisons.** No general upper rectification theorem, integer sampling theorem, or equality between competing ambient categories of spaces is used. The proofs use mathlib `TopCat`, its actual morphisms and the stated localizations. The failure of a general factor-two implication from HC to IHC in this setting merits external review of the conventions. The factor two proved above starts at IHC and uses specified models. This is an internal formal result and makes no priority claim.

## Replaying this group

From the [Lean directory](../README.md), after the [initial setup](../../REPRODUCE.md#lean-and-kernel-replay), run

~~~sh
python -B replay.py III/01
~~~

This command runs the full dependency order for this group in a fresh build directory. It uses the pinned Lean and mathlib versions with the imports described in the [formalization guide](../SCOPES.md). Kernel replay checks the local declarations against these imports. The group has 17 source files, including any shared local dependencies.
