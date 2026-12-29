"""Run with python -B check.py from this directory. No dependencies or network."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt
from random import Random
import json

from tree_match import (rooted, metric, distortion, try_delay, approximate_tree_bijection,
                        significant, safe_levels)
from spine_match import (actual, approximation, threshold, gh_threshold, gh_approximation,
                         caterpillar_types, line_types, relation_cost)
from profiles import equivalent, ray, threshold_count
from tree_threshold import tree_threshold
from graph_threshold import graph_threshold

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def graph(n, edges):
    g = [[] for _ in range(n)]
    for u, v in edges:
        g[u].append(v)
        g[v].append(u)
    return g


def trees(n):
    # Attach one new leaf in every way, identifying graphs by all rooted signatures.
    def canonical(g):
        def name(u, p):
            return tuple(sorted(name(v, u) for v in g[u] if v != p))
        return min(name(u, -1) for u in range(len(g)))
    layer = [[[]]]
    for i in range(1, n):
        reps = {}
        for g in layer:
            for u in range(i):
                h = [a[:] for a in g] + [[u]]
                h[u].append(i)
                reps[canonical(h)] = h
        layer = list(reps.values())
    return layer


def verify_trees():
    pairs = runs = 0
    worst = Fraction(0)
    for n, expected in enumerate([1, 1, 1, 2, 3, 6, 11], 1):
        family = trees(n)
        assert len(family) == expected
        for g, h in combinations_with_replacement(family, 2):
            pairs += 1
            a, b = metric(g), metric(h)
            opt, match = min((max((abs(a[i][j] - b[p[i]][p[j]]) for i in range(n)
                                   for j in range(i)), default=0), p)
                             for p in permutations(range(n)))
            got, perm, D = approximate_tree_bijection(g, h)
            assert opt <= got == distortion(a, b, perm)
            assert D <= opt
            if opt == 0:
                assert D == got == 0
            else:
                worst = max(worst, Fraction(got, opt))
                assert got <= 8 * (isqrt(3 * n * opt - 1) + 1 + opt)
            x = rooted(g, 0)
            for root in range(n):
                y = rooted(h, root)
                for t in range(n + 1):
                    D = max(1, opt)
                    assert len(significant(y, t)) * (t + 1) <= n
                    candidate, cap = try_delay(x, y, D, t)
                    if root == match[0]:
                        assert candidate is not None
                    if candidate is not None:
                        assert distortion(a, b, candidate) <= cap
                    runs += 1
    # A labelled near-isometry on two longer trees with nontrivial safe cuts.
    path = [(i, i+1) for i in range(349)]
    extra = [(80, 350), (220, 390)] + [(i, i+1) for i in range(350, 389)]
    n = 391
    G, H = graph(n, path+extra), graph(n, path+extra[:1]+[(221, 390)]+extra[2:])
    a, b = metric(G), metric(H)
    assert distortion(a, b, range(n)) == 1
    x, y = rooted(G, 0), rooted(H, 0)
    t = isqrt(3*n - 1) + 1
    cuts, gap = safe_levels(x, y, 1, t)
    p, cap = try_delay(x, y, 1, t)
    assert p is not None and distortion(a, b, p) <= cap < n-1
    return dict(unlabelled_pairs=pairs, root_trim_runs=runs, max_small_ratio=str(worst),
                long_case=dict(n=n, cuts=len(cuts), gap=gap, certificate=cap,
                               output=distortion(a, b, p)))


def verify_tree_threshold():
    cases = queries = 0
    rng = Random(90411)
    def connected(g):
        seen,todo = {0},[0]
        for i in todo:
            for j in g[i]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return len(seen) == len(g)
    for n in range(1,7):
        family = trees(n)
        if n <= 4:
            tests = [(g,h) for h in all_graphs(n) if connected(h) for g in family]
        else:
            tests = []
            for _ in range(28):
                g = rng.choice(family)
                h = [row[:] for row in rng.choice(family)]
                for i,j in combinations(range(n),2):
                    if i not in h[j] and rng.randrange(5)==0:
                        h[i].append(j)
                        h[j].append(i)
                tests.append((g,h))
        for g,h in tests:
            x,y = metric(g),metric(h)
            opt = min(distortion(x,y,p) for p in permutations(range(n)))
            for d in sorted({opt, max(0,opt-1)}):
                p = tree_threshold(g,h,d)
                assert (p is not None) == (d >= opt)
                if p is not None:
                    assert distortion(x,y,p) <= d
                queries += 1
            cases += 1
    return dict(pairs=cases, thresholds=queries)


def verify_graph_threshold():
    pairs = queries = 0
    rng = Random(92319)
    def grow(n):
        edges = [(i,rng.randrange(i)) for i in range(1,n)]
        edges += [(i,j) for i in range(n) for j in range(i)
                  if (i,j) not in edges and rng.randrange(5)==0]
        return graph(n,edges)
    for n in range(1,7):
        def connected(h):
            q = [0]
            for v in q:
                q.extend(w for w in h[v] if w not in q)
            return len(q)==n
        if n<=4:
            family=[h for h in all_graphs(n) if connected(h)]
            trials=product(family,repeat=2)
        else:
            trials=[(grow(n),grow(n)) for _ in range(50)]
        for g,h in trials:
            x,y = metric(g),metric(h)
            opt = min(distortion(x,y,p) for p in permutations(range(n)))
            for d in sorted({opt,max(0,opt-1)}):
                p=graph_threshold(g,h,d)
                assert (p is not None) == (opt<=d)
                if p is not None:
                    assert distortion(x,y,p)<=d
                queries+=1
            pairs+=1
    return dict(ordered_pairs=pairs,thresholds=queries)


def check_matching(X, Y):
    best = min(actual(X, Y, p) for p in permutations(range(len(X))))
    assert threshold(X, Y, best) is not None
    if best:
        assert threshold(X, Y, best-1) is None
    return best


def brute_gh(X, Y):
    # All bipartite relations. Pairs including repeated endpoints are essential.
    edges = list(product(range(len(X)), range(len(Y))))
    best = max(max(X)-min(X), max(Y)-min(Y))
    for flags in product([False, True], repeat=len(edges)):
        r = [e for e, keep in zip(edges, flags) if keep]
        if len({i for i, j in r}) < len(X) or len({j for i, j in r}) < len(Y):
            continue
        best = min(best, relation_cost(X, Y, r))
    return best


def verify_spines():
    rng = Random(90402)
    lines = cats = corr = 0
    for n in [2, 3, 4]:
        family = [line_types((0,) + rest) for rest in combinations_with_replacement(range(4), n-1)]
        for X, Y in combinations_with_replacement(family, 2):
            check_matching(X, Y)
            lines += 1
    for _ in range(18):
        n = rng.randrange(4, 7)
        X, Y = (line_types(sorted(rng.sample(range(-10, 21), n))) for _ in range(2))
        opt = check_matching(X, Y)
        got, _ = approximation(X, Y, Fraction(1, 3))
        assert opt <= got <= Fraction(4, 3) * opt
        lines += 1
    family = [(0,) + tail for size in range(3) for tail in combinations(range(1, 6), size)]
    for X, Y in combinations_with_replacement(family, 2):
        opt = brute_gh(X, Y)
        assert gh_threshold(X, Y, opt) is not None
        if opt:
            assert gh_threshold(X, Y, opt-1) is None
        got, r = gh_approximation(X, Y, Fraction(1, 5))
        assert opt <= 2 * got == relation_cost(X, Y, r) <= Fraction(6, 5) * opt
        corr += 1
    def cat(n):
        leaves = [0] * rng.randint(1, n)
        for _ in range(n-len(leaves)):
            leaves[rng.randrange(len(leaves))] += 1
        return caterpillar_types(leaves)
    for _ in range(48):
        n = rng.randint(3, 7)
        X, Y = cat(n), cat(n)
        check_matching(X, Y)
        cats += 1
    # Negative coordinates and fractional rounding beyond unit grid input.
    X, Y = [Fraction(-12, 29), 0, 13], [0, Fraction(11, 7)]
    got, _ = gh_approximation(X, Y, Fraction(1, 8))
    assert brute_gh(X, Y) <= 2*got <= Fraction(9, 8)*brute_gh(X, Y)
    # A case where Hausdorff under an ambient isometry is strictly worse.
    X, Y = (0,12,20,21), (0,15,16,18)
    got, rel = gh_approximation(X, Y, Fraction(1,8))
    assert brute_gh(X,Y) == 2*got == 6
    def haus(a,b):
        return max(max(min(abs(x-y) for y in b) for x in a),
                   max(min(abs(x-y) for x in a) for y in b))
    # The optimum translation is the midpoint of a pair of offsets x-sign*y.
    twice_proxy = min(haus([2*x for x in X], [2*s*y+a+b for y in Y])
                      for s in (-1,1)
                      for a,b in combinations_with_replacement({x-s*y for x in X for y in Y},2))
    assert twice_proxy == 7
    return dict(line_bijections=lines, ordinary_GH_pairs=corr+2, caterpillar_pairs=cats,
                proxy_case=dict(twice_proxy=twice_proxy, twice_GH=int(2*got), relation=rel))


def verify_partition():
    """Two-bin integral tables and rational convex combinations, unscaled margins."""
    yes = no = tables = mixes = 0
    examples = []
    for B in range(6, 21):
        for a in combinations_with_replacement(range(B//4 + 1, (B-1)//2 + 1), 6):
            if sum(a) != 2*B:
                continue
            possible = any(sum(s) == B for s in combinations(a, 3))
            yes += possible
            no += not possible
            def loss(x):
                return 4 * sum(z * (v-z) for v, z in zip(a, x))
            valid = [x for x in product(*(range(v+1) for v in a)) if sum(x) == B]
            tables += len(valid)
            minimum = min(map(loss, valid))
            assert (minimum == 0) == possible and (possible or minimum >= 4)
            for x, y in zip(valid[:10], valid[-10:]):
                mid = [Fraction(z + 2*w, 3) for z, w in zip(x, y)]
                assert loss(mid) >= minimum
                mixes += 1
            if B == 13 and a in [(4,4,4,4,4,6), (4,4,4,4,5,5)]:
                examples.append(dict(sizes=a, feasible=possible, excess=minimum))
    # Check the metric formula and the completion bound on actual small trees.
    rng = Random(921)
    trials = 0
    for a in [(4,4,4,4,4,6), (4,4,4,4,5,5)]:
        L, M = 2, 2
        r = 1 + 6 * L
        S = M * sum(a)
        n = r + S
        def build(sizes):
            ids = [i for i, x in enumerate(sizes) for _ in range(x*M)]
            edges = [(0, i*L+1) for i in range(6)] + [(i*L+1, i*L+2) for i in range(6)]
            edges.extend(((x+1)*L, r+j) for j, x in enumerate(ids))
            return ids, metric(graph(n, edges))
        rows, X = build(a)
        cols, Y = build([13, 13])
        last = None
        for _ in range(15):
            perm = list(range(n))
            rng.shuffle(perm)
            missed = set(range(r, n)) - set(perm[r:])
            repair = iter(sorted(missed))
            leaves = [j if j>=r else next(repair) for j in perm[r:]]
            T = Counter((rows[i], cols[j-r]) for i, j in enumerate(leaves))
            mismatch = M*M*(sum(z*z for z in a) + 2*13*13) - 2*sum(z*z for z in T.values())
            extended = list(range(r))+leaves
            for p in [1, 2, 3]:
                def bilinear(left,right):
                    return sum(abs(X[i][j]-Y[u][v])**p for i,u in enumerate(left)
                               for j,v in enumerate(right))
                full = bilinear(perm,perm)
                core = sum(abs(X[i+r][j+r]-Y[u][v])**p for i,u in enumerate(leaves)
                           for j,v in enumerate(leaves))
                assert core == (2*L)**p * mismatch
                assert core - 2*r*S*(2*L)**p <= full
                assert bilinear(extended,extended) <= core + 2*r*n*(2*L+2)**p
                if last:
                    # Twice a doubly stochastic table and four times its product cost.
                    old, old_cells = last
                    cells = old_cells + T
                    assert sum(cells.values()) == 2*S
                    mismatch4 = 4*M*M*(sum(z*z for z in a) + 2*13*13)
                    mismatch4 -= 2*sum(z*z for z in cells.values())
                    cost4 = full + bilinear(old,old) + 2*bilinear(perm,old)
                    assert cost4 >= (2*L)**p * (mismatch4 - 8*r*S)
                trials += 1
            last = perm, T
    return dict(yes=yes, no=no, integer_tables=tables, fractional_checks=mixes,
                metric_checks=trials, fractional_metric_checks=trials-6, examples=examples)


def all_graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield graph(n, [e for i, e in enumerate(pairs) if mask >> i & 1])


def lift(g, twist):
    n = len(g)
    edges = [(2*u+b, 2*v+(b ^ twist)) for u, row in enumerate(g) for v in row
             if u < v for b in range(2)]
    return graph(2*n+1, edges + [(2*n, u) for u in range(2*n)])


def walk_traces(g, loops, upto):
    n = len(g)
    M = [[int(i==j) for i in range(n)] for j in range(n)]
    for _ in range(upto):
        M = [[(row[j] if loops else 0) + sum(row[l] for l in g[j])
              for j in range(n)] for row in M]
        yield sum(row[i] for i, row in enumerate(M))


def hom(F, G, reflexive=False):
    edges = [(i,j) for i in range(len(F)) for j in F[i] if i<j]
    return sum(all(z[i] in G[z[j]] or (reflexive and z[i]==z[j]) for i,j in edges)
               for z in product(range(len(G)), repeat=len(F)))


def flat_expansion(F, G):
    # Enumerate equality edges and reject a non-equality edge inside a block.
    e = [(i,j) for i in range(len(F)) for j in F[i] if i<j]
    total = 0
    for flags in product((0,1), repeat=len(e)):
        classes = list(range(len(F)))
        for yes, (i,j) in zip(flags, e):
            if yes:
                classes = [classes[i] if c == classes[j] else c for c in classes]
        if any((classes[i]==classes[j]) != bool(yes) for yes,(i,j) in zip(flags,e)):
            continue
        ids = {x:i for i,x in enumerate(sorted(set(classes)))}
        Q = graph(len(ids), {tuple(sorted((ids[classes[i]],ids[classes[j]])))
                             for i,j in e if classes[i]!=classes[j]})
        total += hom(Q, G)
    return total


def brute_configuration_rank(F, distances, t):
    # Direct product-space Rips computation along the R=2 ray, without the DP.
    vertices = [z for z in product(range(len(distances)),repeat=len(F))
                if all(distances[z[i]][z[j]] <= t for i,row in enumerate(F) for j in row)]
    unseen = set(vertices)
    components = 0
    while unseen:
        todo = [unseen.pop()]
        components += 1
        for z in todo:
            close = [w for w in unseen if all(2*distances[i][j] <= t for i,j in zip(z,w))]
            unseen.difference_update(close)
            todo.extend(close)
    return components


def verify_profiles():
    triangle = graph(3,[(0,1),(1,2),(0,2)])
    X,Y = lift(triangle,1), lift(triangle,0)
    assert equivalent(X,Y,1) and not equivalent(X,Y,2)
    samples = []
    for target in X,Y:
        d = metric(target)
        bars = ray(triangle,range(3),2,d)
        ranks = [brute_configuration_rank(triangle, d, i) for i in (0,1,2)]
        assert ranks == [sum(v for (a,b),v in bars.items() if a <= t and (b is None or t < b))
                         for t in range(3)]
        samples.append(ranks)
    assert samples[1][1]-samples[0][1] == 12
    # Partition of the 64 labelled four-vertex inputs by joint WL and by
    # all cone ray counts on patterns of at most four vertices at the given width.
    def within(F,k):
        # Direct elimination with fill edges.
        for order in permutations(range(len(F))):
            g = [set(v) for v in F]
            for i in order:
                if len(g[i]) > k:
                    break
                for j in g[i]:
                    g[j].remove(i)
                    g[j].update(g[i]-{j})
            else:
                return order
        return None
    def cone(G):
        n = len(G)
        return [row+[n] for row in G]+[list(range(n))]
    family = list(all_graphs(4))
    patterns = [F for m in range(1,5) for F in all_graphs(m)]
    counts = {}
    for k in (1,2):
        jobs = [(F,within(F,k)) for F in patterns]
        jobs = [(F,o) for F,o in jobs if o is not None]
        signatures = []
        for G in family:
            d = metric(cone(G))
            signatures.append(tuple(threshold_count(F,o,k,d,1) for F,o in jobs))
        for i,j in combinations_with_replacement(range(len(family)),2):
            assert equivalent(family[i],family[j],k) == (signatures[i]==signatures[j])
        counts[k] = dict(patterns=len(jobs), classes=len(set(signatures)),
                         pairs=len(family)*(len(family)+1)//2)
    # Mixed scales and the first birth of the complete window test.
    # All entries below are twice the actual distances.
    def tipped(edge):
        return [[0 if i==j else 2 if not i*j or {i,j}==set(edge)
                 else 3 if abs(i-j)==1 else 4 for j in range(5)] for i in range(5)]
    x,y = tipped((1,2)),tipped((2,3))
    maps = list(permutations(range(5)))
    for t in range(5):
        assert any(all((x[i][j] <= t) == (y[p[i]][p[j]] <= t)
                       for i in range(5) for j in range(5)) for p in maps)
    mixed = [sum(d[a][b]<=3 and d[b][c]<=2 and d[c][e]<=3
                 for a,b,c,e in product(range(5),repeat=4)) for d in (x,y)]
    assert mixed == [239,247]
    first = min(max(abs(x[i][j]-y[p[i]][p[j]]) for i,j in combinations(range(5),2))
                for p in product(range(5),repeat=5))
    assert first == 1 == min(distortion(x,y,p) for p in maps)
    return dict(triangle_ranks=samples, WL_vs_cone=counts, mixed_counts=mixed,
                window_first_birth=str(Fraction(first,2)))


def verify_counts():
    cases = 0
    for f in range(1, 5):
        for F in all_graphs(f):
            for g in range(1, 4):
                for G in all_graphs(g):
                    assert hom(F,G,True) == flat_expansion(F,G)
                    cases += 1
    girths = Counter()
    for n in range(1,6):
        for G in all_graphs(n):
            X, Y = lift(G,1), lift(G,0)
            h = None
            for j, (u, v, w) in enumerate(zip(walk_traces(X,1,n), walk_traces(Y,1,n),
                                               walk_traces(G,0,n)),1):
                if j % 2 and w > 0:
                    assert v-u == 2*w
                    h = j
                    break
                assert u == v
            girths[h or 'bipartite'] += 1
    # On an F2 single edge, a putative multiplier has an arbitrary binary mask
    # on the allowed ordered pairs. Marginals determine the two vertex blocks.
    # P=7 exceeds twice the support span. Verify every possible inverse mask.
    P = 7
    tested = 0
    for H in all_graphs(3):
        allowed = [(a,b) for a in range(3) for b in H[a]]
        support = [[e for i,e in enumerate(allowed) if bits>>i & 1]
                   for bits in range(1 << len(allowed))]
        count = 0
        for A,B in product(support,repeat=2):
            if (len(A)*len(B)) % 2:
                prod = Counter(((a-c)%P,(b-d)%P) for a,b in A for c,d in B)
                count += {e for e,x in prod.items() if x%2} == {(0,0)}
            tested += 1
        assert count == hom(graph(2,[(0,1)]),H)
    return dict(contraction_tests=cases, odd_girth={str(k):v for k,v in girths.items()},
                single_edge_mask_pairs=tested)


if __name__ == "__main__":
    result = {"tree_bijections":verify_trees(), "spines":verify_spines(),
              "transport":verify_partition(), "persistence":verify_counts(),
              "profiles":verify_profiles(), "exact_tree_graph":verify_tree_threshold(),
              "exact_graph_graph":verify_graph_threshold()}
    print(json.dumps(result, indent=2, sort_keys=True))
