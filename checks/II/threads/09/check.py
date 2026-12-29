"""Small exact cross-checks for RESULT.md. Run python -B check.py."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random

rng, counts = Random(37809), Counter()


def dist(u, v):  # distinct labels, possibly co-located
    return abs(u[0]-v[0]) + u[1]+v[1]


def disc(a, b):
    x, y, w = a
    X, Y, W = b
    return abs(abs(y-Y)-abs(x-X)+w+W)


def scan(E):
    score = 0
    for records in (E, [(y, x, -w) for x, y, w in E]):
        lo = hi = None
        for x, y, w in sorted(records):
            if lo is not None:
                score = max(score, y-x+w-lo, hi-y-x+w)
            lo = y-x-w if lo is None else min(lo, y-x-w)
            hi = y+x+w if hi is None else max(hi, y+x+w)
    return score


def geometry(X, Y, h):
    pairs = list(combinations(range(len(X)), 2))
    for perm in permutations(Y):
        D = max(abs(dist(X[i], X[j])-dist(perm[i], perm[j])) for i, j in pairs)
        E = [(x, y, b-a) for (x, a), (y, b) in zip(X, perm)]
        assert scan(E) == D
        counts["permutations"] += 1
        if D < 2:
            continue
        if E[0][1] > E[-1][1]:
            E = [(x, -y, w) for x, y, w in E]
        lo = min(E, key=lambda e: e[1]-e[0])
        hi = max(E, key=lambda e: e[1]-e[0])
        a, b, B = lo[1]-lo[0], hi[1]-hi[0], D+2*h
        assert b-a <= 3*B
        bands, active = defaultdict(list), []
        for e in E:
            x, y, w = e
            d, z = y-x, y+x
            if max(d-a, b-d) > B:
                if d-a > B:
                    assert abs(z-sum(lo[:2])) <= B
                if b-d > B:
                    assert abs(z-sum(hi[:2])) <= B
                active.append(e)
            elif max(d-a, b-d) > D-2*h:
                bands[d, w].append(z)
        assert len(bands) <= 24
        interpolated = [((z-d)//2, (z+d)//2, w) for (d, w), zs in bands.items()
                        for z in range(min(zs), max(zs)+1, 2)]
        accepted = set()
        for x in {k[0] for k in E}:
            V = max(Y0+W-abs(x-X0) for X0, Y0, W in E)
            for y in {k[1] for k in E}:
                U = max(X0-W-abs(y-Y0) for X0, Y0, W in E)
                for w in range(-h, h+1):
                    if y+w <= V <= y-w+D and x-w <= U <= x+w+D:
                        accepted.add((x, y, w))
        assert set(E) <= accepted
        assert all(disc(e, f) <= D for e, f in combinations(accepted, 2))
        assert all(disc(e, f) <= D for e, f in combinations(interpolated+active, 2))
        counts["envelopes"] += 1
        counts["active records"] += len(active)
        counts["extra band records"] += len(set(interpolated)-set(E))


def cuts():
    for _ in range(1200):
        n = rng.randrange(5, 25)
        X, Y = (sorted(rng.choices(range(75), k=n)) for k in range(2))
        p = list(range(n))
        rng.shuffle(p)
        L = min(Y[j]-X[i] for i, j in enumerate(p))
        R = max(Y[j]-X[i] for i, j in enumerate(p))
        allowed = set(enumerate(p))
        while True:
            pair = next(((i, j) for i, j in combinations(range(n), 2)
                         if X[j]-X[i] >= 4 and Y[p[i]]-Y[p[j]] >= 4), None)
            if pair is None:
                break
            i, j = pair
            p[i], p[j] = p[j], p[i]
            assert all(L+4 <= Y[p[k]]-X[k] <= R-4 for k in (i, j))
            counts["swaps"] += 1
        assert all((i, j) in allowed or L+4 <= Y[j]-X[i] <= R-4
                   for i, j in enumerate(p))
        for k in range(n-1):
            for i, j in enumerate(p):
                if (i <= k) != (j <= k):
                    assert abs(X[i]-X[k]) <= 4 or abs(Y[j]-Y[k]) <= 4
                    counts["cross-cut edges"] += 1


def histograms():
    for _ in range(260):
        D, n = rng.randint(2, 14), rng.randint(1, 5)
        Y = rng.choices(range(7), k=n)
        requests = [(rng.randint(-1, 1), rng.randint(-1, D+7)) for _ in Y]
        bins = sum((Counter(requests[i::3]) for i in range(3)), Counter())

        def fits(req, y):
            w, v = req
            return v-D+w <= y <= v-w

        def match(i):
            if i == n:
                return 1
            ways = 0
            for r in bins:
                m = bins[r]
                if m and fits(r, Y[i]):
                    bins[r] -= 1
                    ways += m * match(i+1)
                    bins[r] += 1
            return ways

        brute = sum(all(fits(r, y) for r, y in zip(requests, ys)) for ys in permutations(Y))
        assert match(0) == brute
        counts["histograms"] += 1


def helpers():
    for old in range(1, 4):
        edges = list(combinations(range(old), 2))
        V = range(old+1)
        for flags in product(range(2), repeat=len(edges)):
            A = {e for e, b in zip(edges, flags) if b}

            def adj(a, b):
                return a == b or old in (a, b) or tuple(sorted((a, b))) in A

            core = list(combinations(range(3), 2))
            pat = core+list(product(range(3), range(3, 6)))
            direct = sum(all(adj(x[i], x[j]) for i, j in pat) for x in product(V, repeat=6))
            summed = sum(sum(all(adj(a, v) for a in x) for v in V)**3
                         for x in product(V, repeat=3) if all(adj(x[i], x[j]) for i, j in core))
            assert direct == summed
            counts["cones"] += 1


def partitions(a):
    if not a:
        yield []
    else:
        for y in partitions(a[1:]):
            yield y+[a[0]]
            for j in range(len(y)):
                yield y[:j]+[a[0]+y[j]]+y[j+1:]


def presentations():
    for _ in range(220):
        n = rng.randint(1, 7)
        tags = [rng.randrange(3) for i in range(n)]
        p, q = ([rng.randrange(1+n//2) for i in tags] for j in range(2))

        def blocks(x):
            return [Counter(tags[i] for i in range(n) if x[i] == b) for b in set(x)]

        big, Q = [u for u in blocks(p) if u.total() > 1], blocks(q)
        best = brute = 0
        for groups in partitions(big):
            for f in product(range(len(groups)+1), repeat=len(Q)):
                supply = [Counter() for _ in groups]+[Counter()]
                for col, c in zip(Q, f):
                    supply[c] += col
                if all(u <= v for u, v in zip(groups, supply)):
                    best = max(best, len(groups)+f.count(len(groups)))
        for perm in permutations(range(n)):
            if any(tags[i] != tags[j] for i, j in enumerate(perm)):
                continue
            comp = list(range(n))
            for i, j in combinations(range(n), 2):
                if p[i] == p[j] or q[perm[i]] == q[perm[j]]:
                    comp = [comp[i] if x == comp[j] else x for x in comp]
            brute = max(brute, len(set(comp)))
            counts["tag bijections"] += 1
        assert best == brute
        counts["four-grade pairs"] += 1


def prefixes():
    for _ in range(800):
        n = rng.randint(1, 6)
        X, Y = (sorted(rng.choices(range(-4, 6), k=n)) for _ in range(2))
        L, U = sorted(rng.sample(range(-8, 9), 2))
        def le(Z, t):
            return sum(z <= t for z in Z)
        fast = (all(le(X, x) <= le(Y, x+U) for x in X)
                and all(le(Y, y) <= le(X, y-L) for y in Y))
        brute = any(all(L <= y-x <= U for x, y in zip(X, perm))
                    for perm in permutations(Y))
        assert fast == brute
        counts["prefix positives" if fast else "prefix negatives"] += 1


def rank_cost():
    # GF(2) columns are two-bit words. All 6 invertible matrices are tested.
    gl = list(permutations((1, 2, 3), 2))
    swap = [0, 2, 1, 3]
    def rank(X, Y):
        a, b = (y ^ swap[x] for x, y in zip(X, Y))
        return len({a, b}-{0})
    for v in range(2, 5):
        pairs = list(combinations(range(v), 2))
        for mask in range(1, 1 << len(pairs)):
            E = [e for i, e in enumerate(pairs) if mask >> i & 1]
            vertices = sorted(set(sum(E, ())))
            polynomial = Counter()
            for T in product(gl, repeat=len(vertices)):
                assignments = dict(zip(vertices, T))
                degree = 1+sum(rank(assignments[x], assignments[y]) for x, y in E)
                polynomial[degree] += 1
            uncut = min(sum(z[x] == z[y] for x, y in E)
                        for z in product((0, 1), repeat=v))
            assert min(polynomial) == 1+uncut
            assert polynomial.total() == 6**len(vertices)
            counts["rank polynomials"] += 1
            counts["invertible assignments"] += polynomial.total()



def tree_summaries():
    # A rooted source with labels at arbitrary sites. The indices also name the
    # matched target marks. A node with many children folds them in input order.
    def make(n):
        k = rng.randint(1, 2*n)
        children = [[] for _ in range(k)]
        D = [[0]*k for _ in range(k)]
        for i in range(1, k):
            par, length = rng.randrange(i), rng.randrange(8)
            children[par].append(i)
            for j in range(i):
                D[i][j] = D[j][i] = D[par][j]+length
        return children, D, rng.choices(range(k), k=n)

    def test(source, target):
        children, X, x = source
        _, Y, y = target
        found = []

        def visit(u):
            def score(pair):
                i, j = pair
                return Y[y[i]][y[j]]-X[u][x[i]]-X[u][x[j]]
            sets = [([i], [i]) for i, v in enumerate(x) if v == u]
            sets += [visit(c) for c in children[u]]
            marks, summary = [], []
            for group, other in sets:
                if not group:
                    continue
                if not marks:
                    marks, summary = group, other
                    continue
                cross = max(map(score, product(summary, other)))
                assert cross == max(map(score, product(marks, group)))
                found.append(cross)
                summary = list(max(combinations(summary+other, 2), key=score))
                marks = marks+group
                assert score(summary) == max(map(score, combinations(marks, 2)))
                counts["tree merges"] += 1
            return marks, summary

        visit(0)
        assert max(found) == max(Y[y[i]][y[j]]-X[x[i]][x[j]]
                                 for i, j in combinations(range(len(x)), 2))
    for _ in range(500):
        n = rng.randint(2, 16)
        X, Y = make(n), make(n)
        test(X, Y)
        test(Y, X)
        counts["weighted tree pairs"] += 1


if __name__ == "__main__":
    for n in range(3, 6):
        for _ in range(35):
            geometry(*[[(i, 0) for i in sorted(rng.choices(range(30), k=n))]
                       for j in range(2)], 0)
    for n in range(4, 7):
        def tree():
            k = rng.randint(1, n)
            return sorted([(i, 0) for i in range(k)] +
                          [(rng.randrange(k), 1) for i in range(n-k)])
        for _ in range(10):
            geometry(tree(), tree(), 1)
    cuts()
    histograms()
    helpers()
    presentations()
    prefixes()
    rank_cost()
    tree_summaries()
    print(dict(sorted(counts.items())))
