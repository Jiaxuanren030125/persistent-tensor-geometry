"""Small exact checks for Embedding.tex using Python 3.10+ standard library only."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from math import inf


def rank_test():
    """Enumerate barcodes with repeated finite and essential bars on common grids."""
    checks = 0
    for cuts in ((0, 1, 2, 3), (0, 1, 3, 7)):
        possible = [(x, y) for x in cuts for y in (*cuts, inf) if x < y]
        bars = [b for k in range(3) for b in combinations_with_replacement(possible, k)]
        cells = list(zip(cuts, (*cuts[1:], inf)))

        def ranks(b):
            return [sum(a <= l and h < t for a, t in b)
                    for (l, _), (h, _) in combinations_with_replacement(cells, 2)]

        # Costs in units of a half. A free choice matches a bar or drops it.
        @lru_cache(None)
        def twice_bottleneck(b, c):
            if not b:
                return max((y - x for x, y in c), default=0)
            (x, y), tail = b[0], b[1:]
            best = max(y - x, twice_bottleneck(tail, c))
            for i, (s, t) in enumerate(c):
                change = 0 if t == y else abs(t - y)
                best = min(best, max(2 * abs(s - x), 2 * change,
                                     twice_bottleneck(tail, c[:i] + c[i + 1:])))
            return best

        weights = [min(b-a, d-c) for (a, b), (c, d) in combinations_with_replacement(cells, 2)]
        tables = {b: ranks(b) for b in bars}
        seen = set()
        for b, c in combinations_with_replacement(bars, 2):
            u = max((w for w, r, s in zip(weights, tables[b], tables[c]) if r != s), default=0)
            d2 = twice_bottleneck(b, c)
            assert u <= d2 <= 2 * (len(cuts) - 1) * u
            if 0 < u < inf:
                seen.add(F(d2, u))
            checks += 1
        if cuts[-1] == 3:
            assert {1, 6} <= seen
            # For integer endpoints the difference of two disjoint-bar tent
            # profiles is affine between successive half integers.
            intervals = list(combinations(range(6), 2))
            thin = [b for k in range(6) for b in combinations(intervals, k)
                    if all(y <= z for (_, y), (z, _) in zip(b, b[1:]))]
            tents = {b: [max([0]+[min(t-2*x, 2*y-t) for x, y in b])
                         for t in range(11)] for b in thin}
            for b, c in combinations_with_replacement(thin, 2):
                assert norm(tents[b], tents[c]) == twice_bottleneck(b, c)
                checks += 1
    return checks


def cell_test():
    """Check proposed weights against exact fixed-direction segment feasibility."""
    pairs = [(a, b, c, d) for (a, b), (c, d) in
             combinations_with_replacement(((0, 1), (1, 3), (3, 9)), 2)]
    dirs = [v for v in product(map(F, (1, 2, 4, 8)), repeat=3) if min(v) == 1]
    checks = 0
    for pq in product(pairs, repeat=3):
        if all(a == c for a, b, c, d in pq):
            continue
        widths = [min(b-a, d-c) for a, b, c, d in pq]
        gaps = [max(0, c-b) for a, b, c, d in pq]
        spans = [d-a for a, b, c, d in pq]
        h = max(F(g, w) for g, w in zip(gaps, widths))
        claim = min(F(min(widths)), min(spans)/(2+h))
        # At fixed velocity, the difference in start times must be at least
        # s + max(gap/v), and at most min(span/v) - s.
        def fixed(v):
            return min(min(w/t for w, t in zip(widths, v)),
                       (min(d/t for d, t in zip(spans, v)) -
                        max(g/t for g, t in zip(gaps, v))) / 2)
        opt = [max(claim, g/h if h else 0)/claim for g in gaps]
        assert min(opt) == 1 and fixed(opt) == claim
        assert all(fixed(v) <= claim for v in dirs)
        checks += len(dirs) + 1
    return checks


def hats():
    checks = 0
    for m in range(1, 5):
        for x in product(range(4), repeat=m):
            def hat(v):
                dif = [u-4*w for u, w in zip(x, v)]
                return max(0, 4-max(0, *dif)+min(0, *dif))
            h = [hat(v) for v in product((0, 1), repeat=m)]
            assert sum(h) == 4 and sum(t > 0 for t in h) <= m+1
            checks += 1
    return checks


def cost(P, Q):
    return max(min(max(0, a-x, b-y) for a, b in Q) for x, y in P)


def trace(P, y):
    return max(min(-x, y-t) for x, t in P)


def arc(P, t):
    s = min(1-abs(t), min(max(a-t, b+t) for a, b in P))
    return (s+t, s-t)


def support(P, x, y):
    return x < 1 and y < 1 and any(x >= a and y >= b for a, b in P)


def dual(P, x, y):
    return x >= -1 and y >= -1 and any(x < -a and y < -b for a, b in P)


def norm(a, b):
    return max(abs(x-y) for x, y in zip(a, b))


def query_test(vec, n):
    """Exact success probabilities by averaging over every sample of sites."""
    specials = range(n+1)
    originals = range(n+1, len(vec))
    count = 0
    for q in range(1, n+1):
        p = F(q+1, n+1)
        wins = [0]*len(vec)
        draws = list(combinations(range(n), q))
        for indices in draws:
            outcomes = [tuple(a[i] for i in indices) for a in vec]
            for j, observed in enumerate(outcomes):
                candidates = [i for i in specials if observed == outcomes[i]]
                if not any(observed):
                    if j == 0:
                        wins[j] += p
                    elif j in candidates:
                        wins[j] += (1-p)/(n-q)
                elif candidates:
                    assert candidates == [j]
                    wins[j] += 1
                else:
                    wins[j] += int(j == next(i for i in originals if outcomes[i] == observed))
                count += 1
        assert min(wins)/F(len(draws)) == p
    return count


def toy():
    # Perturbed spherical surrogates. These do not test the upstream obstruction.
    samples = [(F(0), (), None, ((F(0), F(0)),))]
    windows = []
    checks = 0
    for j, n in enumerate((5, 6), 1):
        Y, r = F(1, 2) - F(1, 2**(j+2)), F(1, 2**(4*j+6))
        l = r / (4*(n+1))

        def corners(a):
            return ((F(0), F(0)), (-r, Y)) + tuple(
                (-r+(3*i+v)*l, Y-3*i*l) for i, v in enumerate(a, 1))
        blank = (F(0),)*n
        base = corners(blank)
        windows.append([b-a for a, b in base[2:]])
        vec = [blank] + [tuple(F(int(i == k), 2**i) for k in range(1, n+1))
                         for i in range(1, n+1)]
        vec += [(1, 1) + tuple(F(128+2**i+2**k, 1024) if i != k else 0
                               for k in range(n-2)) for i in range(n-2)]
        checks += query_test(vec, n)
        for a in vec:
            P = corners(a)
            samples.append((r, a, l, P))
            assert all(trace(P, y+e) == -P[i+2][0] for i, y in enumerate(windows[-1])
                       for e in (0, l/2, l))
            xs = {F(-1), F(1)} | {t[0] for t in base+P}
            ys = {F(-1), F(1)} | {t[1] for t in base+P}
            assert set(P) <= {arc(P, (u-v)/2) for u, v in P}
            for x, y in product(xs, ys):
                u, v = arc(P, (-x+y)/2)
                assert dual(P, x, y) == (u < -x or v < -y)
                if a in vec[1:n+1]:
                    i = vec.index(a)
                    s, z = base[i+1]
                    end, top = P[i+1][0], base[i][1]
                    assert (support(base, x, y) != support(P, x, y)) == (s <= x < end and z <= y < top)
                    assert (dual(base, -x, -y) != dual(P, -x, -y)) == (s < x <= end and z < y <= top)
                checks += 1

    def scalar(P):
        w = lambda n: [F(1, 4**i) for i in range(n)]
        return trace(P, F(5, 8))/2 + sum(
            sum(v*trace(P, y) for v, y in zip(w(len(W)), W))/sum(w(len(W)))/4
            for W in windows)
    gram = []
    for r, a, l, P in samples:
        row = []
        for s, b, _, Q in samples:
            d = l*norm(a, b) if r == s and r else max(r, s)
            assert max(cost(P, Q), cost(Q, P)) == d
            ys = {y-x for x, _ in P+Q for _, y in P+Q}
            assert max(abs(trace(P, y)-trace(Q, y)) for y in ys) == d
            assert max(norm(arc(P, -y/2), arc(Q, -y/2)) for y in ys) == d
            assert (0 < abs(scalar(P)-scalar(Q)) <= d) if d else scalar(P) == scalar(Q)
            row.append((r*r+s*s-d*d)/2)
            checks += 1
        gram.append(row)
    # Exact positive semidefiniteness by Schur complements.
    for i, row in enumerate(gram):
        d = row[i]
        assert d >= 0
        if not d:
            assert not any(row[i:])
            continue
        for j in range(i+1, len(gram)):
            q = gram[j][i] / d
            for k in range(i+1, len(gram)):
                gram[j][k] -= q * row[k]
    return checks


def hooks():
    checks = 0
    speeds = [(F(1), v) for v in (F(1), F(3, 2), F(4), F(9))]
    for beta in map(lambda k: F(k, 4), range(5)):
        for bounded in (False, True):
            best = 0
            for (vx, vy), x0 in product(speeds+[(b, a) for a, b in speeds], range(-8, 29)):
                # L(t) = (x0/2 + vx*t, 8 + vy*t)
                x = F(x0, 2)
                cap = min((8-x)/vx, 4/vy) if bounded else inf
                b, c = max((beta-x)/vx, -8/vy), max(-x/vx, -8/vy)
                u = max(b, min(cap, max((2+beta-x)/vx, F(0))))
                v = max(c, min(cap, max(-x/vx, F(0))))
                dist = min(max(u-b, v-c)/2, max(abs(b-c), abs(u-v)))
                best = max(best, dist)
                checks += 1
            assert best == 1
    return checks


def transport():
    """Check the two different comparison centres in the return proof."""
    checks = 0
    for a, h in product(range(3), range(11, 14)):
        def label(m, x, y):
            start, split = (1, 12) if m == 0 else (a, h)
            if start <= x < 15 and 0 <= y < split and (x < 9 or y < 8):
                return 1
            if 0 <= x < 14 and split <= y < 23:
                return 2
            return 0

        def scalar(m, n, x, y, u, v):
            # Change bases point by point over the field with five elements.
            return pow(2, (u+2*v+n*(2*u+v))-(x+2*y+m*(2*x+y)), 5)

        def arrow(m, x, y, u, v):
            return (scalar(m, m, x, y, u, v) if label(m, x, y)
                    and label(m, x, y) == label(m, u, v) else 0)

        def shift(m, x, y):
            n = 1-m
            if not (arrow(m, x, y, x+2, y+2) and arrow(n, x+1, y+1, x+3, y+3)):
                return 0
            u, v = x+1+m, y+1+m
            return (arrow(m, x, y, u, v) * scalar(m, n, u, v, u, v)
                    * arrow(n, u, v, x+3, y+3)) % 5

        for m, x, y in product(range(2), range(-1, 16), range(-1, 24)):
            g = shift(m, x, y)
            assert g * shift(1-m, x+3, y+3) % 5 == arrow(m, x, y, x+6, y+6)
            checks += 1
            for u, v in ((x+1, y), (x, y+1)):
                assert (arrow(m, x, y, u, v) * shift(m, u, v)
                        - g * arrow(1-m, x+3, y+3, u+3, v+3)) % 5 == 0
                checks += 1
    # On the six active cube cells, compare unit changes of basis over F_3.
    for alpha in (1, 2):
        solutions = [g for g in product((1, 2), repeat=6)
                     if all(g[i] == g[i+1] for i in range(5)) and g[5] == alpha*g[0] % 3]
        assert len(solutions) == (2 if alpha == 1 else 0)
        checks += 1
    return checks


if __name__ == "__main__":
    for test in (rank_test, cell_test, hats, toy, hooks, transport):
        print(test.__name__, test(), "checks passed")

