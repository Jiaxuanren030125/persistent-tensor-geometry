"""Deterministic checks for Slices.tex. Uses only the Python standard library.

These are finite regression tests, not implementations of the asymptotic
algorithms or substitutes for the proofs. All time comparisons are exact.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
from random import Random


def far_from_diagonal(left, right, gap):
    """Threshold matching of two equal-size multisets, deletion forbidden.

    Aggregate identical points. Initially match identical copies, then augment
    via the residual graph. The index only suppresses visited right points.
    """
    assert sum(left.values()) == sum(right.values())
    assert all(t - s > 2 * gap for s, t in set(left) | set(right))
    shared = left & right
    backward = {}
    spare = right - shared
    for source in (left - shared).elements():
        rows = defaultdict(list)
        for x, y in right:
            rows[y].append(x)
        ys = sorted(rows)
        for xs in rows.values():
            xs.sort()

        # next_x[y][i] stores the next unseen index at least i in row y.
        next_x = {y: list(range(len(rows[y]) + 1)) for y in ys}

        def find(nxt, i):
            while nxt[i] != i:
                nxt[i] = nxt[nxt[i]]
                i = nxt[i]
            return i

        def unseen(point):
            x, y = point
            lo = bisect_left(ys, y - gap)
            hi = bisect_right(ys, y + gap)
            for v in ys[lo:hi]:
                xs, nxt = rows[v], next_x[v]
                i = find(nxt, bisect_left(xs, x - gap))
                while i < len(xs) and xs[i] <= x + gap:
                    nxt[i] = find(nxt, i + 1)
                    yield (xs[i], v)
                    i = nxt[i]

        def partners(pt):
            if pt in backward:
                return (u for u, count in backward[pt].items() if count)
            return (pt,) if shared[pt] else ()

        queue, prev_l, prev_r = deque([source]), {source: None}, {}
        sink = None
        while queue and sink is None:
            u = queue.popleft()
            for v in unseen(u):
                prev_r[v] = u
                if spare[v]:
                    sink = v
                    break
                for w in partners(v):
                    if w not in prev_l:
                        prev_l[w] = v
                        queue.append(w)
        if sink is None:
            return False
        spare[sink] -= 1

        def push(v, u, count):
            if v not in backward:
                backward[v] = Counter({v: shared[v]})
            backward[v][u] += count
            assert backward[v][u] >= 0

        while sink is not None:
            u = prev_r[sink]
            push(sink, u, 1)
            sink = prev_l[u]
            if sink is not None:
                push(sink, u, -1)
    return True


def anchors(d, w, h, p):
    """Signed box expansion evaluated as two genuine barcode multisets."""
    sides = [Counter(), Counter()]
    for low in product((0, 1), repeat=d):
        for high in product((0, 1), repeat=d):
            s = max(p(i, w * low[i]) for i in range(d))
            t = min(p(i, h + w * (1 - high[i])) for i in range(d))
            if s < t:
                sides[(sum(low) + sum(high)) % 2][s, t] += 1
    return sides


def rails(test, coeff):
    """Construct every bar of Lemma 4.2, with spatial coordinates in eighths."""
    d = len(coeff)
    w = (4 * len(test) + 20) * 8
    h = 200 * w
    scale = lcm(*(q.denominator for r in coeff for q in r))
    aa = [int(a * scale) for a, _ in coeff]
    bb = [int(b * scale * 8) for _, b in coeff]

    def p(i, u):
        return aa[i] * u + bb[i]

    left, right = anchors(d, w, h, p)
    support = Counter()

    def add(i, u, j, v):
        # Check the spare sides of the literal box, independent of the proof.
        s = max(p(axis, u if axis == i else -100 * w) for axis in range(d))
        t = min(p(axis, v if axis == j else h + 100 * w) for axis in range(d))
        assert s == p(i, u) and t == p(j, v) and s < t
        support[s, t] += 1

    for i, j in product(range(d), repeat=2):
        for u in range(-16 * w, 1):
            add(i, u, j, h)
        for u in range(w, 16 * w + 1):
            add(i, u, j, h)
    for x in [-5 * w, 5 * w]:
        for j in range(d):
            for v in range(h - 16 * w, h + 1):
                add(0, x, j, v)
        for v in range(h - 5 * w, h + 1):
            add(0, x, 0, v)
    for j in range(d):
        for u in range(-5 * w, 5 * w + 1):
            add(0, u, j, h + w)
    gaps = []
    for e, (i, j, lo, hi) in enumerate(test, 1):
        v = h - 24 * e
        gaps.append(p(j, hi * 8) - p(i, lo * 8))
        for u in range(-16 * w, lo * 8 + 1):
            add(i, u, 0, v)
        for u in range(hi * 8, 16 * w + 1):
            add(j, u, 0, v)
    L, R = left + support, right + support
    target = max(2 * scale, min(gaps))
    assert far_from_diagonal(L, R, target)
    if all(abs(p(i, z) - z * scale) * 10 < 8 * scale
           for z in (-16 * w, h + 16 * w) for i in range(d)):
        assert not far_from_diagonal(L, R, target - 1)
    return sum(L.values()) + sum(R.values())


def check_gaps():
    tests = [(0, 1, 4, 5), (1, 0, 6, 7), (0, 1, 6, 7)]
    tests3 = [(0, 1, 4, 5), (1, 2, 6, 7), (2, 0, 8, 9),
              (0, 1, 6, 7), (0, 2, 8, 9)]
    a = (Q(1), Q(0))
    total = 0
    for b in (Q(0), Q(1, 16), Q(-3)):
        total += rails(tests, [a, (Q(1), b)])
    total += rails(tests3, [a, (Q(1), Q(1, 32)), (Q(1), Q(-1, 16))])
    print("Separated-row construction: 4 exact matching tests,", total, "bar copies")


def reduced(mat):
    """Columns over F2 are bitsets with the last row as highest bit."""
    pivots, cols = {}, []
    for i, col in enumerate(mat):
        while col and col.bit_length() in pivots:
            col ^= cols[pivots[col.bit_length()]]
        if col:
            pivots[col.bit_length()] = i
        cols.append(col)
    return cols


def row_swap(c, i):
    if ((c >> i) ^ (c >> (i + 1))) & 1:
        return c ^ (3 << i)
    return c


def check_ru():
    rnd = Random(127)
    checks = 0
    for n in range(2, 10):
        # Start from a reduced matrix and any invertible upper triangular U.
        R = reduced([rnd.randrange(1 << n) for _ in range(n)])
        U = [(1 << j) | rnd.randrange(1 << j) for j in range(n)]

        def actual():
            out = []
            for vector in U:
                col = 0
                for t, r in enumerate(R):
                    if vector & (1 << t):
                        col ^= r
                out.append(col)
            return out

        A = actual()

        def clear(i, j):
            R[j] ^= R[i]
            for t, column in enumerate(U):
                if column & (1 << j):
                    U[t] ^= 1 << i

        for _ in range(400):
            i = rnd.randrange(n - 1)
            if rnd.randrange(2):
                A = [row_swap(c, i) for c in A]
                R = [row_swap(c, i) for c in R]
            else:
                A[i], A[i + 1] = A[i + 1], A[i]
                if U[i + 1] & (1 << i):
                    clear(i, i + 1)
                R[i], R[i + 1] = R[i + 1], R[i]
                U = [row_swap(c, i) for c in U]
                U[i], U[i + 1] = U[i + 1], U[i]
            seen = {}
            for j, c in enumerate(R):
                if c and c.bit_length() in seen:
                    clear(seen[c.bit_length()], j)
                if R[j]:
                    seen[R[j].bit_length()] = j
            assert all(u.bit_length() == j + 1 for j, u in enumerate(U))
            assert actual() == A
            assert [c.bit_length() for c in R] == [c.bit_length() for c in reduced(A)]
            checks += 1
    print("Presentation matrix transpositions over F2:", checks)


def check_rank():
    """All 3 by 3 binary matrices via F32 and the trailing-block recurrence."""
    def multiply(x, y):
        s = 0
        while y:
            if y & 1:
                s ^= x
            x <<= 1
            if x & 32:
                x ^= 0b100101  # x^5 + x^2 + 1
            y >>= 1
        return s

    mul = [[multiply(i, j) for i in range(32)] for j in range(32)]
    assert all(sorted(row) == list(range(32)) for row in mul[1:])

    def dot(r, s):
        t = 0
        for u, v in zip(r, s):
            t ^= mul[u][v]
        return t

    def characteristic(B):
        poly = [1]  # descending powers
        for idx in range(len(B) - 1, -1, -1):
            q = [r[idx + 1:] for r in B[idx + 1:]]
            r = B[idx][idx + 1:]
            s = [a[idx] for a in B[idx + 1:]]
            row = [1, B[idx][idx]]
            for _ in range(len(q)):
                row.append(dot(r, s))
                s = [dot(v, s) for v in q]
            poly = [dot(row[:i + 1][::-1], poly) for i in range(len(row))]
        return poly

    for cols in product(range(8), repeat=3):
        truth = sum(bool(x) for x in reduced(cols))
        best = 0
        for t in range(32):
            ts = (t, mul[t][t], mul[mul[t][t]][t])
            B = [[0] * 3 for _ in range(3)]
            for i, j, k in product(range(3), repeat=3):
                if (cols[k] >> i) & (cols[k] >> j) & 1:
                    B[i][j] ^= mul[ts[k]][ts[j]]
            best = max(best, max(i for i, x in enumerate(characteristic(B)) if x))
        assert best == truth
    print("Weighted rank and characteristic polynomial: all 512 binary 3 by 3 matrices")


def monomial(d, pairs):
    grade = [0] * d
    for i, u in pairs:
        grade[i] = max(grade[i], u)
    return tuple(grade)


def signed_system(terms, mult, R):
    d = len(terms[0][1])
    X, Y = Counter(), Counter()
    for coeff, grade in terms:
        (X if coeff > 0 else Y)[grade] += abs(coeff)
    for j in range(2, R + 1, 2):
        X[(j,) * d] += mult
        Y[(j,) * d] += mult
    return X, Counter({tuple(i + 1 for i in g): c for g, c in Y.items()})


def exact_free(X, Y):
    assert sum(X.values()) == sum(Y.values())
    d = len(next(iter(X)))

    def oneway(A, B):
        lower = 0
        for p in product(*(sorted({g[i] for g in A}) for i in range(d))):
            count = sum(c for a, c in A.items() if all(y <= x for y, x in zip(a, p)))
            if count == 0:
                continue
            for delay, c in sorted((max(y - x for y, x in zip(b, p)), m)
                                   for b, m in B.items()):
                count -= c
                if count <= 0:
                    lower = max(lower, delay)
                    break
        return lower

    return max(oneway(X, Y), oneway(Y, X))


def clique_test(verts, edges, k):
    d = k + 1
    terms = [(1, (0,) * d)]
    for i in range(k):
        terms.append((-1, monomial(d, [(i, 2 * verts)])))
    for i, j in combinations(range(k), 2):
        for u, v in product(range(verts), repeat=2):
            if tuple(sorted((u, v))) not in edges:
                for s, t in product([0, 1], repeat=2):
                    g = monomial(d, [(i, 2 * (u + s)), (j, 2 * (v + t))])
                    terms.append((-1 if s == t else 1, g))
    terms += [(-q, g[:-1] + (2,)) for q, g in terms]
    X, Y = signed_system(terms, 1 + k + k * (k - 1) // 2, 2 * verts)
    yes = any(all(edge in edges for edge in combinations(choices, 2))
              for choices in combinations(range(verts), k))
    assert exact_free(X, Y) == (3 if yes else 1)
    return yes


def check_free():
    true = 0
    for k in [2, 3]:
        for bits in range(8):
            edges = {e for j, e in enumerate(combinations(range(3), 2)) if bits >> j & 1}
            true += clique_test(3, edges, k)
    print("Clique encoding: all 16 labeled three-vertex cases,", true, "positive")

    # Tiny exact test of the amplification arithmetic using all tuples.
    # For a single variable the two literal lists are (x,x) and (x,not x).
    # The graph expansion theorem itself is not being tested.
    for K in [2, 3, 5, 9, 17]:
        R = 2 * (K - 1)
        q = K.bit_length()
        for yes in [False, True]:
            clauses = (1, 1) if yes else (0, 1)
            tests = list(product(clauses, repeat=q))
            M = len(tests)
            terms = [(-M, (0, 0))]
            for test in tests:
                for word in [0, 1]:
                    if all(lit == word for lit in test):
                        if word:
                            terms.append((K, (R, 0)))
                        else:
                            terms.extend([(K, (0, 0)), (-K, (R, 0))])
            terms += [(-q0, (u, R)) for q0, (u, _) in terms]
            pair = signed_system(terms, M, R)
            assert exact_free(*pair) == (R + 1 if yes else 1)
    print("Positive-gap arithmetic: 10 cases through a 1 versus 33 gap")


def graph_count(clauses, bits, side, d):
    # Each optional edge is subdivided on its own new vertex.
    t = len(clauses)
    neighbors = [set() for _ in range(t + 2)]

    def edge(i, j):
        neighbors[i].add(j)
        neighbors[j].add(i)

    def connect(i, j):
        k = len(neighbors)
        neighbors.append(set())
        edge(i, k)
        edge(k, j)

    edge(0, t + side)
    for j, clause in enumerate(clauses):
        for lit in clause:
            if bits[lit]:
                connect(j, j + 1)
    for i in range(0, d, 2):
        if bits[i] and bits[i + 1]:
            for t1 in range(1, t + 2):
                connect(0, t1)

    unseen, components = set(range(len(neighbors))), 0
    while unseen:
        queue = [unseen.pop()]
        components += 1
        while queue:
            for j in neighbors[queue.pop()]:
                if j in unseen:
                    unseen.remove(j)
                    queue.append(j)
    return components


def check_graphs():
    # Each subset of all 8 sign patterns for three distinct variables.
    pool = [tuple(2 * i + s for i, s in enumerate(signs))
            for signs in product([0, 1], repeat=3)]
    for mask in range(1, 256):
        clauses = [c for j, c in enumerate(pool) if (mask >> j) & 1]
        witness = False
        for flags in product([0, 1], repeat=6):
            difference = graph_count(clauses, flags, 0, 6) - graph_count(clauses, flags, 1, 6)
            valid = all(not (flags[2 * i] and flags[2 * i + 1]) for i in range(3))
            hit = all(any(flags[j] for j in c) for c in clauses)
            assert difference == int(valid and hit)
            witness |= bool(difference)
        assert witness == (mask != 255)
    print("Graph filtrations: 255 nonempty formulas, 16,320 flag states")


def check_arbitrary_tails():
    """Evaluate the two-bar matching in the counterexample by direct choices."""
    count = 0
    for k in range(1, 14):
        for a, b in product(range(1, k + 1), repeat=2):
            if max(a, b) != k:
                continue
            for u in range(-k, 3 * k + 1):
                s, t = [min(2 * b, max(0, x)) for x in (u, u + a)]
                value2 = min(2 * b, max(2 * s, t), max(2 * (2 * b - t), 2 * b - s))
                assert value2 < 2 * k
                count += 1
    for k in range(3, 201):
        # alpha_1 = 2/k, alpha_2 = 1; measure twice the cost in units of 1/k.
        s, t = k - 1, k + 1
        assert min(2 * k, max(2 * s, t), max(2 * (2 * k - t), 2 * k - s)) == 2 * k - 2
    print("Unattained supremum:", count, "positive lines and 198 approaching values")



def check_search():
    """Simulate grouped parametric search using exact active-root weights."""
    rnd = Random(867)
    decisions = 0
    for rep in range(48):
        size = 25
        functions = [(rnd.randint(-7, 7), rnd.randint(-40, 40), i) for i in range(size)]

        def crossing(f, g):
            return Q(f[1] - g[1], g[0] - f[0]) if f[0] != g[0] else Q(0)

        heights = sorted(set(crossing(f, g) for f, g in combinations(functions, 2)) - {0})
        target = rnd.choice([h for h in heights if h > 0])
        lo, hi = Q(0), Q(100)
        groups = [functions[i:i + 5] for i in range(0, size, 5)]

        def test(stream):
            nonlocal lo, hi, decisions
            if not stream:
                return False
            weight = sum(w for _, w in stream)
            seen = 0
            for z, w in sorted(stream):
                seen += w
                if seen * 2 >= weight:
                    break
            assert lo < z < hi
            if target <= z:
                hi = z
            else:
                lo = z
            decisions += 1
            return True

        while test([(z, 1) for group in groups for f, g in combinations(group, 2)
                    if lo < (z := crossing(f, g)) < hi]):
            pass
        while True:
            mid = (lo + hi) / 2

            def key(f):
                return f[0] * mid + f[1], f[2]

            roots = []
            for group in groups:
                g = sorted(group, key=key)
                for f in functions:
                    a, b, depth = 0, len(g), 0
                    while a < b:
                        j = (a + b) // 2
                        z = crossing(f, g[j])
                        if lo < z < hi:
                            roots.append((z, Q(1, 2 ** depth)))
                            break
                        depth += 1
                        if key(f) <= key(g[j]):
                            b = j
                        else:
                            a = j + 1
            if not test(roots):
                break
        assert hi == target and not any(lo < h < hi for h in heights)
    print("Parametric search: 48 affine lists,", decisions, "threshold decisions")


def check_probes():
    """Independently clip polygons and compare with the shifted-line probes."""
    from math import gcd
    rng = Random(928)
    seen = 0

    def side(wall, p):
        a, b, c = wall
        return p[0] * a + p[1] * b - c

    def clip(polygon, w, sign):
        out = []
        for p, q in zip(polygon, polygon[1:] + polygon[:1]):
            s, t = sign * side(w, p), sign * side(w, q)
            if s >= 0:
                out.append(p)
            if s * t < 0:
                out.append(tuple((s * v - t * u) / (s - t) for u, v in zip(p, q)))
        return out

    def valid(poly):
        return poly and sum(p[0] * q[1] - p[1] * q[0]
                            for p, q in zip(poly, poly[1:] + poly[:1])) > 0

    for _ in range(24):
        walls = [(1, 0, 0), (0, 1, 0), (1, 0, 1), (0, 1, 1)]
        for _ in range(16):
            w = (rng.randint(-4, 4), rng.randint(-4, 4), rng.randint(-3, 3))
            if gcd(*w[:2]):
                walls.append(w)
        pieces = [[(Q(x), Q(y)) for x, y in [(0, 0), (1, 0), (1, 1), (0, 1)]]]
        for w in walls:
            pieces = [region for poly in pieces for sign in [-1, 1]
                      if valid(region := clip(poly, w, sign))]

        def label(p):
            return tuple(side(w, p) > 0 for w in walls)

        truth = {label(tuple(sum(col) / len(poly) for col in zip(*poly))) for poly in pieces}
        found = set()
        for (a, b, c), s in product(walls, [-1, 1]):
            c = c + Q(s, 10 ** 6)
            points = []
            for A, B, C in walls:
                det = a * B - b * A
                if det:
                    points.append(((c * B - b * C) / det, (a * C - c * A) / det))
            points = sorted(set(points))
            for p, q in zip(points, points[1:]):
                x = tuple((u + v) / 2 for u, v in zip(p, q))
                if all(0 < y < 1 for y in x) and all(side(w, x) for w in walls):
                    found.add(label(x))
        assert truth == found
        seen += len(found)
    print("Shifted probes: 24 planar arrangements,", seen, "open cells by polygon clipping")



def check_free_guards():
    """Sorted births of every perturbed free-module pair on one small grid."""
    rnd = Random(140)
    d, m = 2, 4
    w = Q(1, 8 * m)
    delta = Q(1, 2 * m * (2 * m + 1))
    lam = w * (1 - delta / 10)
    centers = list(product([Q(i, 2 * m) for i in range(1, m + 1)],
                           [Q(i, 2 * m + 1) for i in range(1, m + 1)]))
    V = [16 ** (1 + 2 * d ** 4 * i + i * i) for i in range(d * d)]
    X, alter = [], []
    for v in centers:
        X.extend([v, (v[0] + w, v[1] + w)])
    for i, v in enumerate(centers):
        Y = X.copy()
        Y[2 * i:2 * i + 2] = [(v[0] + w, v[1]), (v[0], v[1] + w)]
        alter.append(Y)
    guards = [[(0, y + h) if i >= d else (y + h, 0)
               for i, y in enumerate(V)] for h in (0, lam)]
    L = X + guards[0]
    R = [Y + guards[1] for Y in alter + [X]]
    grades = set(L).union(*R)
    samples = [(v, (1, 1)) for v in centers]
    for _ in range(240):
        center = rnd.choice(centers)
        p = (center[0] + w / 2, center[1] + w / 2)
        r = rnd.choice([Q(1, 128), Q(1, 2), Q(1) - delta / 12, Q(1),
                        Q(rnd.randint(1, 400), 400), Q(rnd.choice(V), V[-1])])
        samples.append((p, (1, r) if rnd.randrange(2) else (r, 1)))
    for rep, (p, vel) in enumerate(samples):
        births = {v: max((v[i] - p[i]) * vel[i] for i in range(d)) for v in grades}
        left = sorted(births[v] for v in L)
        scores = [max(abs(x - y) for x, y in zip(left, sorted(births[v] for v in Y)))
                  for Y in R]
        assert scores[-1] == lam
        assert sum(z != scores[-1] for z in scores[:-1]) <= 1
        if rep < len(centers):
            assert scores[rep] == w
    print("Immortal guards:", len(centers), "alternatives on", len(samples), "lines")


def check_buckets():
    rnd = Random(54)
    checked = 0
    for h in range(9):
        points = [(rnd.randrange(24), rnd.randrange(24)) for _ in range(64)]
        groups = []
        for axis in [0, 1]:
            group = {}
            for x in sorted({p[axis] for p in points}):
                if not group or x > start + h:
                    start = x
                    k = len(set(group.values()))
                group[x] = k
            groups.append(group)
        for p, q in product(points, repeat=2):
            expected = max(abs(x - y) for x, y in zip(p, q)) <= h
            actual = True
            for x, y, indices in zip(p, q, groups):
                offset = indices[y] - indices[x]
                actual &= abs(offset) <= 1 and offset * (y - x) <= h
            assert expected == actual
            checked += 1
    print("Bucket and one-sided range equivalences:", checked)


def main():
    check_buckets()
    check_free_guards()
    check_probes()
    check_search()
    check_arbitrary_tails()
    check_ru()
    check_rank()
    check_free()
    check_graphs()
    check_gaps()


if __name__ == "__main__":
    main()
