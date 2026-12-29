"""Finite arithmetic checks for Extension.tex. Run with Python 3.10 or newer.

These are small checks of individual identities. No asymptotic graph or
randomness limit, external theorem or arbitrary decoder is certified.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def report(description, cases):
    print(f"{description:<52} {cases:>7,d}")


def falling(n, k):
    return prod(n - i for i in range(k))


def typed_permutations():
    """Exhaust exact prescribed-pair probabilities for two contingency tables."""
    cases = 0
    # Table entries are prescribed counts, not probabilities.
    for table in [((2, 1), (1, 2)), ((1, 1, 0), (1, 0, 1), (0, 1, 1))]:
        m = sum(table[0])
        labels = [i for i in range(len(table)) for _ in range(m)]
        n = len(labels)
        edges = lambda p: Counter((labels[i], labels[j]) for i, j in enumerate(p))
        target = Counter({(i, j): val for i, row in enumerate(table)
                          for j, val in enumerate(row) if val})
        permitted = [p for p in permutations(range(n)) if edges(p) == target]
        assert permitted
        for p in permitted:
            reverse = tuple(p.index(i) for i in range(n))
            assert edges(p) + edges(reverse) == Counter({ij: 2*v for ij, v in target.items()})
        for length in (1, 2, 3):
            for domains in combinations(range(n), length):
                histogram = Counter(tuple(p[d] for d in domains) for p in permitted)
                for images in permutations(range(n), length):
                    types = Counter((labels[d], labels[i]) for d, i in zip(domains, images))
                    rows = Counter(labels[d] for d in domains)
                    cols = Counter(labels[i] for i in images)
                    ratio = F(prod(falling(table[a][b], e) for (a, b), e in types.items()),
                              prod(falling(m, e) for e in (*rows.values(), *cols.values())))
                    assert ratio == F(histogram[images], len(permitted))
                    cases += 1
    report("Typed permutation probabilities", cases)


def distances(adjacency, x):
    queue = deque([x])
    ds = {x: 0}
    while queue:
        y = queue.popleft()
        for z in adjacency[y]:
            if z not in ds:
                ds[z] = ds[y] + 1
                queue.append(z)
    return ds


def parity_cover():
    """A square graph, all sheets, with explicit connected components."""
    size = 4
    points = list(product(range(size), range(1 << size)))
    adj = {x: [] for x in points}
    for x, s in points:
        i = (x - 1) % size
        adj[x, s] = [((x + 1) % size, s ^ (1 << x)), (i, s ^ (1 << i))]
    ds = {x: distances(adj, x) for x in points}
    comp = {x: min(ds[x]) for x in points}
    assert len(set(comp.values())) == 8
    sigma = F(3, 4)
    tau2 = {}
    cases = 0
    for x, y in product(points, repeat=2):
        different = (x[1] ^ y[1]).bit_count()
        same = y in ds[x]
        if same and different < size:
            assert different == ds[x][y]
        tau2[x, y] = 4 * (1 - sigma**different) if same else F(4)
        assert (tau2[x, y] == 0) == (x == y)
        assert tau2[x, y] >= (x != y)
        for t in range(1 << size):
            p, q = (x[0], x[1] ^ t), (y[0], y[1] ^ t)
            assert (comp[p] == comp[q]) == same
            assert (p[1] ^ q[1]).bit_count() == different
            cases += 1
    report("Parity cover, distances and deck symmetries", cases)
    components = sorted(set(comp.values()))[:2]
    sample = [x for c in components for x in sorted(ds[c])[:4]]
    return sample, comp, tau2


def rank_cuts():
    """Weighted bits for a small normalized label and private cover metric."""
    sample, comp, tau2 = parity_cover()
    component_index = {c: i for i, c in enumerate(sorted({comp[x] for x in sample}))}
    R2, P2, D2 = F(4), F(16), F(20)
    sigma = F(3, 4)
    # k=1, M=8, b=2. Labels are positions around a short cycle.
    windows = {x: {x[0], x[0] + 1} for x in sample}
    cuts = []
    for slot in range(8):
        cuts.append((P2 / 4, {x for x in sample if slot in windows[x]}))
    separate = cuts.copy()
    for xi in product((-1, 1), repeat=2):
        for psi in product((-1, 1), repeat=4):
            prob = F(1, 4) * prod((1 + z * sigma) / 2 for z in psi)
            active = {x for x in sample
                      if xi[component_index[comp[x]]]
                      * prod(psi[i] for i in range(4) if (x[1] >> i) & 1) == 1}
            cuts.append((2 * R2 * prob, active))
            for component in component_index:
                separate.append((2 * R2 * prob, {x for x in active if comp[x] == component}))
    W = P2 / 2 + R2
    for x in sample:
        assert sum(w for w, active in cuts if x in active) == W
    within = {}
    for x, y in product(sample, repeat=2):
        d2 = P2 / 4 * len(windows[x] ^ windows[y]) + tau2[x, y]
        within[x, y] = d2
        assert d2 == sum(w for w, active in cuts if (x in active) != (y in active))
    cases = len(within)
    # The tail of a finite list of nested common-slot readings is consolidated.
    scales2 = [F(1, 100**j) for j in range(1, 5)]
    radii2 = [4 * D2 * s for s in scales2] + [F(0)]
    all_points = [None, *product(range(4), sample)]
    slots = []
    for j, s in enumerate(scales2):
        for w, active in cuts:
            slots.append((s * w, {(j, x) for x in active}))
        slots.append((radii2[j] / 2 - s * W, {(j, x) for x in sample}))
        slots.append(((radii2[j] - radii2[j + 1]) / 2,
                      {(i, x) for i in range(j + 1) for x in sample}))
    for x, y in product(all_points, repeat=2):
        if x == y:
            expected = 0
        elif x is None or y is None:
            expected = radii2[(x or y)[0]]
        elif x[0] == y[0]:
            expected = scales2[x[0]] * within[x[1], y[1]]
        else:
            expected = radii2[min(x[0], y[0])]
        observed = sum(w for w, active in slots if (x in active) != (y in active))
        assert observed == expected
        cases += 1
    report("Weighted rank cuts, nested levels and crossings", cases)
    # Auxiliary squared metric and the separate-component binary representation.
    auxiliary = {(x, y): sum(w for w, active in separate if (x in active) != (y in active))
                 for x, y in product(sample, repeat=2)}
    for i in within:
        assert within[i] <= auxiliary[i] <= 2 * within[i]
        assert auxiliary[i] == within[i] + R2 * int(comp[i[0]] != comp[i[1]])
    changes = (lambda t: t, lambda t: min(3, t), lambda t: -(-t // 3),
               lambda t: F(t) / (1 + t))
    cases = 0
    for change in changes:
        for x, y, z in product(sample, repeat=3):
            assert change(within[x, y]) <= change(auxiliary[x, y]) <= 2 * change(within[x, y])
            for table in (within, auxiliary):
                assert change(table[x, z]) <= change(table[x, y]) + change(table[y, z])
                cases += 1
    report("Squared metric and admissible distance changes", cases)


def reversible_walks():
    """Check decimated compatibility bounds on a small lazy cycle."""
    n = 7
    def advance(x):
        return [x[(i-1) % n] + 2*x[i] + x[(i+1) % n] for i in range(n)]
    def compatible(i, target):
        return (i - target) % n in (0, 1, n-1)
    law = [1, *([0] * (n-1))]
    for _ in range(3):
        law = advance(law)
    bound = max(sum(law[i] for i in range(n) if compatible(i, j)) for j in range(n))
    assert bound < 4**3
    cases = 0
    # A prefix distribution has denominator 4^length.
    def extend(v, length):
        nonlocal cases
        assert sum(v) <= bound**(length // 3) * 4**(length % 3)
        cases += 1
        if length == 6 or not any(v):
            return
        nxt = advance(v)
        for target in range(n):
            extend([u if compatible(i, target) else 0 for i, u in enumerate(nxt)],
                   length+1)
    extend([1, *([0] * (n-1))], 0)
    report("Subsampled walk compatibility bounds", cases)


def continuation():
    """Every compatibility matrix and every undirected reflexive state graph."""
    # A loop at 0 and parallel edges elsewhere. Each incidence has its own reverse.
    edges = [(0, 0), (0, 1), (0, 1), (1, 2), (2, 0)]
    ins = [e for a, b in edges for e in [(a, b), (b, a)]]
    directions = {x: [i for i, (u, v) in enumerate(ins) if u == x] for x in range(3)}
    n = 3
    pairs = list(combinations(range(n), 2))
    cases = 0
    for bits in range(1 << len(pairs)):
        steps = {(i, i) for i in range(n)}
        for t, (i, j) in enumerate(pairs):
            if bits >> t & 1:
                steps.update(((i, j), (j, i)))
        for mask in range(1 << (n * n)):
            valid = lambda x, j: (mask >> (x * n + j)) & 1
            rec = {(e, j): 0 for e in range(len(ins)) for j in range(n)}
            for _ in range(4):
                prev = rec.copy()
                for e, (x, y) in enumerate(ins):
                    for j in range(n):
                        opts = [1 + max(prev[f, k] for f in directions[y] if f != e ^ 1)
                                for a, k in steps if a == j and valid(y, k)]
                        rec[e, j] = max(opts, default=0) if valid(x, j) else 0
            exc = set()
            for x in directions:
                for j in range(n):
                    best = max(rec[e, j] for e in directions[x])
                    winning = [e for e in directions[x] if rec[e, j] == best]
                    if best == 4:
                        exc.update((e, j) for e in directions[x])
                    elif len(winning) == 1:
                        exc.add((winning[0], j))
            for e, (x, y) in enumerate(ins):
                for j, k in steps:
                    if valid(x, j) and valid(y, k):
                        assert (e, j) in exc or (e ^ 1, k) in exc
                        cases += 1
    report("Continuation implications with repeated incidences", cases)


def signed_rows():
    """Signed affine rows of ranks at most two, using exact variation bounds."""
    rows = [[a + c * b for a, b in zip((3, -2, 2, -2), (2, 4, -1, -5))]
            for c in range(-4, 5)]
    assert all(sum(row) == 1 for row in rows)
    cases = 0
    for mask in range(1, 1 << len(rows)):
        chosen = [v for i, v in enumerate(rows) if (mask >> i) & 1]
        V = max(sum(map(abs, v)) for v in chosen)
        dim = min(2, len(chosen))
        assert sum(max(map(abs, col)) for col in zip(*chosen)) <= dim * V
        # Evaluation at the first point has zero anchored coordinate.
        for row in chosen:
            norm = max(abs(sum(c * z for c, z in zip(row, (0, *tail))))
                       for tail in product((-1, 0, 1), repeat=3)
                       if max(0, *tail) - min(0, *tail) <= 1)
            assert sum(map(abs, row)) <= 1 + 2 * norm
            cases += 1
    report("Signed row, mass and anchored variation bounds", cases)


def cube():
    cases = 0
    for h in range(1, 7):
        vertices = list(product((0, 1), repeat=h))
        d = lambda x, y: sum(a != b for a, b in zip(x, y))
        observations = {x: [d(x, z) for z in vertices] + list(x) for x in vertices}
        for x, y in product(vertices, repeat=2):
            assert d(x, y) == max(abs(a - b) for a, b in zip(observations[x], observations[y]))
            cases += 1
        for theta in (F(0), F(1, 8), F(1, 3), F(3, 7)):
            B = {x: [theta + (1 - 2 * theta) * a for a in x] for x in vertices}
            for x in vertices:
                antipode = tuple(1 - a for a in x)
                assert sum(abs(u - a) for u, a in zip(B[x], x)) == theta * h
                assert sum(abs(u - v) for u, v in zip(B[x], B[antipode])) == (1 - 2 * theta) * h
                cases += 1
    report("Hamming slots and the affine decoder", cases)


def square_readings():
    """Exact line restrictions and bottleneck distances on separated slots."""
    centres = [(-9, 9), (0, 0), (9, -9)]
    radii = list(product(range(4), repeat=len(centres)))

    def restrict(data, origin, direction):
        result = []
        for centre, radius in zip(centres, data):
            start = max(F(c - radius - p, v) for c, p, v in zip(centre, origin, direction))
            end = min(F(c + radius - p, v) for c, p, v in zip(centre, origin, direction))
            if end > start:
                result.append((start, end))
        assert len(result) <= 1
        return result

    def cost(x, y):
        delete = max(((q - p) / 2 for p, q in x + y), default=F(0))
        return min(delete, max(abs(a - b) for a, b in zip(x[0], y[0]))) if x and y else delete

    def distance(x, y):
        return max(abs(a - b) for a, b in zip(x, y))

    for data in radii:
        recovered = [sum(r > t for t in (F(1, 2), F(3, 2), F(5, 2))) for r in data]
        assert tuple(recovered) == data
    lines = [(c, (1, 1)) for c in centres]
    lines += [((0, b), v) for b in (-12, -4, 0, 4, 12)
              for v in ((1, 1), (2, 1), (1, 2))]
    tables = [{x: restrict(x, p, v) for x in radii} for p, v in lines]
    cases = 0
    for x, y in combinations(radii, 2):
        values = [cost(tab[x], tab[y]) for tab in tables]
        assert max(values[:3]) == max(values) == distance(x, y)
        cases += len(values)
    report("Line restrictions and single-bar comparisons", cases)


def disk_patch():
    """Check the strip interpolation and sublevel components of a disk patch."""
    def local(r, q, v):
        t = abs(q)
        if t > r:
            answer = (t, -t)
        elif t >= v * r:
            answer = (r, r - 2 * t)
        else:
            answer = (r * (1 - 2 * v) + 2 * t, r * (1 - 2 * v))
        return answer[::-1] if q < 0 else answer
    cases = 0
    radii = [F(i, 16) for i in range(7)]
    for r, s in combinations(radii, 2):
        maximum = F(0)
        for x, y in product(range(-8, 9), range(9)):
            q, v = F(x, 16), F(y, 8)
            gap = max(abs(a - b) for a, b in zip(local(r, q, v), local(s, q, v)))
            maximum = max(maximum, gap)
            assert gap <= s - r
            cases += 1
        assert maximum == s - r
    # Vertices consist of the root, lower left, lower centre, lower right,
    # upper left, upper centre and upper right. Every triangle is graded by
    # a chain, so the graph of active vertices gives the components.
    triangles = [(0, 1, 2), (0, 2, 3), (1, 2, 4), (2, 4, 5), (2, 5, 6), (2, 3, 6)]
    for r in radii[1:]:
        grades = [(F(-1, 2), F(-1, 2))]
        grades += [local(r, q, v) for v in (0, 1) for q in (-r, 0, r)]
        for triangle in triangles:
            for i, j in combinations(triangle, 2):
                assert (grades[i][0] - grades[j][0]) * (grades[i][1] - grades[j][1]) >= 0
        for a, b in product([F(i, 16) for i in range(-8, 9)], repeat=2):
            graph = {i: [] for i, (x, y) in enumerate(grades) if x <= a and y <= b}
            for triangle in triangles:
                for i, j in combinations(triangle, 2):
                    if i in graph and j in graph:
                        graph[i].append(j)
                        graph[j].append(i)
            outside = set(graph) - distances(graph, 0).keys()
            assert (outside == {5}) == (-r <= a < r and -r <= b < r)
            assert outside.issubset({5})
            cases += 1
    report("Disk interpolation and patch sublevels", cases)


def inverse_modulus():
    """Monotone interpolation for the concave modulus sqrt(t)."""
    knots = [F(i, 16) for i in (0, 1, 4, 9, 16)]
    def weights(v):
        for i, t in enumerate(knots):
            if v == t:
                return [F(k == i) for k in range(len(knots))]
            if v < t:
                p = (v - knots[i-1]) / (t - knots[i-1])
                return [p if k == i else 1 - p if k == i-1 else F(0)
                        for k in range(len(knots))]
        raise AssertionError
    cases = 0
    grid = [F(i, 64) for i in range(65)]
    for a, b in combinations(grid, 2):
        wa, wb = weights(a), weights(b)
        assert all(sum(wa[:i]) >= sum(wb[:i]) for i in range(6))
        mean_gap = sum(k * (v - u) for k, u, v in zip(knots, wa, wb))
        assert mean_gap == b - a
        # The sample values i/4 at i^2/16 have this modulus.
        value_gap = sum(F(i, 4) * (v - u) for i, (u, v) in enumerate(zip(wa, wb)))
        assert value_gap**2 <= mean_gap
        cases += 1
    report("Monotone interpolation on real gaps", cases)


def sparse_rounding():
    """Product TV control at angles with rational squared sines."""
    probabilities = {F(0): F(0), F(1, 3): F(1, 4), F(1, 2): F(1, 2), F(2, 3): F(3, 4)}
    alphabet = (F(-1, 3), F(0), F(1, 3), F(1, 2), F(2, 3), F(1))
    laws = {}
    for x in product(alphabet, repeat=3):
        if sum(u != 0 for u in x) > 2:
            continue
        options = []
        for u in x:
            lo = u // 1
            p = probabilities[u - lo]
            options.append([(lo, 1-p), (lo+1, p)] if p else [(lo, 1-p)])
        laws[x] = {tuple(i for i,p in v): prod(p for i,p in v) for v in product(*options)}
        assert sum(laws[x].values()) == 1
    cases = 0
    for x, y in combinations(laws, 2):
        d = max(abs(a-b) for a,b in zip(x, y))
        tv = sum(abs(laws[x].get(z, 0) - laws[y].get(z, 0))
                 for z in set(laws[x]) | set(laws[y])) / 2
        assert tv**2 <= 10 * d**2  # s=2, pi^2 < 10
        cases += 1
    report("Sparse grid rounding and product variation", cases)


if __name__ == "__main__":
    typed_permutations()
    rank_cuts()
    reversible_walks()
    continuation()
    signed_rows()
    cube()
    square_readings()
    disk_patch()
    sparse_rounding()
    inverse_modulus()
    print("All finite checks passed. The limit arguments require the written proof.")

