"""Finite audits for Threshold.tex. Run under Python 3.10 or newer."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
import json


def edge(i, j):
    assert i != j
    return (i, j) if i < j else (j, i)


def adjacency(n, edges):
    a = [set() for _ in range(n)]
    for i, j in edges:
        a[i].add(j)
        a[j].add(i)
    return a


def triangles(a):
    return [(i, j, k) for i, row in enumerate(a) for j in sorted(row)
            if j > i for k in sorted(row & a[j]) if k > j]


def automorphisms(a):
    p = {}
    n = len(a)

    def extend():
        if len(p) == n:
            yield tuple(map(p.get, range(n)))
            return
        i = max(set(range(n)) - p.keys(), key=lambda u: len(a[u] & p.keys()))
        for j in set(range(n)) - set(p.values()):
            if len(a[i]) == len(a[j]) and all(
                    (u in a[i]) == (v in a[j]) for u, v in p.items()):
                p[i] = j
                yield from extend()
                del p[i]

    return list(extend())


def profile(a):
    masks = [sum(1 << w for w in row) for row in a]
    counts = [0] * (1 << len(a))
    maxima = [0] * (len(a) + 1)
    for s in range(1, len(counts)):
        x = s & -s
        counts[s] = counts[s - x] + (masks[x.bit_length() - 1] & s).bit_count()
        maxima[s.bit_count()] = max(maxima[s.bit_count()], counts[s])
    return maxima


def bareiss(a):
    """Exact determinant including row swaps."""
    a = [row[:] for row in a]
    sign = den = 1
    n = len(a)
    assert all(len(r) == n for r in a)
    for i in range(n - 1):
        pivot = next((j for j in range(i, n) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[pivot], a[i] = a[i], a[pivot]
            sign *= -1
        x = a[i][i]
        for j in range(i + 1, n):
            y = a[j][i]
            if y == 0 and x == den:
                continue
            for k in range(i + 1, n):
                q, r = divmod(x * a[j][k] - y * a[i][k], den)
                assert r == 0
                a[j][k] = q
        den = x
    return sign * a[-1][-1]


def integral_order(n, graph):
    """Order of H1 via chords of a spanning tree. Assumes a square matrix."""
    a = adjacency(n, graph)
    tree, seen, stack = set(), {0}, [0]
    while stack:
        i = stack.pop()
        for j in sorted(a[i] - seen):
            seen.add(j)
            stack.append(j)
            tree.add(edge(i, j))
    assert len(seen) == n
    chords = {e: i for i, e in enumerate(sorted(graph - tree))}
    f = triangles(a)
    assert len(chords) == len(f)
    m = [[0] * len(f) for e in chords]
    for l, (i, j, k) in enumerate(f):
        for u, v, x in [(i, j, 1), (j, k, 1), (i, k, -1)]:
            if (u, v) in chords:
                m[chords[u, v]][l] = x
    return abs(bareiss(m))


def ring(m, t):
    w = 4 * m
    g = {edge(i, (i + 1) % 4) for i in range(4)}
    for h in range(t):
        offset = 4 + h * w
        for j in range(w):
            g.add(edge(offset + j, offset + (j + 1) % w))
            for k in [j, (j + 1) % w]:
                g.add(edge(offset + j, offset - w + k if h else k % 4))
    apex = 4 + w * t
    g.update((j, apex) for j in range(apex - w, apex))
    return apex + 1, g


def test_graphs():
    g = {edge(i, (i + 1) % 5) for i in range(5)}
    g |= {edge(5 + i, 5 + (i + 1) % 5) for i in range(5)}
    g |= {(5 + i, 10) for i in range(5)}
    g |= {((2 * i + j) % 5, 5 + i) for i in range(5) for j in [-1, 0, 1]}
    orders = []
    for h in [g, g - {(0, 5)} | {(1, 4)}]:
        a = adjacency(11, h)
        assert len(h) == 30 and all(len(a[u] & a[v]) == 2 for u, v in h)
        assert integral_order(11, h) == 2
        assert all(11 * e < 30 * i for i, e in enumerate(profile(a)) if 0 < i < 11)
        # For these matrices Hadamard bounds every minor by 3^10 < 65537.
        # Test final arrival and every possible last-edge deletion.
        for removed in [None, *sorted(h)]:
            remaining = h - {removed}
            basis = {e: i for i, e in enumerate(sorted(remaining))}
            columns = [{basis[i, j]: 1, basis[j, k]: 1, basis[i, k]: -1}
                       for i, j, k in triangles(adjacency(11, remaining))]
            assert len(columns) <= 20
            assert matrix_rank(columns, 65537) - matrix_rank(columns, 2) == (removed is None)
        aut = automorphisms(a)
        orders.append(len(aut))
    assert orders == [10, 8]
    assert (0, 4, 5, 10, 7, 3, 9, 8, 1, 6, 2) in aut
    assert (0, 1, 5, 10, 8, 2, 6, 7, 4, 9, 3) in aut
    assert sum(Fraction(1, a) for a in orders) == Fraction(9, 40)
    # G13 from Espinoza et al., Table 1.
    rows = [(4, 5, 9, 10, 11, 12), (4, 6, 8, 9, 11, 12),
            (5, 7, 8, 9, 10, 12), (6, 7, 8, 10, 11, 12), (8, 10, 12),
            (8, 11, 12), (9, 10, 12), (9, 11, 12), (10, 11), (10, 11)]
    g = {(i, j) for i, row in enumerate(rows) for j in row}
    profiles = {}
    v = 4
    for n in range(13, 18):
        if n == 17:
            _, g = ring(3, 1)
        a = adjacency(n, g)
        profiles[n] = profile(a)
        assert integral_order(n, g) == 3
        assert profiles[n][-1] == 3 * n + 1
        assert all(e <= 3 * i for i, e in enumerate(profiles[n][:-1]))
        if n < 16:
            assert a[0] & a[v] == {10, 12} and (10, 12) not in g
            g = g - {(0, v)} | {(u, n) for u in (0, v, 10, 12)}
            v = n
    assert profiles[13] == [0, 0, 1, 3, 5, 7, 10, 14, 17, 21, 26, 30, 35, 40]
    for m, t in product(range(3, 9), range(1, 4)):
        n, g = ring(m, t)
        assert len(g) == 3 * n + 4 * m - 11 and integral_order(n, g) == m
    return {"aut": orders, "last_edge_checks": 62, "G13_profile": profiles[13],
            "ring_checks": 18}


def test_confidence():
    # Exact C4 audit. Three equiprobable edge states mean x=1/3 and y=2/3.
    edges = list(combinations(range(5), 2))
    copies = {}
    for p in permutations(range(5)):
        cycle = frozenset(edge(p[i], p[(i + 1) % 4]) for i in range(4))
        copies.setdefault(cycle, p[4])
    ordinary = protected = 0
    for state in product(range(3), repeat=10):
        first = {e for e, j in zip(edges, state) if j == 0}
        last = {e for e, j in zip(edges, state) if j < 2}
        match = next((g for g in copies if g <= first), None)
        if match is None:
            continue
        ordinary += 1
        v = copies[match]
        if all(v in e for e in last - match) and all(
                edge(i, v) not in last or edge(j, v) not in last for i, j in match):
            protected += 1
    independent = Fraction(1 + 4 * 2 + 2 * 4, 3**4)
    assert Fraction(protected, ordinary) >= Fraction(1, 9) * independent
    return {"states": 3**10, "ordinary": ordinary, "protected": protected}


def test_circuits():
    # Compute every binary cycle in the complete 2-skeleton on 5 and 6 vertices.
    summaries = {}
    for n in [5, 6]:
        faces = list(combinations(range(n), 3))
        index = {f: i for i, f in enumerate(faces)}
        generators = [sum(1 << index[f] for f in combinations((0, *s), 3))
                      for s in combinations(range(1, n), 3)]
        kernel = [0]
        for x in generators:
            kernel += [y ^ x for y in kernel]
        circuits = []
        histogram = Counter()
        for z in sorted(kernel[1:], key=int.bit_count):
            if any(c & z == c for c in circuits):
                continue
            circuits.append(z)
            support = [t for t in faces if z >> index[t] & 1]
            v = len(set().union(*support))
            e = Counter(pair for t in support for pair in combinations(t, 2))
            assert all(c % 2 == 0 for c in e.values())
            assert 2 * v <= len(support) + 4
            histogram[len(support), v] += 1
        summaries[n] = {"f%d_v%d" % key: count for key, count in sorted(histogram.items())}
        if n != 5:
            continue
        # Check the precise weighted spanner minimax lower witnesses for n=5.
        edge_index = {e: i for i, e in enumerate(combinations(range(n), 2))}
        cols = [sum(1 << edge_index[e] for e in combinations(f, 2)) for f in faces]

        def prices(mask, weights):
            values = {0: 0}
            for i, col in enumerate(cols):
                if mask >> i & 1:
                    for x, val in list(values.items()):
                        new = x ^ col
                        values[new] = min(values.get(new, 10**6), val + weights[i])
            return [values.get(x, 10**6) for x in cols]

        masks = range(1 << len(cols))
        girths = [min((z.bit_count() for z in circuits if z & m == z), default=99)
                  for m in masks]
        extremal = []
        for t in range(1, 8):
            best = max((m for m in masks if girths[m] > t + 1), key=int.bit_count)
            target = prices(best, [1] * len(cols))
            assert max(target) < 99
            for m in masks:
                if m.bit_count() < best.bit_count():
                    assert any(x > t * y for x, y in zip(prices(m, target), target))
            extremal.append(best.bit_count())
        summaries["M_2(5,t)"] = extremal
    return summaries


def presentation(r):
    # Signed integers are one-based symbol labels.
    xs = list(range(1, r + 1))
    zs = list(range(r + 1, 2 * r + 1))
    ds = list(range(2 * r + 1, 3 * r + 1))
    ss = list(range(3 * r + 1, 4 * r + 2))
    fixed = [(u, -v) for u, v in zip(xs, xs[1:])]
    fixed += [(z, x, -x) for x, z in zip(xs, zs)]
    fixed += [(ss[0], xs[0], -xs[0]), (ss[-1], xs[-1], -xs[-1])]
    fixed += [(s, s, -d) for s, d in zip(ss, ds)]
    choices = [(d, y, -s) for x, z, d, s in zip(xs, zs, ds, ss[1:]) for y in (z, x)]
    return fixed + choices, len(fixed)


def selection(r, m, first):
    return set(range(first)) | {first + 2*i + (m >> (r-1-i) & 1) for i in range(r)}


def matrix_rank(columns, p):
    basis = {}
    for column in columns:
        v = {i: x % p for i, x in column.items() if x % p}
        while v:
            x = max(v)
            if x not in basis:
                inv = pow(v[x], -1, p)
                basis[x] = {i: y * inv % p for i, y in v.items()}
                break
            f = v[x]
            for i, y in basis[x].items():
                z = (v.get(i, 0) - f*y) % p
                if z:
                    v[i] = z
                else:
                    v.pop(i, None)
    return len(basis)


def build_selector(r):
    """Build the shared graph with square holes in a subdivided octahedron."""
    records, first = presentation(r)
    count = 4 * (4 * r + 1)
    g = {edge(v, v - v % 4 + (v + 1) % 4) for v in range(count)}
    interiors = []
    base = [tuple(f) for j in (1, 2, 3) for f in combinations(range(6), j)
            if len({i // 2 for i in f}) == j]
    holes = [(0, 2), (1, 4), (3, 5)]
    for rel in records:
        start = count
        nodes = {f: count + i for i, f in enumerate(f for f in base if f not in holes[:len(rel)])}
        count += len(nodes)
        for a, b in combinations(nodes, 2):
            if set(a) < set(b):
                g.add(edge(nodes[a], nodes[b]))
        for (u, v), letter in zip(holes, rel):
            top = [f for f in nodes if len(f) == 3 and {u, v} < set(f)]
            first_top, second_top = sorted(top, key=lambda f: sum((x % 2) for x in f) % 2)
            order = [nodes[(u,)], nodes[first_top], nodes[(v,)], nodes[second_top]]
            # Orient each missing vertex link by its induced boundary direction.
            if (u // 2, v // 2) == (0, 2):
                order.reverse()
            if letter < 0:
                order.reverse()
            for j in range(4):
                if j < 3:
                    other = list(range(count, count + 4))
                    count += 4
                else:
                    x = 4 * (abs(letter)-1)
                    other = list(range(x, x+4))
                for i in range(4):
                    g.add(edge(other[i], other[(i+1) % 4]))
                    g.add(edge(order[i], other[i]))
                    g.add(edge(order[i], other[(i+1) % 4]))
                order = other
        interiors.append(set(range(start, count)))
    return count, g, interiors, first


def test_selector():
    det_count = 0
    for r in range(1, 9):
        rows, first = presentation(r)
        for m in range(1, 2**r):
            relators = []
            for i in sorted(selection(r, m, first)):
                coeffs = [0]*(4*r+1)
                for x in rows[i]:
                    coeffs[abs(x)-1] += 1 if x > 0 else -1
                relators.append(coeffs)
            assert abs(bareiss(relators)) == m
            det_count += 1
    r = 3
    n, graph, interiors, first = build_selector(r)
    tests = 0
    for m in range(1, 2**r):
        choice = selection(r, m, first)
        drop = set().union(*(s for i, s in enumerate(interiors) if i not in choice))
        a = adjacency(n, [e for e in graph if not drop.intersection(e)])
        stack, reached = [0], {0}
        while stack:
            for w in a[stack.pop()] - reached:
                reached.add(w)
                stack.append(w)
        assert len(reached) == n - len(drop)
        edges = {e: i for i, e in enumerate(sorted(e for e in graph if not drop.intersection(e)))}
        f = triangles(a)
        assert all(not (a[i] & a[j] & a[k]) for i, j, k in f)
        boundary = [{edges[i, j]: 1, edges[j, k]: 1, edges[i, k]: -1} for i, j, k in f]
        for p in (2, 3, 5, 7):
            rk = matrix_rank(boundary, p)
            assert len(f) - rk == (m % p == 0), (m, p, len(f), rk)
            assert len(edges) - (n-len(drop)-1) - rk == 3*r+3 + (m % p == 0)
            tests += 1
    return {"binary_determinants": det_count, "template_vertices": n,
            "template_edges": len(graph), "field_homology_tests": tests}


def test_rank_loss():
    # On each 4-set test whether every deletion of one face leaves rank >= 2.
    out = {}
    for r in (2, 3):
        n, k = 5, 4
        faces = list(combinations(range(n), r))
        ridges = {s: i for i, s in enumerate(combinations(range(n), r-1))}
        columns = [{ridges[t[:i] + t[i+1:]]: (-1)**i for i in range(r)} for t in faces]
        local = [sum(1 << j for j, t in enumerate(faces) if set(t) <= set(s))
                 for s in combinations(range(n), k)]
        size = 1 << len(columns)
        # Since every obstruction has rank at most 1, minors of size 2 suffice.
        # A prime > r suffices as a characteristic-zero proxy at this cutoff.
        ranks = []
        for prime in (2, 3, 101):
            table = [matrix_rank([c for i, c in enumerate(columns) if x >> i & 1], prime)
                     for x in range(size)]
            ranks.append(table)
        failed = set()
        for t in local:
            for x in range(size):
                sample = t & x
                erased = [sample] + [sample ^ (1 << i) for i in range(len(columns))
                                     if sample >> i & 1]
                direct = any(tab[e] <= 1 for e in erased for tab in ranks)
                closures = [sum(1 << i for i in range(len(columns)) if t >> i & 1
                                and tab[(1 << j) | (1 << i)] == 1)
                            for tab in ranks for j in range(len(columns)) if t >> j & 1]
                assert direct == any((sample & ~f).bit_count() <= 1 for f in closures)
                if direct:
                    failed.add(x)
        pivotal = sum(sum((x | (1 << i)) not in failed for i in range(len(columns)))
                      for x in failed)
        assert 0 < len(failed) < size and 0 < pivotal <= comb(k, r) * len(failed)
        out[str(r)] = {"masks": size, "successes": size-len(failed), "pivotal": pivotal}
    return out


if __name__ == "__main__":
    assert __debug__, "Use ordinary Python without -O."
    print(json.dumps(dict(graphs=test_graphs(), masks=test_confidence(),
                          circuits=test_circuits(), selector=test_selector(),
                          robust=test_rank_loss()), indent=2))
