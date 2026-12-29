"""Deterministic finite audits. Run python -B verify.py in this directory."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import inf, lcm

from binary import Binary, image_map, interleaves, interleaving_distance, mul, natural_iso
from windows import (Cell, Graph, Intervals, barcode, breakpoints, check, components,
                     distance, interval_iso, sample)


P, X, Y, Z = (0, 0), (1, 0), (0, 1), (1, 1)
SQUARE = (P, X, Y, Z)
EDGES = ((P, X), (P, Y), (X, Z), (Y, Z))
A, B = ((0, 4), (2, 5)), ((1, 6),)
C = A + ((3, 5),)


def plane(*supports):
    return Intervals((range(3), range(3)), supports)


def fork():
    return plane((P, X, Y), (P,)), plane((P, X), (P, Y))


def slab(module, length):
    return Intervals(((0, length), *module.axes),
                     [[(0, *p) for p in support] for support in module.supports])


def product_pair(length):
    return tuple(slab(barcode(*m), length) for m in (A, B))


def signature(m, n):
    w = distance(m, n)
    e = distance(m, n, ranks_only=True)
    m2, n2 = Binary.from_intervals(m), Binary.from_intervals(n)
    assert distance(m2, n2) == w
    i = interleaving_distance(m2, n2)
    assert e <= w <= i
    return e, w, i


def named_cases():
    cases = [
        ("fork", fork(), (0, Q(1, 2), Q(1, 2))),
        ("A,B", (barcode(*A), barcode(*B)), (1, 2, 2)),
        ("C,B", (barcode(*C), barcode(*B)), (1, Q(3, 2), 2)),
        ("slab 4", product_pair(4), (1, Q(3, 2), 2)),
        ("slab 5", product_pair(5), (1, Q(5, 3), 2)),
        ("slab 6", product_pair(6), (1, 2, 2)),
        ("tail", (barcode((-1, None)), barcode(("1/3", None))), (Q(4, 3),) * 3),
        ("infinite", (barcode((0, None)), barcode()), (inf,) * 3),
    ]
    probes = 0
    for name, (m, n), expected in cases:
        triple = signature(m, n)
        assert triple == expected, (name, triple)
        print(f"{name:10s}   dE={triple[0]}   dW={triple[1]}   dI(F2)={triple[2]}")
        # Test endpoints, interiors and the last unbounded cell separately.
        cuts = breakpoints(m, n)
        tests = cuts + [(a + b) / 2 for a, b in zip(cuts, cuts[1:])] + [cuts[-1] + 1]
        m2, n2 = Binary.from_intervals(m), Binary.from_intervals(n)
        for t in tests:
            assert check(m, n, t, ranks_only=True) == (triple[0] <= t)
            assert check(m, n, t) == check(m2, n2, t) == (triple[1] <= t)
            assert interleaves(m2, n2, t) == (triple[2] <= t)
            probes += 1
    m, n = product_pair(5)
    graph = sample(m, n, Q(3, 2))
    for outer in (0, 1):
        part = Graph([v for v in graph.cells if v.outer == outer], graph.delta, m.d)
        assert components(part, 0) == components(part, 1)
    assert components(graph, 0) != components(graph, 1)
    assert Q(5, 3) not in breakpoints(m, n, (1, 2))
    # Distinct breakpoints closer than a machine float's resolution.
    base, eps = Q(10**60 + 1, 7), Q(1, 10**60 + 7)
    assert signature(barcode((base, base + 1)), barcode((base + eps, base + 1))) == (eps,) * 3
    print(f"Named cases: {probes} shift probes plus the large rational translation.")


# Independent sampling. Work on the exact integer lattice, compare all four
# actual endpoints directly, then search all vertex isomorphisms over F_2.
@cache
def mesh_axis(m, n, delta):
    scale = lcm(*(v.denominator for v in (*m, *n, delta)))
    a = [int(v * scale) for v in m]
    b = [int(v * scale) for v in n]
    h = int(delta * scale)
    grades = range(min(a + b), max(a + b) + 2 * h + 1)
    points = {}
    for o in (0, 1):
        dm, dn = (h, 0) if o == 0 else (0, h)
        for x, y in combinations_with_replacement(grades, 2):
            ends = (x - dm, y + dm, x - dn, y + dn)
            indices = tuple(sum(s <= u for s in axis) - 1
                            for u, axis in zip(ends, (a, a, b, b)))
            points.setdefault((o, *indices), []).append(ends)
    return points


@cache
def mesh_arrow(axis, u, v):
    points = mesh_axis(*axis)
    return any(a <= e and b <= f and c <= g and d <= h
               for a, b, c, d in points[u] for e, f, g, h in points[v])


def active(module, lower, upper):
    return tuple(i for i, s in enumerate(module.supports) if lower in s and upper in s)


def possibilities(left, right):
    # All GL(1,2) and GL(2,2) matrices. Distinct nonzero columns suffice.
    r = len(left)
    assert r == len(right) and r in (1, 2)
    vectors = [set(s) for k in range(1, r + 1) for s in combinations(right, k)]
    return [dict(zip(left, cols)) for cols in permutations(vectors, r)]


def brute_iso(vertices, edges):
    incident = {v: [] for v in vertices}
    for a, b in edges:
        incident[a].append((a, b))
        incident[b].append((a, b))
    order = sorted(vertices, key=lambda x: (len(vertices[x][0]), -len(incident[x])))
    choices = {x: possibilities(*vertices[x]) for x in vertices}
    assigned = {}

    def commutes(a, b):
        if a not in assigned or b not in assigned:
            return True
        return all(column.intersection(vertices[b][1]) == assigned[b].get(key, set())
                   for key, column in assigned[a].items())

    def extend(i):
        if i == len(order):
            return True
        v = order[i]
        for assigned[v] in choices[v]:
            if all(commutes(a, b) for a, b in incident[v]) and extend(i + 1):
                return True
        del assigned[v]
        return False

    return extend(0)


def mesh_check(m, n, t):
    graph = sample(m, n, t)
    axes = tuple((a, b, t) for a, b in zip(m.axes, n.axes))
    vertices = {}
    for o in (0, 1):
        choices = [[k for k in mesh_axis(*axis) if k[0] == o] for axis in axes]
        for key in product(*choices):
            _, ml, mu, nl, nu = zip(*key)
            pair = active(m, ml, mu), active(n, nl, nu)
            if len(pair[o]) > len(pair[1 - o]):
                assert isinstance(graph, Cell)
                return False
            if pair[0] and len(pair[0]) == len(pair[1]):
                vertices[key] = pair
    assert isinstance(graph, Graph)
    keys = [tuple((v.outer, *index) for index in
                  zip(v.left[0], v.right[0], v.left[1], v.right[1])) for v in graph.cells]
    assert len(keys) == len(vertices) and set(keys) == vertices.keys()
    edges = {(u, v) for u, v in permutations(vertices, 2)
             if all(mesh_arrow(axis, a, b) for axis, a, b in zip(axes, u, v))}
    assert edges == {(keys[i], keys[j]) for i, j in graph.arrows()}
    assert edges == {(keys[i], keys[j]) for i in range(len(keys))
                     for j in range(len(keys)) if graph.successors(i) & (1 << j)}
    accepted = brute_iso(vertices, edges)
    assert accepted == (components(graph, 0) == components(graph, 1))
    witness = interval_iso(graph)
    assert (witness is not None) == accepted
    if accepted:
        maps = dict(zip(keys, witness))
        for key, (left, right) in vertices.items():
            assert set(maps[key]) == set(left) and set(maps[key].values()) == set(right)
        for u, v in edges:
            for i, j in maps[u].items():
                assert maps[v].get(i) == (j if j in vertices[v][1] else None)
    return accepted


def mesh_triangles(family, delays):
    delays = list(map(Q, delays))
    tests = {s + t for s, t in product(delays, repeat=2)}
    ok = {(a, b, t): mesh_check(a, b, t) for a, b, t in product(family, family, tests)}
    count = 0
    for a, b, c in product(family, repeat=3):
        for s, t in product(delays, repeat=2):
            if ok[a, b, s] and ok[b, c, t]:
                assert ok[a, c, s + t]
                count += 1
    print(f"d={family[0].d} mesh: {len(ok)} decisions, {count} feasible compositions.")


# All ordered pairs and all ordered triples of two larger interval families.
def deletion(bar):
    return inf if bar[1] is None else Q(bar[1] - bar[0]) / 2


@cache
def match(bars, others):
    if not bars:
        return max(map(deletion, others), default=0)
    a, rest = bars[0], bars[1:]
    answer = max(deletion(a), match(rest, others))
    for i, b in enumerate(others):
        if (a[1] is None) == (b[1] is None):
            cost = max(abs(a[0] - b[0]), abs(a[1] - b[1]) if a[1] is not None else 0)
            answer = min(answer, max(cost, match(rest, others[:i] + others[i + 1:])))
    return answer


def family_triangles(family, bars=None):
    ids = range(len(family))
    table = {}
    strict_rank, strict_upper = 0, 0
    for a, b in product(ids, repeat=2):
        e, w, i = signature(family[a], family[b])
        if bars is not None:
            assert match(bars[a], bars[b]) == i
        table[a, b] = w
        strict_rank += e < w
        strict_upper += w < i
        assert (w == 0) == (a == b)
    for a, b in product(ids, repeat=2):
        assert table[a, b] == table[b, a]
    for a, b, c in product(ids, repeat=3):
        assert table[a, c] <= table[a, b] + table[b, c]
    print(f"d={family[0].d} distances: {len(table)} ordered pairs, {len(ids)**3} triples,"
          f" dE < dW in {strict_rank}, dW < dI in {strict_upper}.")


def interval_families():
    possible = list(combinations(range(4), 2))
    bars = [m for r in range(3) for m in combinations_with_replacement(possible, r)]
    bars += [A, B, C, ((0, None),), ((2, None),), ((0, None), (1, 3)),
             ((-1, Q(2, 3)), (Q(1, 3), Q(7, 3)))]
    family_triangles([barcode(*m) for m in bars], bars)
    connected = [(v,) for v in SQUARE] + list(EDGES) + [(P, X, Y), (X, Y, Z), SQUARE]
    plane_family = [plane()] + [plane(s) for s in connected] + list(fork())
    plane_family += [plane((X, Y, Z), (Z,)), plane((X, Z), (Y, Z))]
    for length in (4, 5, 6):
        plane_family += list(product_pair(length))
    family_triangles(plane_family)


# A separate interleaving audit for arbitrary binary maps on a commuting square.
LATTICE = tuple(product(range(3), repeat=2))


def later(i, k):
    x, y = LATTICE[i]
    return 3 * min(x + k, 2) + min(y + k, 2)


def direct_arrow(square, i, j):
    x, y = (int(a == 2) for a in LATTICE[i])
    u, v = (int(a == 2) for a in LATTICE[j])
    out = 1
    if x < u:
        out *= square[3 if y else 0]
    if y < v:
        out *= square[2 if u else 1]
    return out


@cache
def direct_maps(a, b, k):
    constraints = [(i, j, direct_arrow(a, i, j), direct_arrow(b, later(i, k), later(j, k)))
                   for i, (x, y) in enumerate(LATTICE) for j, (u, v) in enumerate(LATTICE)
                   if x <= u and y <= v and u + v - x - y == 1]
    return [(f, tuple(f[later(i, k)] for i in range(9)))
            for f in product((0, 1), repeat=9)
            if all(s * f[j] == t * f[i] for i, j, s, t in constraints)]


def direct_interleaving(a, b, k):
    ra = [direct_arrow(a, i, later(i, 2 * k)) for i in range(9)]
    rb = [direct_arrow(b, i, later(i, 2 * k)) for i in range(9)]
    return any(all(f[i] * gs[i] == ra[i] and g[i] * fs[i] == rb[i] for i in range(9))
               for (f, fs), (g, gs) in product(direct_maps(a, b, k), direct_maps(b, a, k)))


def squares():
    mods = {a: Binary(((0, 1), (0, 1)), dict.fromkeys(SQUARE, 1),
                      {edge: (v,) for edge, v in zip(EDGES, a)})
            for a in product((0, 1), repeat=4) if a[0] * a[2] == a[1] * a[3]}
    assert len(mods) == 10
    for a, b in product(mods, repeat=2):
        feasible = []
        for k in range(3):
            expected = direct_interleaving(a, b, k)
            assert interleaves(mods[a], mods[b], Q(k, 2)) == expected
            if expected:
                feasible.append(Q(k, 2))
        assert distance(mods[a], mods[b]) <= min(feasible)
    print("Binary squares: 300 interleaving decisions against explicit lattice maps.")


def arms(x, y, z):
    a, b, c, d, e, f = (0, 2), (1, 1), (2, 0), (1, 2), (2, 1), (2, 2)
    return Binary((range(3), range(3)), {a: 1, b: 1, c: 1, d: 2, e: 2, f: 2},
                  {(a, d): (x,), (b, d): (y,), (b, e): (y,), (c, e): (z,),
                   (d, f): (1, 2), (e, f): (1, 2)})


def three_lines():
    labels = [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (1, 2, 3), (3, 1, 2)]
    diagrams = {s: arms(*s) for s in labels}
    for s, t in product(labels, repeat=2):
        m, n = diagrams[s], diagrams[t]
        same = all((s[i] == s[j]) == (t[i] == t[j]) for i, j in combinations(range(3), 2))
        assert distance(m, n, ranks_only=True) == 0
        assert distance(m, n) == interleaving_distance(m, n) == int(not same)
        g = sample(m, n, int(not same))
        iso = natural_iso(m, n, g)
        assert iso is not None
        for i, j in g.arrows():
            a = image_map(m, 0, g.cells[i], g.cells[j])
            b = image_map(n, 1, g.cells[i], g.cells[j])
            assert mul(b, iso[i]) == mul(iso[j], a)
    print("Binary three-line diagrams: 36 ordered pairs and all returned iso equations.")


def change_of_basis():
    # The preferred diagonal completion is singular after the equation
    # G e_1 = e_2. Branching must change the unconstrained second column.
    m, n = (Binary(((0, 1),), {(0,): 1, (1,): 2}, {((0,), (1,)): (x,)})
            for x in (1, 2))
    g = sample(m, n, 0)
    iso = natural_iso(m, n, g)
    assert iso is not None and interleaves(m, n, 0)
    planes = [cols for cols in iso if len(cols) == 2]
    assert len(planes) == 2 and planes[0] == planes[1] and planes[0] in ((2, 1), (2, 3))


def bad_inputs():
    for action in [
        lambda: barcode((0.0, 1)),
        lambda: barcode((2, 2)),
        lambda: plane((P, Z)),
        lambda: check(plane(), plane(), -1),
        lambda: distance(plane(), barcode()),
        lambda: Binary(((0, 1), (0, 1)), dict.fromkeys(SQUARE, 1),
                       {(P, X): (1,), (X, Z): (1,)}),
    ]:
        try:
            action()
        except (TypeError, ValueError):
            continue
        raise AssertionError("malformed input accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O, checks use assertions")
    bad_inputs()
    change_of_basis()
    named_cases()
    mesh_triangles([barcode(*b) for b in [(), ((0, None),), ((1, None),), A, B,
                                        ((0, 2), (1, 3))]], (0, "1/2", 1, "3/2"))
    mesh_triangles([plane(), plane((P,)), *fork(), *product_pair(5)],
                   (0, "1/3", "1/2", 1, "3/2"))
    interval_families()
    squares()
    three_lines()
    print("All finite checks passed.")
