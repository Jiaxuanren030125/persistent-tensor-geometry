"""Finite checks accompanying CupWidth.tex. Python 3.10+ standard library.

Use integers as vectors over F_2, with bit i the i-th coordinate. This checks
small cases only. No differential-geometric or interleaving theorem is inferred.
"""
from itertools import combinations, product
from fractions import Fraction as Q
from math import pi


class Span:
    def __init__(self, rows=()):
        self.pivots = {}
        for x in rows:
            self.add(x)

    def reduce(self, x):
        while x:
            pivot = self.pivots.get(x.bit_length())
            if pivot is None:
                break
            x ^= pivot
        return x

    def add(self, x):
        x = self.reduce(x)
        if x:
            self.pivots[x.bit_length()] = x

    def __len__(self):
        return len(self.pivots)


def subspaces(n):
    start = frozenset([0])
    queue, seen = [start], {start}
    for sub in queue:
        for x in range(1, 1 << n):
            step = sub.union(x ^ y for y in sub)
            if step not in seen:
                seen.add(step)
                queue.append(step)
    return queue


def dim(space):
    size = len(space)
    assert size > 0 and size & (size - 1) == 0
    return size.bit_length() - 1


def wedge(x, y):
    return sum(((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1) << k
               for k, (i, j) in enumerate(combinations(range(4), 2)))


def check_alternating():
    subs = subspaces(4)
    assert len(subs) == 67
    basis = [1, 2, 4, 8]
    wedges = [[wedge(x, y) for y in range(16)] for x in range(16)]
    # Order of coordinates is 12, 13, 14, 23, 24, 34.
    relation = 1 | (1 << 5)
    assert all(relation not in row for row in wedges)
    kernel = frozenset([0, 4, 8, 12])
    scalar_ok = 0
    for mask in range(64):
        table = [[(mask & w).bit_count() % 2 for w in row] for row in wedges]
        rad = frozenset(x for x in range(16) if not any(table[x][b] for b in basis))
        g = (4 - dim(rad)) // 2
        iso = [v for v in subs if all(not table[x][y] for x in v for y in v)]
        for n in subs:
            d = dim(n) - dim(n & rad)
            predicted = 4 - dim(n) - max(0, g - d)
            observed = max(dim(v) - dim(v & n) for v in iso)
            assert observed == predicted
            if n == kernel and (mask & relation).bit_count() % 2 == 0:
                assert observed == 2
                scalar_ok += 1
    assert scalar_ok == 32
    print("F2 alternating formula: 64 forms x 67 kernels, all 32 quotient slices pass")
    for p in [2, 3, 5]:
        lifts, indiv = [], set()
        for a, b, c, d in product(range(p), repeat=4):
            # Lifts (1,0,a,b), (0,1,c,d). The last functional is w12 - w34.
            row = (c, d, -a % p, -b % p, (1 - a*d + b*c) % p)
            assert any(row)
            lifts.append(row)
        for scalar in product(range(p), repeat=5):
            possible = any(sum(x*y for x, y in zip(scalar, row)) % p == 0
                           for row in lifts)
            assert possible
            indiv.add(scalar)
        print(f"F{p} simultaneous lifting: {len(lifts)} sections all fail, "
              f"{len(indiv)} scalar tests individually pass")
    # In one base component the 2-form values are the two within-pair wedges.
    iso = [v for v in subs if all(not (wedges[x][y] & relation) for x in v for y in v)]
    bad, good = frozenset([0, 1, 2, 3]), frozenset([0, 1, 4, 5])
    assert [max(dim(s & v) for v in iso) for s in [bad, good]] == [1, 2]
    print("Corner on four axes: maximal lift dimensions 1 and 2 over F2")


def within(p, q, r):
    return all(abs(x-y) <= r for x, y in zip(p, q))


def graph(points, radius):
    pts = sorted(points)
    adj = [{j for j in range(i+1, len(pts)) if within(pt, pts[j], radius)}
           for i, pt in enumerate(pts)]
    edges = {(i, j): k for k, (i, j) in enumerate(
        (i, j) for i, neighbors in enumerate(adj) for j in sorted(neighbors))}
    return pts, adj, edges


def boundary(edge_map, i, j, k):
    return (1 << edge_map[i, j]) ^ (1 << edge_map[i, k]) ^ (1 << edge_map[j, k])


def low_betti(points, radius, check_cup=False, check_shell=False):
    """Clique complex through tetrahedra. Homology through H2 suffices."""
    pts, adj, edges = graph(points, radius)
    d1 = Span((1 << i) ^ (1 << j) for i, j in edges)
    triangles = {(i, j, k): t for t, (i, j, k) in enumerate(
        (i, j, k) for i, j in edges for k in sorted(adj[i] & adj[j]))}
    d2 = Span(boundary(edges, *t) for t in triangles)
    d3 = Span()
    cups = [0] * 4
    if check_cup:
        coboundaries = [0] * len(edges)
        cocycles = [0, 0]
        for (i, j), eid in edges.items():
            for w in range(2):
                a, b = pts[i][2*w:2*w+2], pts[j][2*w:2*w+2]
                if {a, b} == {(2, 0), (3, 0)}:
                    cocycles[w] |= 1 << eid
        for (i, j, k), tid in triangles.items():
            b = boundary(edges, i, j, k)
            for a in cocycles:
                assert not (a & b).bit_count() % 2
            for edge in combinations((i, j, k), 2):
                coboundaries[edges[edge]] |= 1 << tid
            for idx, (a, b) in enumerate(product(cocycles, repeat=2)):
                if (a >> edges[i, j]) & (b >> edges[j, k]) & 1:
                    cups[idx] |= 1 << tid
        cob = Span(coboundaries)
        assert len(cob) == len(d2)
        assert not cob.reduce(cups[0]) and not cob.reduce(cups[3])
        assert cob.reduce(cups[1]) and not cob.reduce(cups[1] ^ cups[2])
    if check_shell:
        idx = {pt: i for i, pt in enumerate(pts)}
        cycle, bd = 0, 0
        for axis in range(3):
            for side, x, y in product([0, 3], range(3), range(3)):
                quad = []
                for x1, y1 in [(x, y), (x+1, y), (x+1, y+1), (x, y+1)]:
                    v = [x1, y1]
                    v.insert(axis, side)
                    quad.append(idx[tuple(v)])
                for tri in [quad[:3], [quad[0], quad[2], quad[3]]]:
                    ordered = tuple(sorted(tri))
                    cycle ^= 1 << triangles[ordered]
                    bd ^= boundary(edges, *ordered)
        assert bd == 0 and d3.reduce(cycle)
    for i, j, k in triangles:
        for l in adj[i] & adj[j] & adj[k]:
            b = sum(1 << triangles[t] for t in combinations((i, j, k, l), 3))
            d3.add(b)
            if check_cup:
                assert all((b & c).bit_count() % 2 == 0 for c in cups)
    return (len(pts)-len(d1), len(edges)-len(d1)-len(d2),
            len(triangles)-len(d2)-len(d3))


def axis_images(points, r, loop):
    pts, adj, edges = graph(points, r)
    idx = {p: i for i, p in enumerate(pts)}
    d1 = Span((1 << i) ^ (1 << j) for i, j in edges)
    d2 = Span(boundary(edges, i, j, k) for i, j in edges for k in adj[i] & adj[j])
    axis_cycles = []
    for w in range(2):
        path = [idx[(0, 0)*w + v + (0, 0)*(1-w)] for v in loop]
        cycle = sum(1 << edges[tuple(sorted(e))]
                    for e in zip(path, path[1:] + path[:1]))
        axis_cycles.append(d2.reduce(cycle))
    # First nonzero leading bit suffices for a membership test. For independence
    # of the two classes, reduce their difference against the original subspace.
    if all(axis_cycles):
        assert d2.reduce(axis_cycles[0] ^ axis_cycles[1])
    return (len(pts)-len(d1), len(edges)-len(d1)-len(d2),
            [int(bool(x)) for x in axis_cycles])


def check_geometry():
    h, L = 2, 6
    loop = ([(x, 0) for x in range(L)] + [(L, y) for y in range(L)] +
            [(x, L) for x in range(L, 0, -1)] + [(0, y) for y in range(L, 0, -1)])
    V = set(loop)
    I = set(product(range(h, L-h+1), repeat=2))
    cross = lambda a, b: {x+y for x in a for y in b}
    torus = cross(V, V)
    assert len(torus) == 576
    assert low_betti(torus, 1, True) == (1, 2, 1)
    assert low_betti(cross(I, V), 1) == (1, 1, 0)
    assert low_betti(cross(I, I), 1) == (1, 0, 0)
    print("F2 Rips low scale: 576-vertex torus Betti (1,2,1), "
          "cup xy=yx nonzero, squares zero, off-base Betti checked")
    for full in product([0, 1], repeat=2):
        axes = [V | I if fill else V for fill in full]
        points = cross(axes[0], {(0, 0)}) | cross({(0, 0)}, axes[1])
        for r in range(1, L+1):
            expect = [int(r < (h if fill else L)) for fill in full]
            comps = 1 + (sum(full) if r < h else 0)
            assert axis_images(points, r, loop) == (comps, sum(expect), expect)
    print("F2 axis restrictions: all 4 cap masks x 6 integer scales")
    Y = [p for p in product(range(4), repeat=3) if min(p) == 0 or max(p) == 3]
    assert len(Y) == 56
    assert all(low_betti(Y, r, check_shell=True) == (1, 0, 1) for r in [1, 2])
    print("F2 56-point cube shell: a common nonbounding cycle at Rips scales 1 and 2")


def check_chambers():
    # Chamber (sample mode B=0/J=1, discrete/low/middle/final).
    cells = list(product(range(2), range(4)))
    theta = [0, 2, 1, 3]
    def active(node, variant):
        j, t = node
        if t == 1:
            return set(range(8 if j else 4))
        return ({0, 1+variant} if t == 2 and not j else set())

    def orientation(node, x, y):
        if node == (1, 1) and x < 4 and y < 4 and x ^ y == 1:
            return x // 2
        return None

    def perm(x, change_base):
        return theta[x] if change_base and x < 4 else (4+theta[x-4] if x >= 4 else x)

    def check(nodes, change_base, ring):
        for node in nodes:
            basis = active(node, 0)
            assert {perm(x, change_base) for x in basis} == active(node, 1)
            if ring:
                for x, y in product(basis, repeat=2):
                    assert orientation(node, x, y) == orientation(
                        node, perm(x, change_base), perm(y, change_base))
            for other in nodes:
                if all(a <= b for a, b in zip(node, other)):
                    for x in active(other, 0):
                        assert (x in basis) == (perm(x, change_base) in active(node, 1))
    check(cells, True, False)
    for level in range(4):
        chain = [(0, i) for i in range(level+1)] + [(1, i) for i in range(level, 4)]
        check(chain, (1, 1) not in chain, True)
    print("Eight chambers: compatible linear relabeling and all 4 maximal chains over F2")


def check_pyramids():
    # A four-label complete metric with integer distances 1,...,4.
    pairs = list(combinations(range(4), 2))
    count = 0
    for arr in product(range(1, 5), repeat=6):
        d = [[0] * 4 for _ in range(4)]
        for v, (i, j) in zip(arr, pairs):
            d[i][j] = d[j][i] = v
        if any(d[i][j] > d[i][k]+d[k][j] for i, j in pairs for k in range(4)):
            continue
        b, D = min(arr), max(arr)
        if D == b:
            continue
        # All computations in units of 1/8.
        for scale in [0, 1, 2, 3, 4]:
            w = 2 * scale * (D-b)
            delta = (8*(D-b) - w) // 2
            c = 8*b + delta
            boxes = [[(max(0, 2*scale*(v-b)), min(w, 2*scale*v))
                      for v in row] for row in d]
            assert all(0 <= y-x <= min(c, w) for box in boxes for x, y in box)
            errors = []
            for i, j in pairs:
                gap = max(max(0, a-d1, c1-b1)
                          for (a, b1), (c1, d1) in zip(boxes[i], boxes[j]))
                errors.append(c+gap-8*d[i][j])
                assert gap == 2*scale*(d[i][j]-b)
            assert max(errors) == delta and min(errors) == -delta
            count += 1
    print(f"Marked pyramid distances: {count} nonconstant metric/width cases")


def graph_circumradii(n, edges, labels):
    # On an open edge of an integer graph the endpoint routes have slopes +1
    # and -1. The maximum of label distances has breakpoints at half-units.
    inf = 10**8
    d = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    for u, v, l in edges:
        d[u][v] = d[v][u] = l
    for k, i, j in product(range(n), repeat=3):
        d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    rows = [[min(2*d[u][i]+step, 2*d[v][i]+2*l-step) for i in labels]
            for u, v, l in edges for step in range(2*l+1)]
    return {S: min(max(row[i] for i in S) for row in rows)
            for r in range(2, len(labels)+1) for S in combinations(range(len(labels)), r)}


def check_cech():
    cycle = [(i, (i+1) % 5, l) for i, l in enumerate([2, 4, 2, 6, 2])]
    rho = graph_circumradii(5, cycle, range(5))
    assert all(v % 2 == 0 for v in rho.values())
    for delta in range(4):
        edges = [(i, 5+j, rho[S]//2 + delta) for j, S in enumerate(rho) for i in S]
        target = graph_circumradii(5+len(rho), edges, range(5))
        assert all(rho[S] <= target[S] <= rho[S]+2*delta for S in rho)
        assert all(target[S] == rho[S]+2*delta for S in rho if len(S) == 2)
    print("Cech incidence graph: all 26 nonsingletons at four shifts, continuous edge centers")


def check_spectral_identities():
    # Rational identities include negative beta. They do not prove existence.
    for j in range(1, 120):
        theta = Q(j, 20)
        beta = 4/theta - 1
        alpha, gamma = (1+2*beta)/(1+beta), (1+3*beta)/(1+2*beta)
        assert gamma > 0 and alpha > Q(1, 2) and beta > Q(-1, 3)
        assert alpha/(2*alpha-1) == 1/gamma == (8-theta)/(12-2*theta)
        assert (1+beta)*theta*theta/4 == theta
        for s, t in product(range(-2, 3), repeat=2):
            x, y = Q(s), Q(t)
            lhs = beta*x*x + (x+y)**2/2 - (gamma-1)*y*y
            assert lhs == (beta+Q(1, 2))*(x+y/(1+2*beta))**2 >= 0
            lhs = beta*x*x + y*y - (alpha-1)*(x-y)**2
            assert lhs == (beta*x+y)**2/(1+beta) >= 0
            assert x*x+y*y+beta*(x+y)**2 >= 0
            lhs = 2*alpha*x*x/(2*alpha-1)-x*x+x*y+(2*alpha-1)*y*y/4
            assert lhs == (x+(2*alpha-1)*y/2)**2/(2*alpha-1) >= 0
    print("Spectral scalar identities: 119 rational theta values x 25 scalar tests")


if __name__ == "__main__":
    check_alternating()
    check_geometry()
    check_chambers()
    check_pyramids()
    check_cech()
    check_spectral_identities()
    ratio = 2**(2/3)
    a = (ratio / (1 + ratio))**0.5
    bound = 2*pi*(1+(1+ratio)**1.5)
    assert abs(bound - 2*pi*(2/a + 1/(1-a*a)**0.5 + 1)) < 1e-12
    # Only the classical upper bound pi < 355/113 is imported here.
    P, t = Q(355, 113), Q(158741, 100000)
    target = Q(3244, 100)
    assert t**3 > 4 and target > 2*P
    assert (target/(2*P)-1)**2 > (1+t)**3 and target**2 < 1100
    print("Rational enclosure: C* < 32.44 and C*^2 < 1100, using pi < 355/113")
    print(f"Optimized expression, floating comparison only: {bound:.10f}")

