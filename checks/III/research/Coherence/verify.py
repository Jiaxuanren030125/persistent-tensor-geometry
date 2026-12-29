"""Exact finite checks for Coherence.tex. Python 3.10+, standard library only."""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product


def rank2(rows):
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def cycle_formula(group, mul, inv, project, delays, edges):
    """Check all reports and compare maximum-delay holonomy with frame search."""
    n = len(delays)
    weights = (1, 4, 6, 2, 3, 5)[:len(edges)]
    indexed = {e: i for i, e in enumerate(edges)}
    d = [max(delays[u], delays[v]) for u, v in edges]
    opts = {a: sorted({project(x, a) for x in group}) for a in set(delays)}
    paths = []
    for size in range(3, n + 1):
        for vs in combinations(range(n), size):
            for tail in permutations(vs[1:]):
                if tail[0] > tail[-1]:
                    continue
                walk = (vs[0],) + tail + (vs[0],)
                pairs = list(zip(walk, walk[1:]))
                if any(tuple(sorted(e)) not in indexed for e in pairs):
                    continue
                path = [(indexed[tuple(sorted(e))], e[0] > e[1]) for e in pairs]
                paths.append((sum(1 << i for i, rev in path),
                              max(d[i] for i, rev in path), path))
    cost = [sum(w for i, w in enumerate(weights) if mask >> i & 1)
            for mask in range(1 << len(edges))]
    hitting = [min(cost[m] for m in range(len(cost))
                   if all(not (bad >> j & 1) or m & mask
                          for j, (mask, b, path) in enumerate(paths)))
               for bad in range(1 << len(paths))]
    # Vertex zero has minimum delay and can be fixed by a common right action.
    assert delays[0] == min(delays)
    preds = set()
    for rest in product(*(opts[a] for a in delays[1:])):
        f = (group[0],) + rest
        preds.add(tuple(project(mul(f[v], inv(f[u])), d[i])
                        for i, (u, v) in enumerate(edges)))
    count = 0
    for y in product(*(opts[a] for a in d)):
        bad = 0
        for j, (mask, b, path) in enumerate(paths):
            hol = group[0]
            for i, rev in path:
                z = project(y[i], b)
                hol = mul(inv(z) if rev else z, hol)
            if hol != group[0]:
                bad |= 1 << j
        err = min(sum(w for w, a, c in zip(weights, row, y) if a != c) for row in preds)
        assert err == hitting[bad]
        count += 1
    return count, len(preds), len(paths)


def compare_cycles():
    # GL_2(F_2) acts faithfully on the three nonzero vectors.
    s3 = tuple(permutations(range(3)))
    def mul(a, b):
        return tuple(a[i] for i in b)
    def inv(a):
        return tuple(a.index(i) for i in range(3))
    edges = tuple(combinations(range(4), 2))
    a = cycle_formula(s3, mul, inv, lambda x, t: x, (0,) * 4, edges[:-1])
    # Each factor is the shear on two bars. One disjoint pair is lost.
    b = cycle_formula(tuple(range(4)), int.__xor__, lambda x: x,
                      lambda x, t: x & (1 if t else 3), (0, 0, 0, 1), edges)
    assert a == (7776, 216, 3) and b == (512, 32, 7)
    return a, b


def temporal():
    # Tree on 15 indices, K4 at depth two, cube at depth three.
    tree = [(i // 2 - 1, i - 1) for i in range(2, 16)]
    edges = tree + list(combinations(range(3, 7), 2))
    edges += [(7 + i, 7 + j) for i, j in combinations(range(8), 2)
              if (i ^ j).bit_count() == 1]
    ratios, counts = [], []
    for masks in ([1] * 15, [3] * 3 + [1] * 12):
        rows = [[a & m for m in masks] for a in range(masks[0] + 1)]
        maximum, count = Fraction(), 0
        for z in product(*(range(m + 1) for m in masks)):
            d = min(sum(i != j for i, j in zip(row, z)) for row in rows)
            b = sum(z[i] & masks[j] != z[j] for i, j in edges)
            assert (b == 0) == (d == 0)
            if b and maximum * b < d:
                maximum = Fraction(d, b)
            count += 1
        ratios.append(str(maximum))
        counts.append(count)
    return counts, ratios


def quotient_graph():
    # K8, R=F_2^2, R_0=<1>, R_{12}=<2>. Fix f_0=0 by translation.
    n = 8
    edges = tuple(combinations(range(n), 2))
    minimum = Fraction(1000)
    seen = 0
    for raw in product(range(4), repeat=n-1):
        f = (0,) + raw
        missed = sum(bool((f[i] ^ f[j]) & (2 if i == 0 else 1 if (i, j) == (1, 2) else 3))
                     for i, j in edges)
        good = max(sum(x == c for x in raw) + (c in (0, 1)) for c in range(4))
        rho, alpha = Fraction(missed, len(edges)), Fraction(good, n)
        t, lam = Fraction(2, n-1), Fraction(1, n-1)
        assert 1 - rho <= alpha + lam + t
        assert rho >= (2 * (1-lam) * alpha - t) * (1-alpha)
        if good < n:
            minimum = min(minimum, rho / (1-alpha))
        seen += 1
    assert minimum >= Fraction(1, 7)
    # Petersen graph. Any fewer than five vertex subspaces are independent.
    verts = tuple(combinations(range(5), 2))
    pairs = [(i, j) for i, j in combinations(range(10), 2)
             if set(verts[i]).isdisjoint(verts[j])]
    stars = [[1 << j for j, e in enumerate(pairs) if i in e] for i in range(10)]
    rows = [[s[0] ^ x for x in s[1:]] for s in stars]
    for k in range(1, 5):
        for vs in combinations(range(10), k):
            assert rank2(y for v in vs for y in rows[v]) == 2*k
    assert min(rank2(y for v in vs for y in rows[v])
               for vs in combinations(range(10), 5)) < 10
    assert not set.intersection(*(set(star) for star in stars))
    for i, j in pairs:
        assert set(stars[i]) & set(stars[j])
    return seen, str(minimum), 5


def varying_coefficients():
    # Full 5-simplex, anchors 0..3. Surviving coordinate masks at nonanchors.
    # One common coordinate and one coordinate lost at each nonanchor.
    def coords(face):
        return (0,) + (() if 4 in face else (1,)) + (() if 5 in face else (2,))
    def basis(i):
        return [(s, j) for s in combinations(range(6), i+1) for j in coords(s)]
    def differential(i):
        idx = {a: k for k, a in enumerate(basis(i))}
        return [sum(1 << idx[(s, j)] for s in combinations(t, i+1))
                for t, j in basis(i+1)]
    a, b = differential(1), differential(2)
    for r in b:
        total = 0
        for i, y in enumerate(a):
            if r >> i & 1:
                total ^= y
        assert total == 0
    assert len(a) == rank2(a) + rank2(b)
    # Two-parameter example. Connectedness means undirected comparability.
    def active(x, y):
        return 0 <= x < 5 and 0 <= y < 5 and (x >= 2 or y >= 2) and (x < 3 or y < 3)
    def components(h):
        pts = {(x, y) for x, y in product(range(5), repeat=2)
               if active(x, y) and active(x+h, y+h)}
        count = 0
        while pts:
            count += 1
            todo = [pts.pop()]
            while todo:
                x, y = todo.pop()
                near = {(u, v) for u, v in pts if (u-x)*(v-y) >= 0}
                pts -= near
                todo.extend(near)
        return count
    assert (components(0), components(1)) == (1, 2)
    return rank2(a), len(a), rank2(b)


def tiny_tower():
    """N=3, Q=2, m=2. Compute the F2 voltage from polynomial lifts mod t^3."""
    identity = tuple(int(i == j) for i, j in product(range(3), repeat=2))

    def step(x, i):
        # Right multiply by the ith root generator.
        y = list(x)
        j = (i + 1) % 3
        for row in range(3):
            y[3*row+j] ^= (x[3*row+i] << int(i == 2)) & 7
        return tuple(y)

    def reduce2(x):
        return tuple(c & 3 for c in x)

    lifts = {identity: identity}
    todo = deque([identity])
    while todo:
        g = todo.popleft()
        for i in range(3):
            h = step(g, i)
            if reduce2(h) not in lifts:
                lifts[reduce2(h)] = h
                todo.append(h)
    assert len(lifts) == 2048

    tagged = {g: [] for g in lifts}
    next_vertex = 0
    for omit in range(3):
        seen = set()
        for g in lifts:
            if g in seen:
                continue
            local = {lifts[g]}
            todo = deque(local)
            while todo:
                v = todo.popleft()
                for i in range(3):
                    if i == omit:
                        continue
                    h = step(v, i)
                    if h not in local:
                        local.add(h)
                        todo.append(h)
            assert len(local) == 8
            for h in local:
                low = reduce2(h)
                assert low not in seen
                seen.add(low)
                # s = lifts[low]. Extract (s h^{-1})_{12} at t^2 directly.
                # s h^{-1} = I + t^2 ((s-h)/t^2) h(0)^{-1} mod t^3.
                s = lifts[low]
                bit = ((s[1] ^ h[1]) >> 2) ^ (((s[0] ^ h[0]) >> 2) & h[1] & 1)
                tagged[low].append((next_vertex, bit))
            next_vertex += 1
        assert seen == set(lifts)
    assert next_vertex == 768
    voltage, triangles = {}, set()
    for row in tagged.values():
        tri = tuple(v for v, a in row)
        assert len(tri) == 3 and tri not in triangles
        triangles.add(tri)
        for (u, a), (v, b) in combinations(row, 2):
            assert voltage.setdefault((u, v), a ^ b) == a ^ b
    assert len(voltage) == 3072
    assert all(not sum(voltage[e] for e in combinations(tri, 2)) % 2 for tri in triangles)
    graph = defaultdict(list)
    for (u, v), b in voltage.items():
        graph[u].append((v, b))
        graph[v].append((u, b))
    assert all(len(s) == 8 for s in graph.values())

    def nontrivial(removed):
        # Compare tree transport with potentials on all remaining edges.
        root = 1
        pot = {root: 0}
        todo = deque([root])
        contradictions = 0
        while todo:
            u = todo.popleft()
            for v, b in graph[u]:
                if v == removed:
                    continue
                if v not in pot:
                    pot[v] = pot[u] ^ b
                    todo.append(v)
                elif pot[v] != pot[u] ^ b:
                    contradictions += 1
        assert len(pot) == next_vertex - int(removed is not None)
        return contradictions > 0

    assert nontrivial(None) and nontrivial(0)
    link = defaultdict(set)
    for tri in triangles:
        if 0 in tri:
            _, u, v = tri
            link[u].add(v)
            link[v].add(u)
    assert len(link) == 8 and all(len(z) == 2 for z in link.values())
    seen = set()
    todo = [next(iter(link))]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(link[v])
    assert len(seen) == 8
    return next_vertex, len(voltage), len(triangles), 'nontrivial after deletion'



def local_improvement():
    # Compare brute-force star minima to the spanning-forest criterion on each
    # of the 216 S3 assignments on a tetrahedron with a fixed identity tree.
    group = tuple(permutations(range(3)))
    identity = group[0]
    verts = tuple(range(4))
    tri = tuple(combinations(verts, 3))
    def inv(g):
        return tuple(g.index(i) for i in range(3))
    def mul(a, b):
        return tuple(a[i] for i in b)
    def setedge(row, u, v, x):
        row[u, v], row[v, u] = x, inv(x)
    def failed(row, t):
        a, b, c = t
        return mul(row[b, c], row[a, b]) != row[a, c]
    def cost(row):
        return sum(failed(row, t) for t in tri)
    def improve(row, v):
        a, b, c = (i for i in verts if i != v)
        expected = int(failed(row, (a, b, c)))
        result = None
        best = 4
        for x, y in product(group, repeat=2):
            err = (row[a, b] != x) + (row[a, c] != y) + (mul(row[b, c], x) != y)
            if err < best:
                best, result = err, (x, y)
        # For the link K3, a proper subset of edges is always satisfiable.
        assert best == expected
        changed = sum(failed(row, t) for t in tri if v in t)
        if changed > best:
            setedge(row, v, a, identity)
            setedge(row, v, b, result[0])
            setedge(row, v, c, result[1])
            return True
        return False
    count, max_steps = 0, 0
    for x, y, z in product(group, repeat=3):
        row = {}
        for i in (1, 2, 3):
            setedge(row, 0, i, identity)
        setedge(row, 1, 2, x)
        setedge(row, 1, 3, y)
        setedge(row, 2, 3, z)
        steps, p = 0, cost(row)
        while any(improve(row, v) for v in verts):
            assert cost(row) < p
            steps, p = steps + 1, cost(row)
        assert not p
        max_steps = max(steps, max_steps)
        count += 1
    return count, max_steps


def local_quotient():
    # Boundary of the 4-dimensional cross polytope. Antipodal vertices kill
    # the same coordinate. Disjointness holds within each face only.
    def basis(k):
        return [(t, r) for t in combinations(range(8), k+1)
                if len({v//2 for v in t}) == k+1
                for r in range(4) if r not in {v//2 for v in t}]
    ranks = []
    for k in range(-1, 3):
        index = {entry: i for i, entry in enumerate(basis(k))}
        rows = [sum(1 << index[t, r] for t in combinations(u, k+1))
                for u, r in basis(k+1)]
        ranks.append(rank2(rows))
    dims = [len(basis(k)) - ranks[k] - ranks[k+1] for k in range(3)]
    assert dims == [0, 0, 4]
    return ranks, dims


def rips_cloud(q=5):
    # Squared distances in units of a^2. Centres at sqrt(2) e_i,
    # corner offsets (+/-1/2,+/-1/2) in pairwise orthogonal planes.
    pts = list(product(range(q), (-1, 1), (-1, 1)))
    def dist2(x, y):
        if x[0] != y[0]:
            return 5
        return (x[1] != y[1]) + (x[2] != y[2])
    def rotation(x):
        return ((x[0] + 1) % q, x[1], x[2])
    assert all(dist2(a, b) == dist2(rotation(a), rotation(b))
               for a, b in combinations(pts, 2))
    n = len(pts)
    ranks = []
    for level in (0, 1, 2, 5):
        edges = [pair for pair in combinations(range(n), 2)
                 if dist2(*(pts[i] for i in pair)) <= level]
        pos = {a: i for i, a in enumerate(edges)}
        boundary1 = [(1 << u) | (1 << v) for u, v in edges]
        boundary2 = [(1 << pos[u, v]) | (1 << pos[u, w]) | (1 << pos[v, w])
                     for u, v, w in combinations(range(n), 3)
                     if (u, v) in pos and (u, w) in pos and (v, w) in pos]
        ranks.append(len(edges) - rank2(boundary1) - rank2(boundary2))
        if level == 1:
            squares = [{(pts[u], pts[v]) for u, v in edges if pts[u][0] == i}
                       for i in range(q)]
            assert all(len(s) == 4 for s in squares)
            assert all({(rotation(u), rotation(v)) for u, v in s}
                       == squares[(i+1) % q] for i, s in enumerate(squares))
    assert ranks == [0, q, 0, 0]
    return ranks

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    print('Cycle formula, reports, predictions, cycles', compare_cycles())
    print('Variable coefficients, incoming rank, dimension, outgoing rank', varying_coefficients())
    print('Binary congruence quotient, vertices, edges, triangles', tiny_tower())
    print('Quotient graph, assignments, minimum ratio, first dependent size', quotient_graph())
    print('Delay graph, reports, largest mistakes per failed edge', temporal())
    print('Tetrahedron star descent, assignments, maximum updates', local_improvement())
    print('Cross polytope quotient, differential ranks, reduced cohomology', local_quotient())
    print('Euclidean Rips first Betti numbers at squared levels 0, 1, 2, 5', rips_cloud())
    print('PASS')

