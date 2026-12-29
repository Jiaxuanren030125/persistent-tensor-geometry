"""Independent finite checks for the Threshold review. No third-party packages."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations


def patterns(n):
    """Each entry lists a polygon side, its possible mate and endpoint agreement."""
    def rec(rest):
        if not rest:
            yield ()
            return
        i, *other = rest
        for tail in rec(other):
            yield ((i, None, 0),) + tail
        for j in other:
            for tail in rec([k for k in other if k != j]):
                for reverse in (0, 1):
                    yield ((i, j, reverse),) + tail
    yield from rec(range(n))


def round_trip(n, pattern):
    """Build signed rotation data, then recover the pairing from just one rooted walk."""
    corners = list(range(n))

    def join(a, b):
        x, y = corners[a % n], corners[b % n]
        corners[:] = [x if v == y else v for v in corners]

    # A half-edge h has two incident lanes, encoded as 2*h and 2*h+1.
    # For free sides the unused lane is assigned to a capping disc.
    start, end = [None]*n, [None]*n
    for edge, (i, j, rev) in enumerate(pattern):
        start[i], end[i] = 4*edge, 4*edge + 2
        if j is not None:
            start[j], end[j] = 4*edge + 1 + 2*rev, 4*edge + 3 - 2*rev
            join(i, j + rev)
            join(i + 1, j + 1 - rev)
    cap = defaultdict(list)
    for i, j, rev in pattern:
        if j is None:
            cap[corners[i]].append(start[i] + 1)
            cap[corners[(i+1) % n]].append(end[i] + 1)
    assert all(len(x) == 2 for x in cap.values())
    assert len(cap) == sum(j is None for i, j, rev in pattern)
    assert len(cap) <= len(set(corners)) <= len(pattern) + 1
    around = {}
    for x, y in list(zip(end, start[1:]+start[:1])) + list(cap.values()):
        around[x], around[y] = y, x
    successor, predecessor, enter = {}, {}, {}
    vertices = 0
    for root_h in range(2*len(pattern)):
        if root_h in enter:
            continue
        vertices += 1
        current = 2*root_h
        while current // 2 not in enter:
            h = current // 2
            enter[h] = current % 2
            current = around[current ^ 1]
            successor[h] = current // 2
            predecessor[current // 2] = h
        assert current == 2*root_h
    assert vertices == len(set(corners))
    twists = [enter[2*i] ^ enter[2*i+1] for i in range(len(pattern))]
    root = (start[0] // 2, (start[0] % 2) ^ enter[start[0] // 2])
    # Read the rooted polygon without using the old corner or lane arrays.
    h, side = root
    records = defaultdict(list)
    for j in range(n):
        records[h // 2].append((j, h % 2))
        side ^= twists[h // 2]
        h = (successor if side else predecessor)[h ^ 1]
        side ^= 1
        assert ((h, side) == root) == (j == n-1)
    reconstructed = []
    for record in records.values():
        i, first = record[0]
        assert len(record) in (1, 2)
        j, second = record[1] if len(record) == 2 else (None, first)
        reconstructed.append((i, j, first ^ second))
    assert tuple(sorted(reconstructed)) == pattern


def count_patterns():
    counts = [1, 1]
    for n in range(2, 11):
        counts.append(counts[-1] + 2*(n-1)*counts[-2])
        if n >= 3:
            seen = 0
            for pattern in patterns(n):
                round_trip(n, pattern)
                seen += 1
            assert seen == counts[n]
    return counts[3:]


def check_core():
    # Degrees two force equal coefficients across their incident triangles.
    outer = "012 018 027 067 068 128 134 136 137 146 157 158 278 348 368 378 457 458 467".split()
    inside = "138"
    members = defaultdict(list)
    for t in outer:
        for e in combinations(t, 2):
            members[e].append(t)
    assert len(members) == 27 and min(map(len, members.values())) == 2
    assert {e:len(x) for e, x in members.items() if len(x) != 2} == {
        e:3 for e in combinations(inside, 2)}
    reached = {outer[0]}
    while True:
        bigger = reached.union(*(x for x in members.values() if len(x) == 2 and reached.intersection(x)))
        if len(bigger) == len(reached):
            break
        reached = bigger
    assert reached == set(outer)
    # Hence the 19 triangles are a minimal core, with binary boundary d(138).
    # Including 138 forces all 20 coefficients equal over F2.
    return len(reached), len(members), len(set("".join(reached)))


def integer_pivots(matrix):
    """Clear unit pivots by integer row and column operations, with one column left."""
    diagonal = []
    while len(matrix[0]) > 1:
        i, j = next((i, j) for i, row in enumerate(matrix) for j, x in enumerate(row) if abs(x)==1)
        chosen = matrix.pop(i)
        sign = chosen.pop(j)
        for row in matrix:
            mul = row.pop(j) * sign
            if mul:
                for k, x in enumerate(chosen):
                    row[k] -= mul*x
        diagonal.append(1)
    # A single remaining column is equivalent to a scalar by Bezout.
    from math import gcd
    diagonal.append(gcd(*(r[0] for r in matrix)))
    return diagonal


def surface_aut(triangles):
    third = defaultdict(set)
    for t in triangles:
        for x in t:
            third[frozenset(t) - {x}].add(x)
    assert all(len(x) == 2 for x in third.values())
    total = 0
    for t in triangles:
        for order in permutations(t):
            image = dict(zip(triangles[0], order))
            for _ in range(len(triangles)):
                for edge, ends in third.items():
                    if edge <= image.keys() and len(ends & image.keys()) == 1:
                        images = third.get(frozenset(image[x] for x in edge), set())
                        old, = ends & image.keys()
                        new, = ends - image.keys()
                        if image[old] in images:
                            image[new], = images - {image[old]}
            if len(set(image.values())) != 11:
                continue
            if all(tuple(sorted(map(image.get, f))) in triangles for f in triangles):
                total += 1
    return total


def graph_check(n, graph, torsion, expected_aut=None):
    graph = sorted(tuple(sorted(e)) for e in graph)
    assert len(graph) == len(set(graph))
    faces = [t for t in combinations(range(n), 3) if all(e in graph for e in combinations(t, 2))]
    assert len(faces) == len(graph) - n + 1
    matrix = [[int(e == (x, y)) + int(e == (y, z)) - int(e == (x, z))
               for x, y, z in faces] for e in graph]
    assert integer_pivots(matrix) == [1]*(len(faces)-1) + [torsion]
    profile = [max(sum(x in s and y in s for x,y in graph) for s in combinations(range(n), l))
               for l in range(n+1)]
    assert all(n * profile[l] < l * len(graph) for l in range(1, n))
    if expected_aut:
        assert surface_aut(faces) == expected_aut
    return profile


def modular_rank(graph, p):
    """Rank of the full oriented triangle boundary on eleven vertices."""
    indices = {e:i for i, e in enumerate(sorted(graph))}
    pivots = {}
    for x, y, z in combinations(range(11), 3):
        if not {(x,y), (y,z), (x,z)} <= graph:
            continue
        col = [0]*len(graph)
        col[indices[x,y]] = col[indices[y,z]] = 1
        col[indices[x,z]] = -1
        for i, a in enumerate(col):
            if a % p:
                if i not in pivots:
                    inv = pow(a, -1, p)
                    pivots[i] = [entry*inv % p for entry in col]
                    break
                for j, entry in enumerate(pivots[i]):
                    col[j] -= a*entry
                    col[j] %= p
    return len(pivots)


def has_two_torsion(graph):
    # These graphs are connected: even deleting one edge of a projective
    # plane leaves an alternate path across a triangle. Rank <= 31-11+1.
    # Hadamard bounds every nonzero minor by 3^(21/2) < prime 131071.
    return modular_rank(graph, 2) < modular_rank(graph, 131071)


def extensions(graph):
    """Count extra edges and the number of deletions returning a minimal type."""
    graph = {tuple(sorted(e)) for e in graph}
    hist = Counter()
    for e in set(combinations(range(11), 2)) - graph:
        larger = graph | {e}
        h = sum(has_two_torsion(larger-{d}) for d in larger)
        hist[has_two_torsion(larger), h] += 1
    return hist


def witnesses():
    m = 5
    edges = {(i+m*j, (i+1)%m+m*j) for i in range(m) for j in range(2)}
    edges |= {(m+i, 2*m) for i in range(m)}
    edges |= {((2*i+w)%m, m+i) for i in range(m) for w in (-1,0,1)}
    first = graph_check(11, edges, 2, 10)
    flipped = (edges - {(0,5)}) | {(1,4)}
    second = graph_check(11, flipped, 2, 8)
    # G13 from Espinoza et al., arXiv:2611.37649v1, Table 1, p. 6.
    rows = ["459abc","4689bc","5789ac","678abc","8ac","8bc","9ac","9bc","ab","ab"]
    third = graph_check(13, {(i,int(j,16)) for i,row in enumerate(rows) for j in row}, 3)
    assert third == [0,0,1,3,5,7,10,14,17,21,26,30,35,40]
    x, y = extensions(edges), extensions(flipped)
    assert x == {(False,1):20, (True,2):5} and y == {(False,1):21, (True,2):4}
    weights = Counter()
    for cases, aut in [(x,10),(y,8)]:
        for (good,h), number in cases.items():
            weights[good,h] += Fraction(number, aut*h)
    last = sum(w for (good,h),w in weights.items() if good)
    ever = sum(w if good else w*h/31 for (good,h),w in weights.items())
    assert last == Fraction(1,2) and ever == Fraction(161,248)
    print("11 vertices with one extra edge, final and ever", last, ever)
    return first, second, third


if __name__ == "__main__":
    assert __debug__
    print("proper core (triangles, edges, vertices)", check_core())
    print("full boundary matrices and automorphisms passed, profiles", witnesses())
    counts = count_patterns()
    print("rooted polygon walks for 3 through 10 sides", counts, "total", sum(counts))
