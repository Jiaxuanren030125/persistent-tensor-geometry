"""Exact finite checks for REPORT.md.  Standard Python, no solver or random input.

Vertices 0,2,... are on one selected side and 1,3,... on the other.
Pairs (i,j) are in source,target order.  All inequalities are in units
of 1/300.  The proof of the uniform strict gap of one unit is in the report.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm

if not __debug__:
    raise SystemExit("Run without -O")

AX = range(3)
V = range(12)
FIRST, SECOND = range(6), range(6, 12)
INF = 10**7
SIGMAS = tuple(permutations(AX))
CROSS = [(i, j) for i in FIRST for j in SECOND if (i - j) % 2]
count = Counter()


# Difference bounds. A[p][i][j] is an upper bound on coordinate j minus i.

def blank():
    return [[[0 if i == j else INF for j in V] for i in V] for p in AX]


def close(d):
    for k, ref in enumerate(d):
        for row in d:
            c = row[k]
            if c == INF:
                continue
            for j, x in enumerate(ref):
                if x != INF and c + x < row[j]:
                    row[j] = c + x
        if ref[k] < 0:
            return False
    return all(row[i] == 0 for i, row in enumerate(d))


def impose(A, arrows=(), bounds=()):
    """Arrows specify a drop label. The coordinate None means all axes."""
    if A is None:
        return None
    B = []
    for p in AX:
        d = [row[:] for row in A[p]]
        for i, j, k in arrows:
            d[i][j] = min(d[i][j], -501 if p == k else 300)
        for i, j, k, w in bounds:
            if k is None or p == k:
                d[i][j] = min(d[i][j], w)
        if not close(d):
            return None
        B.append(d)
    for i, j in product(V[::2], V[1::2]):
        if not any(d[i][j] >= 501 or d[j][i] >= 501 for d in B):
            return None
    return B


def possible(A, i, j, budget):
    return all(d[j][i] >= -budget for d in A)


def external(A, parity=None):
    return {(i, j) for i, j in product(V, repeat=2)
            if (i - j) % 2 == 0 and (parity is None or parity == i % 2)
            and possible(A, i, j, 600)}


def internal(A):
    return {(i, j) for i, j in product(V, repeat=2)
            if (i - j) % 2 and possible(A, i, j, 300)}


def cycle_edges(c):
    c = tuple(c)
    return list(zip(c, c[1:] + c[:1]))


def six(vertices=FIRST, phase=0, sigma=(0, 1, 2)):
    return [(i, j, sigma[((k + phase) % 6) // 2])
            for k, (i, j) in enumerate(cycle_edges(vertices))]


def six_cycles(edges, root=None):
    """All oriented simple six-cycles in the given supergraph."""
    out = {i: sorted(j for u, j in edges if u == i) for i in V}

    def extend(c):
        if len(c) == 6:
            if (c[-1], c[0]) in edges:
                yield c
            return
        for j in out[c[-1]]:
            if j not in c and (root is not None or j > c[0]):
                yield from extend(c + (j,))

    for i in V if root is None else (root,):
        yield from extend((i,))


# Integer linear algebra for testing membership in a rational span.

def remainder(v, basis):
    while v and max(v) in basis:
        k = max(v)
        b = basis[k]
        a, c = b[k], v[k]
        d = {j: a*v.get(j, 0) - c*b.get(j, 0) for j in v.keys() | b.keys()}
        g = gcd(*d.values()) or 1
        v = {j: x//g for j, x in d.items() if x}
    return v


def rectangle_basis(g):
    """Square boundaries, with all diagonal variables fixed to zero."""
    basis = {}
    rows = sorted({i for i, j in g})
    for i, k in combinations(rows, 2):
        cols = [j for j in V if (i, j) in g and (k, j) in g]
        for j, l in combinations(cols, 2):
            a = {(i, j): 1, (k, l): 1, (i, l): -1, (k, j): -1}
            v = remainder({e: x for e, x in a.items() if e[0] != e[1]}, basis)
            if v:
                basis[max(v)] = v
    return basis, g, {}


def nonzero(data, *triangles):
    basis, g, witnesses = data
    v = Counter(e for t in triangles for e in cycle_edges(t))
    assert v.keys() <= g
    rest = remainder(v, basis)
    if not rest:
        return False
    # Extract an explicit dual certificate and check every square directly.
    # An erroneous row reduction therefore cannot certify an invalid weight.
    free = max(rest)
    if free not in witnesses:
        w = dict.fromkeys(g, Fraction(0))
        w[free] = Fraction(1)
        for pivot, row in sorted(basis.items()):
            total = sum((c*w[e] for e, c in row.items() if e != pivot), Fraction(0))
            w[pivot] = -total / row[pivot]
        scale = lcm(*(x.denominator for x in w.values()))
        weight = {e: int(x*scale) for e, x in w.items()}
        for (i, j), (k, l) in product(g, repeat=2):
            if (i, l) in g and (k, j) in g:
                assert weight[i, j] + weight[k, l] == weight[i, l] + weight[k, j]
        assert all(weight[i, j] == 0 for i, j in g if i == j)
        witnesses[free] = weight
    assert sum(m*witnesses[free][e] for e, m in v.items()) != 0
    return True


# Erasure tests. All altered evaluations between different sides must
# vanish, except for the two possible single terms of the arms lemma.

def rectangular(g, marks):
    if not set(marks) <= g or any(i == j for i, j in marks):
        return False
    for i, j in marks:
        for k, l in g:
            if (i, l) in g and (k, j) in g:
                if (i, l) not in marks and (k, j) not in marks:
                    return False
    return True


def crosses(A, marks):
    return {(i, l) for (i, j), (k, l) in product(marks, repeat=2)
            if (i-l) % 2 and possible(A, i, l, 900)}


def walk_test(A, marks):
    g, e = external(A), internal(A)
    if not rectangular(g, marks) or crosses(A, marks):
        return False
    for (i, k), (j, l) in product(marks, repeat=2):
        if (i, j) in e and (j, k) in e and (k, l) in e:
            return False
    while e:
        live = {(i, j) for i, j in e if any(
            (j, k) in e and (i, k) not in marks for k in V)}
        if live == e:
            return False
        e = live
    return True


def arms(A, left, right):
    """Verify the diagram required in the two-arms argument."""
    junction = set(V) - set(left) - set(right)
    assert len(junction) == 2 and len(set(left)) == len(set(right)) == 5
    assert len({v % 2 for v in junction}) == 1
    assert all((u-v) % 2 for arm in (left, right) for u, v in zip(arm, arm[1:]))
    edges = set()
    for arm in (left, right):
        edges.update(zip(arm, arm[1:]))
        edges.update((arm[4], x) for x in junction)
        edges.update((x, arm[0]) for x in junction)
    assert internal(A) <= edges
    a, b, c = (left[0], left[2]), (left[2], left[4]), (right[1], right[3])
    assert all(rectangular(external(A), {m}) for m in (a, b, c))
    assert crosses(A, {a, c}) <= {(left[0], right[3])}
    assert crosses(A, {b, c}) <= {(right[1], left[4])}


# Case I. A directed twelve-cycle.

WALK_MARKS = {
    "000011112222": [(0, 2)],
    "000011121222": [(0, 2)],
    "000011122122": [(0, 2)],
    "000011212122": [(0, 2), (2, 4)],
    "000011221122": [(4, 6), (10, 0)],
    "000011222211": [(4, 6), (10, 0)],
    "000101121222": [(0, 2)],
    "000112202211": [(3, 5), (10, 0)],
    "001011212202": [(0, 2)],
    "001100221122": [(0, 2), (0, 8), (4, 6), (10, 6)],
    "001122001122": [(0, 2), (0, 8), (6, 2), (6, 8)],
}
ARM_WORDS = {"000101122122", "001001122122"}


def canonical(word):
    def normalize(w):
        labels = list(dict.fromkeys(w))
        return ''.join(str(labels.index(x)) for x in w)
    return min(normalize(w[i:] + w[:i]) for i in V for w in (word, word[::-1]))


def twelve():
    reps = set()
    for w in product(AX, repeat=12):
        if any(w.count(i) != 4 for i in AX):
            continue
        if any(len({w[i-2], w[i-1], w[i]}) == 3 for i in V):
            continue
        reps.add(canonical(w))
    assert reps == set(WALK_MARKS) | ARM_WORDS
    for w in sorted(reps):
        A = impose(blank(), [(i, (i+1) % 12, int(w[i])) for i in V])
        assert A is not None
        if w in ARM_WORDS:
            arms(A, (10, 11, 0, 1, 2), (4, 5, 6, 7, 8))
        else:
            assert walk_test(A, WALK_MARKS[w])
    print("Twelve-cycle words", len(reps), "walk certificates", len(WALK_MARKS),
          "arms certificates", len(ARM_WORDS))


# Case II. Two disjoint six-cycles.

def bidirectional(A, phase):
    """This overestimate may include 12-cycles, excluded in Case I."""
    if phase == 0:
        basis = rectangle_basis(external(A, 0))
        triangles = {tuple(i for i in c if i % 2 == 0) for c in six_cycles(internal(A))}
        assert all(nonzero(basis, t) for t in triangles)
        for t, u in combinations(triangles, 2):
            if set(t).isdisjoint(u):
                assert nonzero(basis, t, u)
        count["bidirectional, weights"] += 1
        return
    for a, b in product([(0, 2), (2, 4), (4, 0)], [(7, 9), (9, 11), (11, 7)]):
        if walk_test(A, [a, b]):
            count["bidirectional, erasure"] += 1
            return
    # With one switch at each junction the chains between junctions
    # are the two contiguous five-vertex arcs in their original cycles.
    e = internal(A)
    starts = {u for u, v in e if u//6 != v//6 and sum(i == u for i, j in e) >= 2}
    ends = {v for u, v in e if u//6 != v//6 and sum(j == v for i, j in e) >= 2}
    hubs = starts & ends
    assert len(hubs) == 2
    paths = [tuple(6*(u//6) + (u+i) % 6 for i in range(1, 6)) for u in sorted(hubs)]
    if paths[0][0] % 2:
        paths.reverse()
    arms(A, *paths)
    count["bidirectional, arms"] += 1


def obstructions(A, phase):
    """Inclusion-minimal sets of comparisons blocking every ordered cut."""
    L, R = (0, 2, 4), (6+phase, 8+phase, 10+phase)
    clauses = []
    for (a, b), (c, d) in product(cycle_edges(L), cycle_edges(R)):
        ways = []
        for i in SECOND:
            if (i - a) % 2 == 0:
                ways.append([(i, a, None, 600), (i, b, None, 600)])
        for i in FIRST:
            if (i - c) % 2 == 0:
                ways.append([(c, i, None, 600), (d, i, None, 600)])
        if phase:
            ways.append([(c, b, None, 900)])
        clause = [frozenset(way) for way in ways if all(
            possible(A, i, j, w) for i, j, p, w in way)]
        if not clause:
            return ()
        clauses.append(clause)
    hits = {frozenset()}
    for clause in sorted(clauses, key=len):
        candidates = {old | way for old in hits for way in clause}
        hits = set()
        for s in sorted(candidates, key=len):
            if not any(t <= s for t in hits):
                hits.add(s)
    return hits


def pending(A, absent):
    # For absent arrows each *ordered* pair must have a drop over one.
    # For separation each unordered pair must have one absolute gap.
    for i, j in CROSS:
        dirs = [(i, j), (j, i)]
        if absent:
            tests = ([(i, j)], [(j, i)])
            b = 301
        else:
            tests = (dirs,)
            b = 501
        for block in tests:
            if any(d[u][v] <= -b for u, v in block for d in A):
                continue
            yield [(u, v, p, -b) for u, v in block for p, d in enumerate(A)
                   if d[v][u] >= b]


def refine(A, absent):
    """Branch on necessary disjunctions. Empty disjunction means impossible."""
    if A is None:
        return
    clause = min(pending(A, absent), key=len, default=None)
    if clause is None:
        yield A
        return
    for b in clause:
        yield from refine(impose(A, bounds=[b]), absent)


def disjoint():
    for phase, sigma in product(range(2), ((0, 1, 2), (0, 2, 1))):
        A = impose(blank(), six() + six(SECOND, phase, sigma))
        # Absence of crossed arrows, in both directions.
        for bad in obstructions(A, phase):
            count["no arrows, minimal obstructions"] += 1
            assert not any(refine(impose(A, bounds=bad), True))
        for i in (0, 1):
            for j in SECOND:
                if (j-i) % 2 == 0:
                    continue
                for p in AX:
                    B = impose(A, [(i, j, p)])
                    if B is None:
                        continue
                    count["one-way anchors"] += 1
                    for bad in obstructions(B, phase):
                        count["one-way minimal obstructions"] += 1
                        for D in refine(impose(B, bounds=bad), False):
                            assert phase == 0
                            basis = rectangle_basis(external(D, 0))
                            assert nonzero(basis, (0, 2, 4))
                            assert nonzero(basis, (6, 8, 10))
                            count["one-way, weights"] += 1
                    for u, v in product(SECOND, FIRST):
                        if (u-v) % 2 == 0 or (u-j) % 6 + (i-v) % 6 != 4:
                            continue
                        for q in AX:
                            D = impose(B, [(u, v, q)])
                            if D is not None:
                                bidirectional(D, phase)
    for key, value in sorted(count.items()):
        print(key, value)


# Case III. The cycles have a common vertex. Only failures of regularity
# require finite checks. A Q projection has three drops strictly above 10/3.

def check_projection(A, p, g=None):
    if g is None:
        g = external(A, p)
    basis = rectangle_basis(g)
    for i, j, k in permutations(V[p::2], 3):
        if min(i, j, k) != i:
            continue
        t = (i, j, k)
        if not all((u, v) in g and any(d[v][u] >= 1001 for d in A)
                   for u, v in cycle_edges(t)):
            continue
        if nonzero(basis, t):
            continue
        # The individual edge bounds can overestimate the possible triangles.
        # Check all alternating lifts of this particular Q triple.
        for a, b, c in permutations(V[1-p::2], 3):
            z = (i, a, j, b, k, c)
            if not all(possible(A, u, v, 300) for u, v in cycle_edges(z)):
                continue
            for sig in SIGMAS:
                D = impose(A, six(z, 0, sig))
                assert D is None, (p, z, sig)
    count["projection tests"] += 1


def one_unknown(A, first_unused, x):
    """x is the only unplaced index on its own side."""
    p = x % 2
    # If x belongs to a cycle, explicitly add one such cycle.
    for z in six_cycles(internal(A), x):
        if impose(A, bounds=[(i, j, None, 300) for i, j in cycle_edges(z)]) is None:
            continue
        for phase, sig in product((0, 1), SIGMAS):
            D = impose(A, six(z, phase, sig))
            if D is not None:
                count["added cycles"] += 1
                check_projection(D, p)
    # Otherwise only the row or only the column of x is retained.
    anchors = (1, 7, 9) if p else (0, 2, 4)
    both = []
    for source in (False, True):
        edges = [(x, i) if source else (i, x) for i in anchors]
        constraints = [(i, j, None, 600) for i, j in edges]
        both.extend(constraints)
        D = impose(A, bounds=constraints)
        if D is not None:
            # A source reached from the cyclic component, or a target
            # reaching it, has a short path to the already placed indices.
            for length in range(1, 13-first_unused):
                for y in range((p+length) % 2, first_unused, 2):
                    path = [x] + ([21-x] if length == 2 else []) + [y]
                    if source:
                        path.reverse()
                    for w in product(AX, repeat=length):
                        assert impose(D, list(zip(path, path[1:], w))) is None
        for missing in edges:
            g = {e for e in external(A, p) if e[int(source)] != x and e != missing}
            g.add((x, x))
            check_projection(A, p, g)
    assert impose(A, bounds=both) is None


def exceptional():
    stats = Counter()
    for r in range(7):
        for j, bad, far in product(AX, (1, 2), AX):
            end = 2*j + r % 2
            path = list(range(6, 6+r)) + [end]
            start = path[0]
            constraints = [(1, start, p, w) for p, w in enumerate((300, 500, 500))]
            constraints += [(1, start, bad, 100), (1, start, far, -501)]
            for word in product(AX, repeat=r):
                stats["path systems"] += 1
                A = impose(blank(), six() + list(zip(path, path[1:], word)), constraints)
                if A is None:
                    continue
                stats[r] += 1
                assert r >= 4
                for p in (0, 1):
                    if 10+p < 6+r:
                        check_projection(A, p)
                    else:
                        one_unknown(A, 6+r, 10+p)
    print("Irregular paths", dict(stats))
    print("Added cycles", count["added cycles"], "projection tests", count["projection tests"])


def coordinate_checks():
    """Regression only. Section 6 has general proofs without this check."""
    def allowed(a, b, start):
        return a != b or a == 0 or start % 2 == a-1

    def generate(n, word=()):
        if len(word) == n:
            if not allowed(word[-1], word[0], n-1):
                return
            if len(set(word[-2:] + word[:1])) == 3 or len(set(word[-1:] + word[:2])) == 3:
                return
            yield word
            return
        for letter in AX:
            if word and not allowed(word[-1], letter, len(word)-1):
                continue
            if len(set(word[-2:] + (letter,))) < 3:
                yield from generate(n, word + (letter,))

    words = 0
    for n in range(2, 16, 2):
        for word in generate(n):
            assert max(word.count(i) for i in AX) >= n//2
            words += 1
    for m in range(1, 101):
        spectrum = [Fraction(a, b) for b in range(1, m+1)
                    for a in range(b+1, min(2*b, 2*m+1-b)) if (a+b) % 2 == 0]
        assert max([Fraction(1)] + spectrum) == 2-Fraction(1, 2*((m-1)//3)+1)
    print("Coordinate regressions", words, "cyclic words and 100 level bounds")


if __name__ == "__main__":
    twelve()
    disjoint()
    exceptional()
    coordinate_checks()
    print("All finite checks passed.")
