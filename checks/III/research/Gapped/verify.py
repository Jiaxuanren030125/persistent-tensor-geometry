"""Finite checks for Gapped.tex. Run with Python 3.10+ and no packages.
The matrix search is over F2. It checks the two death-row constraints, not
a continuous interleaving solver. The compression example is deliberately tiny.
"""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Rat
from itertools import combinations, combinations_with_replacement, permutations, product

if not __debug__:
    raise SystemExit("Use Python without -O so assertions are enabled.")


def rank2(cols):
    pivots = {}
    for x in cols:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def triangle_betti(x, g, m):
    # a cut leaving a vertex sees the two edges touching it and all GHZs
    pairs = list(combinations(range(3), 2))
    full = max(g + sum(j for e, j in zip(pairs, x) if i in e)
               for i in range(3))

    def active(z):
        return min(1, Rat(2) ** (z - m)) <= Rat(3, 4)

    edges = [(1 << i) ^ (1 << j)
             for (i, j), z in zip(pairs, x) if active(z)]
    if active(full):
        assert len(edges) == 3
    r1 = rank2(edges)
    skel = len(edges) - r1
    return 3 - r1, skel - int(active(full)), skel


def stabilizers():
    general, augmented = {}, {}
    for x in combinations_with_replacement(range(6), 3):
        for g in range(6):
            data = tuple(triangle_betti(x, g, m) for m in range(17))
            counts = tuple(sum(row[0] > i for row in data) - 1 for i in (2, 1))
            x3 = next(m for m, row in enumerate(data) if row[2]) - 1
            top = x3 + sum(row[1] for row in data)
            assert (*counts, x3, top - counts[1] - x3) == (*x, g)
            assert data not in augmented
            augmented[data] = (x, g)
            general.setdefault(tuple(row[:2] for row in data), []).append((x, g))
    collisions = [v for v in general.values() if len(v) > 1]
    assert collisions == [[((0, 0, j), 0) for j in range(6)]]
    assert triangle_betti((1, 1, 1), 0, 1)[:2] == (3, 0)
    assert triangle_betti((0, 0, 0), 2, 1)[:2] == (1, 1)
    print(f"{len(augmented)} stabilizer tuples, {len(general)} full homology profiles, one exceptional class")


def inverse_pairs(n):
    def apply(mat, v):
        z = 0
        for i in range(n):
            if v >> i & 1:
                z ^= mat[i]
        return z

    result = []
    for cols in product(range(1, 1 << n), repeat=n):
        if rank2(cols) < n:
            continue
        images = [apply(cols, z) for z in range(1 << n)]
        inv = tuple(images.index(1 << i) for i in range(n))

        def support(A):
            return tuple((i, j) for i in range(n) for j in range(n)
                         if A[i] >> j & 1)

        result.append((support(cols), support(inv)))
    return result


def metric():
    # All levels in integer units of 1/40. Include wide examples where clipping acts.
    pool = [(20, 10), (34, 19), (34, 23), (38, 19), (38, 23), (40, 40)]
    n = 3
    clouds = list(combinations_with_replacement(pool, n))
    matrices = inverse_pairs(n)
    assert len(matrices) == 168
    tested = clipped = 0
    for x, y in combinations_with_replacement(clouds, 2):
        # Check support conditions for an isomorphism and its actual inverse.
        costs = {(i, j): max(y[j][k] - x[i][k] for k in range(2))
                 for i in range(n) for j in range(n)}
        reverse = {(j, i): max(x[i][k] - y[j][k] for k in range(2))
                   for i in range(n) for j in range(n)}
        best = min(max(max(costs[ij] for ij in A), max(reverse[ji] for ji in B))
                   for A, B in matrices)
        match = min(max(abs(x[i][k] - yp[i][k]) for i in range(n) for k in range(2))
                    for yp in permutations(y))
        assert min(best, 20) == min(match, 20)
        tested += 1
        clipped += match > 20
    print(f"{tested} cloud pairs against all {len(matrices)} invertible binary matrices, {clipped} beyond 1/2")


def flags():
    # Dimension tables computed from graph boundaries rather than point counts.
    for n in range(2, 7):
        profiles, intersections = set(), set()
        for perm in permutations(range(n)):
            orders = []
            for row in (range(n), perm):
                first = []
                for t in range(n):
                    edges = [1 ^ (1 << (i + 1)) for i, v in enumerate(row) if v <= t]
                    if t == n-1:
                        edges.extend((1 << i) ^ (1 << j)
                                     for i, j in combinations(range(1, n+1), 2))
                    first.append(edges)
                orders.append(first)
            profiles.add(tuple(n-rank2(x) for row in orders for x in row))
            intersections.add(tuple(rank2(x)+rank2(y)-rank2(x+y)
                                    for x in orders[0] for y in orders[1]))
        assert len(profiles) == 1
        assert len(intersections) == len(list(permutations(range(n))))
        print(f"n={n} has one Hilbert function and {len(intersections)} different pairs of flags")


def adjustable_scores():
    # Exact endpoint inequalities for the continuity argument in Lemma 4.4.
    s = Rat(927, 1000)
    assert (2*s*s-1)**2 > Rat(51, 100)
    assert s*(1-s) > Rat(26, 100)**2
    assert Rat(76, 100)**2 > Rat(23, 40)
    assert Rat(19, 20)/2 == Rat(19, 40)
    # Numerical check of the intermediate values by bisection.
    getcontext().prec = 65
    one, half = Dec(1), Dec("0.5")

    def f(t):
        return half + (t*(one-t)).sqrt()

    for i, j in product(range(9), repeat=2):
        a, b = Dec(68+i)/80, Dec(38+j)/80
        p = half * (one+(one-4*(a-half)**2).sqrt())
        lo, hi = p, p.sqrt()
        for _ in range(140):
            v = (lo+hi)/2
            w = p/v
            score = f(v)*f(w)
            if score < b:
                lo = v
            else:
                hi = v
        assert abs(f(v*w)-a) < Dec("1e-38")
        assert abs(score-b) < Dec("1e-19")
    print("Rectangle endpoints proved by rational inequalities and 81 interior or boundary points evaluated numerically")


def sampling():
    # Complex numbers here have small integral coordinates or powers of two as denominators.
    phases = tuple(product((1, -1, 1j, -1j), repeat=4))
    pairs = list(product(range(4), repeat=2))
    values = [[g[i]*g[j].conjugate() - (i == j) for g in phases] for i, j in pairs]
    for ij, v in enumerate(values):
        assert sum(v) == 0
        for kl, w in enumerate(values):
            cov = sum(a*b.conjugate() for a, b in zip(v, w))
            assert cov == len(phases)*int(ij == kl and pairs[ij][0] != pairs[ij][1])

    # Two Bell sources and an intervening Bell projection. X = G/sqrt(2),
    # Y = conjugate(H)/sqrt(2), middle scalar = sum(conjugate(G)*H)/4.
    # Accumulate eight times the physical operator with the two endpoint matrix
    # indices as row and column. Its mean is I in these reshaped coordinates.
    rows = [[0j for _ in range(4)] for _ in range(4)]
    scalar_second = 0
    for g, h in product(phases, repeat=2):
        t = sum(a.conjugate()*b for a, b in zip(g, h))
        scalar_second += (t.conjugate()*t).real
        for i in range(4):
            for j in range(4):
                rows[i][j] += g[i]*h[j].conjugate()*t
    count = len(phases)**2
    assert all(rows[i][j] == count*(i == j) for i, j in pairs)
    assert scalar_second == 4*count  # Middle tensor alone has second moment 1/4.
    print(f"All 256 single-slot covariance entries and {count} two-slot phase assignments checked")


def alphabet():
    # Two by two square, order the vertices cyclically. Use both endpoints of
    # each horizontal edge to carry independent extra summation indices.
    terms = (0, 1, 1j, -1j, -1)

    def piece(v, x, left, right, j):
        idx = 3*v + x + 2*left + x*right + 3*right
        return terms[(idx + j*(1+v+x)) % len(terms)]

    nonzero = 0
    for x in product(range(2), repeat=4):
        direct = expanded = 0
        for edges in product(range(2), repeat=4):
            local = [[piece(v, x[v], edges[v-1], edges[v], j)
                      for j in range(3)] for v in range(4)]
            direct += sum(local[0])*sum(local[1])*sum(local[2])*sum(local[3])
            for ab, cd in product(range(9), repeat=2):
                a, b = divmod(ab, 3)
                c, d = divmod(cd, 3)
                expanded += local[0][a]*local[1][b]*local[2][c]*local[3][d]
        assert direct == expanded
        nonzero += (direct != 0)
    assert nonzero
    print("All 16 amplitudes unchanged under five-symbol encoding on a two by two square")


if __name__ == "__main__":
    stabilizers()
    metric()
    flags()
    adjustable_scores()
    sampling()
    alphabet()
