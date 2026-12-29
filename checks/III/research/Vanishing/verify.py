"""Finite checks for Vanishing.tex. Run with Python 3.10 or later.

The first audit uses ordinary modular elimination. The second builds binary
matrices on the planar cells and checks naturality and both returns directly.
These are tests. The proofs of the general statements are in the paper.
"""

from functools import lru_cache
from itertools import product


def rank_mod(rows, p):
    pivots = {}
    for row in rows:
        x = [a % p for a in row]
        for i, a in enumerate(x):
            if not a:
                continue
            if i not in pivots:
                pivots[i] = [(t * pow(a, -1, p)) % p for t in x]
                break
            for j, b in enumerate(pivots[i]):
                x[j] = (x[j] - a * b) % p
    return len(pivots)


def check_extensions(n, p):
    # Coboundary (R,S) -> (S f_X - f_Y R, S g_X - g_Y R).
    m = n * (n + 1)
    rows = []
    for a, b in product(range(n - 1), range(n + 1)):
        row = [0] * (2 * m)
        row[a * (n + 1) + b] = -1
        row[m + (a + 1) * (n + 1) + b] = -1
        rows.append(row)
    for a, b in product(range(n), range(n + 2)):
        row = [0] * (2 * m)
        if b < n + 1:
            row[a * (n + 1) + b] = 1
        if b > 0:
            row[m + a * (n + 1) + b - 1] = 1
        rows.append(row)

    def functional(x):
        return sum(x[i * (n + 1) + i + 1] - x[m + i * (n + 1) + i]
                   for i in range(n)) % p

    assert len(rows) == rank_mod(rows, p) == 2 * m - 1
    assert all(functional(r) == 0 for r in rows)
    for i, j in product(range(n), repeat=2):
        block = [0] * (2 * m)
        block[i * (n + 1) + j + 1] = 1
        assert functional(block) == int(i == j)


# Binary matrices are represented by tuples of row bitsets.
def ident(d):
    return tuple(1 << i for i in range(d))


def dot(row, matrix):
    out = 0
    while row:
        low = row & -row
        out ^= matrix[low.bit_length() - 1]
        row ^= low
    return out


def mul(left, right):
    return tuple(dot(row, right) for row in left)


def binary_rank(matrix):
    basis = {}
    for x in matrix:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def project_hyperplane(d, beta):
    pivot = (beta & -beta).bit_length() - 1
    left = tuple(1 << i for i in range(d) if i != pivot)
    inc = list(ident(d - 1))
    inc.insert(pivot, sum(1 << i for i, mask in enumerate(left) if mask & beta))
    assert mul(left, inc) == ident(d - 1)
    assert dot(beta, inc) == 0
    return tuple(inc), left


def quotient_line(d, vector):
    pivot = (vector & -vector).bit_length() - 1
    proj = tuple((1 << i) ^ ((1 << pivot) if vector & (1 << i) else 0)
                 for i in range(d) if i != pivot)
    sec = list(ident(d - 1))
    sec.insert(pivot, 0)
    assert mul(proj, sec) == ident(d - 1)
    assert all((row & vector).bit_count() % 2 == 0 for row in proj)
    return tuple(sec), proj


def check_plane(n, H):
    # Start with n copies of Y + X. Only the first pencil map is changed.
    v, w = 2 * n * n, (2 * n + 2) * n
    f, g = [0] * w, [0] * w
    beta = vector = 0
    for j in range(n):
        a, b = j * 2 * n, j * (2 * n + 2)
        for i in range(2 * n):
            k = b + i + int(i >= n - 1)
            f[k] = g[k + 1] = 1 << (a + i)
        beta |= 1 << (a + n + j)
        vector |= 1 << (b + j)
    delta = tuple(beta if vector & (1 << i) else 0 for i in range(w))
    assert binary_rank(delta) == 1
    f1 = tuple(x ^ y for x, y in zip(f, delta))
    g = tuple(g)
    f = tuple(f)

    @lru_cache(None)
    def slots(p):
        x, y = p
        if not (0 <= x <= 4 and 0 <= y <= 1):
            return ()
        if y == 0:
            return tuple(i for i, test in enumerate([2 <= x <= 3, 1 <= x <= 4])
                         if test)
        return tuple(i for i, test in enumerate([1 <= x <= 2, 0 <= x <= 3])
                     if test)

    def width(p, i):
        return w if p[1] == 1 and i == 0 else v

    def dim(p):
        return sum(width(p, i) for i in slots(p))

    @lru_cache(None)
    def basis(stage, p):
        if stage == "C" and p == (2, 0):
            return project_hyperplane(dim(p), beta)
        if stage == "D" and p == (2, 1):
            return quotient_line(dim(p), vector)
        return ident(dim(p)), ident(dim(p))

    @lru_cache(None)
    def grid_arrow(stage, p, q):
        assert p[0] <= q[0] and p[1] <= q[1]
        starts = {}
        offset = 0
        for i in slots(p):
            starts[i] = offset
            offset += width(p, i)
        out = []
        for j in slots(q):
            rows = [0] * width(q, j)
            for i, off in starts.items():
                if p[1] == q[1]:
                    if i != j:
                        continue
                    block = ident(width(p, i))
                elif j == 1:
                    block = ident(v)
                elif i == 1:
                    block = g
                else:
                    block = f1 if stage == "U" else f
                for r, row in enumerate(block):
                    rows[r] ^= row << off
            out.extend(rows)
        return mul(basis(stage, q)[1], mul(tuple(out), basis(stage, p)[0]))

    @lru_cache(None)
    def change(a, b, p):
        assert a == b or a == "C" or b == "D"
        return mul(basis(b, p)[1], basis(a, p)[0])

    points = list(product(range(5), range(2)))
    comparable = [(p, q) for p in points for q in points
                  if p[0] <= q[0] and p[1] <= q[1]]
    assert sum(map(dim, points)) == n * (24 * n + 4)
    for p, q in comparable:
        assert binary_rank(grid_arrow("U", p, q)) == binary_rank(grid_arrow("V", p, q))
        for a in "CUVD":
            for r in points:
                if p[0] <= r[0] <= q[0] and p[1] <= r[1] <= q[1]:
                    assert mul(grid_arrow(a, r, q), grid_arrow(a, p, r)) == grid_arrow(a, p, q)
            for b in "CUVD":
                if a == b or a == "C" or b == "D":
                    assert mul(change(a, b, q), grid_arrow(a, p, q)) == mul(
                        grid_arrow(b, p, q), change(a, b, p))

    # Recover the rank gap from the six-vertex map, on the repeated ladders.
    def probe(stage):
        B3, B2, B5 = (2, 0), (1, 0), (4, 0)
        T1, T3, T4 = (0, 1), (2, 1), (3, 1)
        out = []
        for i in range(n):
            shift_x = dim(B3) * i
            shift_z = dim(B3) * n + dim(T1) * i
            shift_c = dim(B3) * n + dim(T1) * n + dim(B2) * i
            out.extend((a << shift_x) ^ (b << shift_z)
                       for a, b in zip(grid_arrow(stage, B3, T3), grid_arrow(stage, T1, T3)))
            if i + 1 < n:
                out.extend((a << shift_x) ^ (b << shift_c)
                           for a, b in zip(grid_arrow(stage, B3, T4), grid_arrow(stage, B2, T4)))
                out.extend((a << shift_x) ^ (a << (shift_x + dim(B3))) ^ (b << shift_c)
                           for a, b in zip(grid_arrow(stage, B3, B5), grid_arrow(stage, B2, B5)))
        return binary_rank(out)

    assert probe("U") - probe("V") == n

    # Tick coordinates are integers. Every input cell has width 2H+1 ticks.
    L = 2 * H + 1
    center = 2 * L + H
    profiles = ([("U", i) for i in range(H, -1, -1)]
                + [("V", i) for i in range(H + 1)])

    def pos(pt):
        return pt[0] // L, pt[1] // L

    def stage(profile, x):
        kind, ell = profile
        if x < center - ell:
            return "C"
        if x > center + ell:
            return "D"
        return kind

    @lru_cache(None)
    def product_arrow(a, b, p, q):
        return mul(change(a, b, q), grid_arrow(a, p, q))

    def arrow(A, B, pt, qt):
        p, q = pos(pt), pos(qt)
        a, b = stage(A, pt[0]), stage(B, qt[0])
        return product_arrow(a, b, p, q)

    def plus(pt, dx=1, dy=1):
        return pt[0] + dx, pt[1] + dy

    squares = 0
    returns = 0
    for left, right in zip(profiles, profiles[1:]):
        for A, B in [(left, right), (right, left)]:
            for pt in product(range(5 * L), range(2 * L)):
                ph = plus(pt)
                p2 = plus(ph)
                fwd = arrow(A, B, pt, ph)
                assert mul(arrow(B, A, ph, p2), fwd) == arrow(A, A, pt, p2)
                returns += 1
                for dx, dy in [(1, 0), (0, 1)]:
                    qt = plus(pt, dx, dy)
                    qh = plus(qt)
                    assert mul(arrow(B, B, ph, qh), fwd) == mul(
                        arrow(A, B, qt, qh), arrow(A, A, pt, qt))
                    squares += 1

    # Rational samples on a quarter-tick refinement, including equalities.
    maximum = 0
    samples = 0
    for offset in range(4 * L):
        for rad in range(2 * L + 1):
            if not (0 <= offset - rad - 4 and offset + rad + 4 < 4 * L):
                continue
            loss = 0
            for prof in profiles[1:-1]:
                for p in [(2, 0), (2, 1)]:
                    ranks = []
                    for t in [rad, rad + 4]:
                        a = stage(prof, 2 * L + (offset - t) // 4)
                        b = stage(prof, 2 * L + (offset + t) // 4)
                        ranks.append(binary_rank(change(a, b, p)))
                    loss += ranks[0] - ranks[1]
            assert 0 <= loss <= 4
            maximum = max(maximum, loss)
            samples += 1
    assert maximum == 4
    print(f"F2 n={n} H={H} squares={squares} returns={returns} "
          f"quarter-tick (x,radius) tests={samples} max one-sided loss={maximum}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the verification assertions.")
    for prime, size in product([2, 3, 5, 7], range(2, 11)):
        check_extensions(size, prime)
    print("Coboundaries and compressed defect blocks passed for n=2..10 over F2, F3, F5, F7.")
    for size, delay in [(2, 1), (3, 2), (4, 3), (5, 2), (9, 1)]:
        check_plane(size, delay)
