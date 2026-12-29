"""Exact, dependency-free tests. Run with python verify.py without -O."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from random import Random


def target(q, r):
    return r + (2 if q == 2 else 4) * comb(r + 1, 3)


def rank(q, rows):
    basis = {}
    for row in rows:
        row = tuple(x % q for x in row)
        for i in range(len(row)):
            x = row[i]
            if x:
                if i in basis:
                    row = tuple((a - x*b) % q for a, b in zip(row, basis[i]))
                else:
                    inv = pow(x, -1, q)
                    basis[i] = tuple((a * inv) % q for a in row)
                    break
    return len(basis)


def nullspace(q, n, rows):
    matrix = [list(row) for row in rows]
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((i for i in range(k, len(matrix)) if matrix[i][j] % q), None)
        if i is None:
            continue
        matrix[i], matrix[k] = matrix[k], matrix[i]
        inv = pow(matrix[k][j], -1, q)
        matrix[k] = [(x * inv) % q for x in matrix[k]]
        for i, row in enumerate(matrix):
            if i != k and row[j] % q:
                matrix[i] = [(x - row[j]*y) % q for x, y in zip(row, matrix[k])]
        pivots.append(j)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [0] * n
            v[j] = 1
            for i, a in enumerate(pivots):
                v[a] = -matrix[i][j] % q
            out.append(tuple(v))
    return tuple(out)


@lru_cache(None)
def faces_of(s):
    return [tuple(combinations(range(s), i)) for i in range(s+1)]


FACES = faces_of(4)


def cube(q, n, space, s=4):
    """Compute all homology dimensions, with boundaries in ambient direct sums."""
    all_faces = faces_of(s)
    bases = {f: space(f) for faces in all_faces for f in faces}
    dims = [sum(len(bases[f]) for f in faces) for faces in all_faces]
    ranks = [0]
    for i in range(1, s+1):
        columns = []
        for f in all_faces[i]:
            for v in bases[f]:
                w = [0] * (n * len(all_faces[i-1]))
                for j in range(i):
                    a = n * all_faces[i-1].index(f[:j] + f[j+1:])
                    w[a:a+n] = [(-1)**j * x for x in v]
                columns.append(w)
        ranks.append(rank(q, columns))
    ranks.append(0)
    return tuple(dims[i] - ranks[i] - ranks[i+1] for i in range(s+1))


def hyperplanes():
    cases = 0
    for q, n in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]:
        forms = [v for v in product(range(q), repeat=n) if next(filter(bool, v), 1) == 1]
        for fs in combinations_with_replacement(forms, 4):
            h = cube(q, n, lambda f: nullspace(q, n, [fs[i] for i in f]))
            predicted = len(set(fs))-2 if rank(q, fs) == 2 and all(map(any, fs)) else 0
            assert h[1] == predicted and min(h) >= 0 and h[3:] == (0, 0), (q, n, fs, h)
            cases += 1
    print("Local hyperplane cubes checked", cases)


def multiply(q, a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j] + x*y) % q
    return c


def general_cubes():
    rng = Random(117)
    count = 0
    for q, s, n in product((2, 3, 5), (2, 3, 5, 6), (2, 3, 4)):
        for _ in range(12):
            fs = [tuple(rng.randrange(q) for _ in range(n)) for _ in range(s)]
            r = rank(q, fs)
            homology = cube(q, n, lambda f: nullspace(q, n, [fs[i] for i in f]), s)
            for j, value in enumerate(homology):
                assert 0 <= value <= (comb(s-2, j) if j+1 == r else 0)
            count += 1
    print("Additional local flag cubes checked", count)


def monic_irreducibles(q, e):
    def divides(p, b):
        p = list(p)
        while len(p) >= len(b):
            lead = p[-1]
            for j, x in enumerate(b, -len(b)):
                p[j] = (p[j] - lead*x) % q
            p.pop()
        return not any(p)

    divisors = [v+(1,) for z in range(1, e//2+1) for v in product(range(q), repeat=z)]
    return [v+(1,) for v in product(range(q), repeat=e)
            if not any(divides(v+(1,), b) for b in divisors)]


def crt(q, d, e, n):
    polys = monic_irreducibles(q, e)
    assert len(polys) >= 2*d
    r = d*e*n

    def vectors(block):
        out = []
        for i in range(d):
            for u in range(1, n+1):
                v = [1]
                for j in range(d):
                    for _ in range(n-u if j == i else n):
                        v = multiply(q, v, block[j])
                for j in range(e):
                    row = [0]*j + v
                    out.append((i, u, row + [0]*(r-len(row))))
        assert rank(q, [row for _, _, row in out]) == r
        return out

    births, deaths = vectors(polys[:d]), vectors(polys[d:2*d])
    count = 0
    for a in product(range(n+1), repeat=2*d):
        rows = [v for i, u, v in births if a[i] >= u]
        rows += [v for i, u, v in deaths if a[d+i] >= u]
        assert len(rows) - rank(q, rows) == e*max(0, sum(a)-d*n)
        count += 1
    return count


def crt_cubes():
    count = 0
    for q, s, e in [(2, 4, 4), (2, 6, 5), (7, 6, 1), (11, 8, 1)]:
        if (q, s, e) == (2, 4, 4):
            # The recursive integral construction in the report, reduced mod 2.
            polys = []
            acc = [1]
            for i in range(s):
                v = [0, 1] if i == 0 else [(acc[0]+1) % q] + acc[1:]
                acc = multiply(q, acc, v)
                b = [1]
                for _ in range(e//(len(v)-1)):
                    b = multiply(q, b, v)
                polys.append(b)
        else:
            polys = monic_irreducibles(q, e)[:s]
        for z in range(1, s+1):
            def multiples(face):
                if len(face) >= z:
                    return []
                div = [1]
                for i in face:
                    div = multiply(q, div, polys[i])
                return [[0]*j + div + [0]*(e*z-j-len(div))
                        for j in range(e*z-len(div)+1)]
            actual = cube(q, e*z, multiples, s)
            expected = tuple(e*comb(s-2, j) if j == z-1 else 0 for j in range(s+1))
            assert actual == expected, (q, s, e, z, actual, expected)
            count += 1
    print("CRT local cubes with all homological degrees checked", count)


def presentation(q, m, h, full):
    g = m+h
    polynomial = [1, 1, 1] if q == 2 else [-2, 1]
    e = len(polynomial)-1
    width = (m+e-1)//e
    columns, deaths = [], []
    for j in range(1, m+1):
        col = [1]
        for _ in range(h+j-1):
            col = multiply(q, col, [-1, 1])
        for _ in range((m-j)//e):
            col = multiply(q, col, polynomial)
        columns.append(col + [0] * (g-len(col)))
        deaths.append((width - (m-j)//e, m+1-j))
    assert rank(q, columns) == m
    rows = list(zip(*columns)) if columns else [()] * g
    axes = [range(g+1), range(g+1), range(width+1), range(m+1)]
    basis, kernels, tail = {}, {}, {}
    for x, y, b, d in product(*axes):
        active = [i for i in range(g) if i+1 <= x and g-i <= y]
        indices = [j for j, (a, c) in enumerate(deaths) if a <= b and c <= d]
        outside = [i for i in range(g) if i not in active]
        constraints = [rows[i] for i in outside]
        restricted = [tuple(row[j] for j in indices) for row in constraints]
        value = len(indices) - rank(q, restricted)
        assert value == max(0, len(active)+len(indices)-g)
        kernels[x, y, b, d] = value
        if full:
            constraints += [tuple(int(j == i) for j in range(m))
                            for i in range(m) if i not in indices]
            basis[x, y, b, d] = nullspace(q, m, constraints)
        if b == width and d == m:
            tail[x, y] = len(active)-value
    total, betti = 0, [0] * 5
    for a in product(*(axis[1:] for axis in axes)):
        def lower(f):
            return tuple(t - int(i in f) for i, t in enumerate(a))
        v = sum((-1)**len(f) * kernels[lower(f)] for faces in FACES for f in faces)
        total += abs(v)
        if full and kernels[a]:
            hloc = cube(q, m, lambda f: basis[lower(f)])
            assert sum(hloc) == abs(v) and min(hloc) >= 0, (q, m, h, a, hloc, v)
            betti = [x+y for x, y in zip(betti, hloc)]
    inf = sum(abs(tail[x, y]-tail[x-1, y]-tail[x, y-1]+tail[x-1, y-1])
              for x, y in product(range(1, g+1), repeat=2))
    assert (total, inf) == (target(q, m), (g+m if h else 0))
    if full:
        assert betti[1] == (target(q, m)-m)//2 and betti[3:] == [0, 0]
        if q > 2:
            assert betti[:3] == [comb(m+2, 3), 2*comb(m+1, 3), comb(m, 3)]


def binary_flags(n=3):
    """Exhaust complete flags in dimension 3, fixing the first coordinate flag."""
    def extend(S, v):
        return S | {x ^ v for x in S}

    def flag(vs):
        out = [frozenset({0})]
        for v in vs:
            out.append(extend(out[-1], v))
        return tuple(out)

    coord = [flag(1 << i for i in order) for order in permutations(range(n))]
    flags = {flag(vs) for vs in permutations(range(1, 2**n), n)}
    flags = [f for f in flags if len(f[-1]) == 2**n]

    @lru_cache(None)
    def basis(S):
        rows, span = [], frozenset({0})
        for v in S:
            if v not in span:
                rows.append(tuple((v >> i) & 1 for i in range(n)))
                span = extend(span, v)
        return tuple(rows)

    @lru_cache(None)
    def h1(H):
        # Direct kernel modulo pairwise identifications in four copies of V.
        rows = [v for S in H for v in basis(S)]
        pairs = []
        for i, j in combinations(range(4), 2):
            for v in basis(H[i] & H[j]):
                col = [0] * (4*n)
                col[n*i:n*(i+1)] = col[n*j:n*(j+1)] = v
                pairs.append(col)
        return len(rows)-rank(2, rows)-rank(2, pairs)

    largest = count = 0
    for F in product(coord[:1], coord, flags, flags):
        total = 0
        for a in product(range(1, n+1), repeat=4):
            U = F[0][a[0]].intersection(*(F[i][a[i]] for i in range(1, 4)))
            if len(U) < 4:
                continue
            H = tuple(U & F[i][a[i]-1] for i in range(4))
            if U not in H:
                total += h1(H)
        largest = max(largest, total)
        count += 1
    assert largest == comb(n+1, 3)
    print("Binary complete flag configurations checked", count, "maximum beta1", largest)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    hyperplanes()
    binary_flags()
    for q, m, h in product((2, 3, 5), range(10), range(4)):
        presentation(q, m, h, full=m <= 5)
    print("Polynomial presentations checked", 120, "including 72 full finite cube checks")
    general_cubes()
    settings = [(2, 3, 5, 2), (7, 3, 1, 3), (2, 4, 6, 1), (11, 4, 1, 2), (11, 5, 1, 1)]
    print("CRT higher-dimensional cell ranks checked", sum(crt(*s) for s in settings))
    crt_cubes()
