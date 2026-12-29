"""Independent small checks of REPORT.md, using exact finite arithmetic."""

from itertools import combinations, product
from math import gcd, prod

if not __debug__:
    raise SystemExit("Please run Python without -O")


def binary_rank(columns):
    pivots = {}
    for w in columns:
        while w:
            j = w.bit_length()
            if j not in pivots:
                pivots[j] = w
                break
            w ^= pivots[j]
    return len(pivots)


def dot(a, b):
    return (a & b).bit_count() % 2


def subspaces(bits):
    """Bit mask of the elements of each binary subspace by echelon bases."""
    for dim in range(bits + 1):
        for pivot in combinations(range(bits), dim):
            free = [(r, j) for r, i in enumerate(pivot) for j in range(i + 1, bits)
                    if j not in pivot]
            for choice in range(1 << len(free)):
                basis = [1 << j for j in pivot]
                for h, (r, j) in enumerate(free):
                    basis[r] |= ((choice >> h) & 1) << j
                span = [0]
                for v in basis:
                    span += [v ^ w for w in span]
                yield sum(1 << w for w in span)


def check_support():
    # 2-by-3 binary matrices, with supports in the three-coordinate copy space.
    masks = [sum(1 << x for x in range(64)
                 if C >> (x & 7) & 1 and C >> (x >> 3) & 1) for C in subspaces(3)]
    profiles = [tuple((space & c).bit_count() for c in masks) for space in subspaces(6)]
    assert len(masks) == 16 and len(profiles) == 2825
    for i in range(len(masks)):
        values = {}
        for v in profiles:
            assert values.setdefault(v[:i] + v[i+1:], v[i]) == v[i]
    print("Binary support profiles", len(profiles), "all 16 one-entry omissions passed")


def check_diamond():
    # Dimension vector (1,2,2,1). Each reduced nonzero side has dimension 1.
    gl = [t for t in range(16) if binary_rank([t & 3, t >> 2]) == 2]

    def act(t, x):
        return dot(t & 3, x) + 2 * dot(t >> 2, x)

    def orbit(c, r):
        return min((act(t, c), s) for t in gl for s in range(4)
                   if all(dot(s, act(t, x)) == dot(r, x) for x in range(4)))

    classes = {}
    n = 0
    for a, b, c, d in product(range(4), repeat=4):
        if dot(a, c) != dot(b, d):
            continue
        n += 1
        y = dot(a, c)
        o = (orbit(a, c), orbit(b, d))
        sig = tuple(binary_rank([i*a + j*(b << 2) + k*(y << 4)] +
                                [l*((c >> h) & 1) << 4 for h in range(2)] +
                                [r*((d >> h) & 1) << 4 for h in range(2)])
                    for i, j, k, l, r in product([0, 1], repeat=5))
        assert classes.setdefault(sig, o) == o
    assert len(classes) == len(set(classes.values())) == 17 and n == 136
    print("Diamond diagrams, 32 strict probes each", n, "isomorphism classes", len(classes))


def check_shared_grade():
    # A,B < P < C,D. Compare all one-copy strict coefficient choices.
    def rank(v, entries):
        la, lb, hc, hd, ac, ad, bc, bd = entries
        cols = [la*x + 16*ac*x + 64*ad*x for x in (1, 2)]
        cols += [lb*(x | (4 if x == 2 else 0)) + 16*bc*x + 64*bd*x for x in (1, 2)]
        cols += [16*hc*x + 64*hd*x for x in (1, 2)] + [0, 64*hd*v]
        return binary_rank(cols)

    assert [rank(v, (1, 1, 1, 1, 1, 0, 0, 0)) for v in (1, 2)] == [6, 7]
    separated = [e for e in product([0, 1], repeat=8) if rank(1, e) != rank(2, e)]
    assert all(all(e[:4]) for e in separated)
    print("Strict five-grade tests with one copy per side, separating", len(separated))


def check_interior():
    # Two binary cubics. W has dimension 6 and P has dimension 18.
    def companion(f, u):
        return ((u << 1) & 7) ^ (f if u & 4 else 0)

    def low(i, x):
        return (x, x | ((x >> 3) << 6), x | ((x & 7) << 9))[i]

    def high(f, i, z):
        x = z & 63
        a = (z >> 12) & 7
        b = (z >> 15) & 7
        return (x, x ^ a ^ (a << 3), x ^ b ^ (companion(f, b) << 3))[i]

    def column(f, g, r):
        # Rows are the P, D, E, F targets, each with three copies.
        u, v, w, y = (r & ((1 << 18) - 1), (r >> 18) & ((1 << 18) - 1),
                      (r >> 36) & ((1 << 18) - 1), r >> 54)
        result = 0
        for h in range(3):
            x = (y >> (18*h)) & ((1 << 18) - 1)
            a, b, c = [(z >> (6*h)) & 63 for z in (u, v, w)]
            result |= (low(0, a) ^ low(1, b) ^ low(2, c)) << (18*h)
            result |= high(f, 0, x) << (54 + 6*h)
            result |= (high(f, 1, x) ^ b ^ c) << (72 + 6*h)
            result |= (high(f, 2, x) ^ b) << (90 + 6*h)
            for j in range(3):
                if companion(g, 1 << h) >> j & 1:
                    result ^= c << (90 + 6*j)
        return result

    for f, g in product((3, 5), repeat=2):
        assert binary_rank(column(f, g, 1 << j) for j in range(108)) == 90 - 3*(f == g)
    print("Interior-grade selectors, ranks 87 and 90, cost 216")

    # Generalized rank by the block formula for kernel -> cokernel.
    edges = [(i, 3) for i in range(3)] + [(3, 4+j) for j in range(3)]
    all_outer_pairs = list(product(range(3), repeat=2))
    edges += [(i, 4+j) for i, j in all_outer_pairs]
    for p, (i, j) in enumerate(((i, j) for i, j in all_outer_pairs if i != j), 7):
        edges.extend([(i, p), (p, 4+j)])
    dim = [6]*13
    dim[3] = 18
    def generalized(f, vertices, arrows):
        start, d = {}, 0
        for i in vertices:
            start[i] = d
            d += dim[i]
        base = min(vertices)
        kernel, relations = [], []
        for i, j in arrows:
            rows = [1 << (start[j]+v) for v in range(dim[j])]
            for u in range(dim[i]):
                t = 1 << (start[i]+u)
                value = (low(i, 1 << u) if j == 3 else high(f, j-4, 1 << u)
                         if i == 3 else 1 << u)
                relations.append(t ^ (value << start[j]))
                while value:
                    v = value.bit_length() - 1
                    value ^= 1 << v
                    rows[v] ^= t
            kernel.extend(rows)
        # Transpose the kernel equations. Relations are already columns.
        cols = [0]*d
        for j, row in enumerate(kernel):
            while row:
                v = row.bit_length() - 1
                row ^= 1 << v
                cols[v] |= 1 << (d+j)
        for v in range(start[base], start[base] + dim[base]):
            cols[v] |= 1 << v
        return binary_rank(cols + relations) - binary_rank(kernel) - binary_rank(relations)

    count = 0
    for mask in range(1, 1 << 13):
        vertices = {i for i in range(13) if mask >> i & 1}
        arrows = [(i, j) for i, j in edges if i in vertices and j in vertices]
        seen = {min(vertices)}
        while True:
            bigger = seen | {t for e in arrows if set(e) & seen for t in e}
            if bigger == seen:
                break
            seen = bigger
        if seen == vertices:
            assert generalized(3, vertices, arrows) == generalized(5, vertices, arrows)
            count += 1
    print("Connected nonempty restrictions of the 13-cell support", count)


def check_fourier():
    # T is a list of three 2-by-2 binary matrices, written in row-major bits.
    def entry(a, i, j):
        return a >> (2*i + j) & 1

    def matrix_entry(x, a, y, r, s):
        return sum(entry(x, i, r) * entry(a, i, j) * entry(y, j, s)
                   for i, j in product(range(2), repeat=2)) % 2

    A = (9, 6, 11)
    freq = [0] * 4096
    for x, y in product(range(16), repeat=2):
        z = sum(matrix_entry(x, a, y, r, s) << (4*h + 2*r + s)
                for h, a in enumerate(A) for r, s in product(range(2), repeat=2))
        freq[z] += 1
    for bit in range(12):
        for i in range(4096):
            j = i ^ (1 << bit)
            if j > i:
                freq[i], freq[j] = freq[i] + freq[j], freq[i] - freq[j]
    for choice, transform in enumerate(freq):
        T = [(choice >> (4*h)) & 15 for h in range(3)]
        rows = [sum((sum(entry(a, i, j)*entry(t, r, s) for a, t in zip(A, T)) % 2)
                    << (2*j + s) for j, s in product(range(2), repeat=2))
                for i, r in product(range(2), repeat=2)]
        assert transform == 1 << (8 - binary_rank(rows))
    print("Binary Fourier coefficients", len(freq))


def divmod2(x, y):
    q = 0
    while x.bit_length() >= y.bit_length():
        i = x.bit_length() - y.bit_length()
        x ^= y << i
        q ^= 1 << i
    return q, x


def gcd2(x, y):
    while y:
        x, y = y, divmod2(x, y)[1]
    return x


def square(x, modulus):
    z = 0
    while x:
        i = x.bit_length() - 1
        x ^= 1 << i
        z |= 1 << (2 * i)
    return divmod2(z, modulus)[1]


def primitive_factor(n, primes):
    # The binary cyclotomic factors all have degree ord_n(2).
    f = (1 << n) | 1
    for p in primes:
        f, rem = divmod2(f, gcd2(f, (1 << (n // p)) | 1))
        assert rem == 0
    degree = next(i for i in range(1, n) if pow(2, i, n) == 1)
    for i in range(n):
        if f.bit_length() - 1 == degree:
            return f
        tr = 0
        z = 1 << i
        for _ in range(degree):
            tr ^= z
            z = square(z, f)
        q = gcd2(f, tr)
        if 1 < q < f:
            f = q
    raise AssertionError("trace split failed")


def spectra(ns, primes):
    n = prod(ns)
    modulus = primitive_factor(n, primes)
    powers = [divmod2(1 << j, modulus)[1] for j in range(n)]
    assert len(set(powers)) == n and divmod2(1 << n, modulus)[1] == 1
    sets = [[0, 4], [0, 4]]
    for eps in product([0, 1], repeat=len(ns)):
        residues = [1 + b * (v // p) for b, v, p in zip(eps, ns, primes)]
        sets[sum(eps) % 2].append(next(
            x for x in range(n) if all(x % v == t for v, t in zip(ns, residues))))

    def spectrum(steps):
        result = []
        for u in range(n):
            z = 0
            for x, y in product(steps, repeat=2):
                z ^= powers[u * (x - y) % n]
            result.append(z)
        return result

    zs = [spectrum(s) for s in sets]
    delta = next(i for i in range(1, n) if pow(2, i, n) in (1, n - 1))
    primitive = [u for u in range(n) if gcd(u, n) == 1]
    for b in range(2):
        values = {zs[b][u] for u in primitive}
        assert 0 not in values and len(values) * 2 == len(primitive)
        assert values.isdisjoint(zs[1 - b])
        for u in primitive:
            assert square(zs[b][u], modulus) == zs[b][2 * u % n]
        assert all(zs[0][u] == zs[1][u] for u in range(n) if gcd(u, n) != 1)
    print("Fourier spectra", ns, "N", n, "delta_2", delta,
          "side at m=2", (delta + 1) // 2)


def check_unbalanced():
    # Both first digit slots on the row side, both second slots on the column side.
    a, b = 27, 25
    def rows(bit):
        sets = {(0, 0), (4, 4)} | {
            (1 + i * 9, 1 + (i ^ bit) * 5) for i in (0, 1)}
        table = [sum(1 << (b * x + y) for x in range(b) for y in range(b)
                     if (t, (x + y) % b) in sets) for t in range(a)]
        return [table[(x + y) % a] for x in range(a) for y in range(a)]
    lhs, rhs = rows(0), rows(1)
    active = [i for i in range(a * a) if sum(divmod(i, a)) % a in (1, 10)]
    update = 0
    for i in active:
        update ^= lhs[i]
    for i in active:
        lhs[i] ^= update
    assert update and lhs == rhs
    print("Unbalanced correction verified", len(lhs), "by", b * b)


# F4 in polynomial basis (1,w), w^2=w+1. The three F2 quartics below
# have coefficients in ascending order and the leading 1 is omitted.
W = [0, 2, 3, 1]
F = [(1, 1, 0, 0), (1, 0, 0, 1), (1, 1, 1, 1)]


def mul(a, b):
    return (a if b & 1 else 0) ^ (W[a] if b & 2 else 0)


def columns(f, arm, basis):
    # Expand F4 columns into two binary columns for each F4 generator.
    for v in basis:
        for j in range(4):
            w = 1 << j
            t = 1 << (j + 1) if j < 3 else sum(c << i for i, c in enumerate(f))
            mask = (w, w << 4, w * 17, w ^ (t << 4))[arm]
            for scalar in (1, 2):
                yield sum(mul(c, scalar) << (16 * r + 2 * i)
                          for r, c in enumerate(v) for i in range(8) if mask >> i & 1)


def check_extensions():
    # All 44 subspaces of F4^3 in reduced row echelon form.
    units = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    spaces = [[], units]
    for a, b in product(range(4), repeat=2):
        spaces.extend([[(1, a, b)], [(1, 0, a), (0, 1, b)]])
    for a in range(4):
        spaces.extend([[(0, 1, a)], [(1, a, 0), (0, 0, 1)]])
    spaces.extend([[units[2]], units[1:]])
    assert len(spaces) == 44
    # The first two subspaces are determined up to GL_3 by two dimensions
    # and the intersection dimension. Use one coordinate pair per orbit.
    pairs = [(spaces.index(units[:i]), spaces.index(units[i - t:i - t + j]))
             for i, j in product(range(4), repeat=2)
             for t in range(max(0, i + j - 3), min(i, j) + 1)]
    mats = [[ [list(columns(f, arm, s)) for s in spaces] for arm in range(4)]
            for f in F]
    trials = 0
    for i, j in pairs:
        for k, l in product(range(44), repeat=2):
            ranks = [binary_rank(A[0][i] + A[1][j] + A[2][k] + A[3][l]) for A in mats]
            assert ranks[0] == ranks[1] == ranks[2] and ranks[0] % 2 == 0
            trials += 1
    print("All F4 three-target subspace quadruples modulo first pair", trials)
    # At four targets, test every irreducible quadratic companion over F4.
    tests = []
    for a, b in product(range(4), repeat=2):
        if any(mul(x, x) ^ mul(b, x) ^ a == 0 for x in range(4)):
            continue
        basis = [[(1, 0, 0, 0), (0, 1, 0, 0)], [(0, 0, 1, 0), (0, 0, 0, 1)],
                 [(1, 0, 1, 0), (0, 1, 0, 1)], [(1, 0, 0, 1), (0, 1, a, b)]]
        ranks = tuple(binary_rank(c for i, s in enumerate(basis)
                                  for c in columns(f, i, s)) // 2 for f in F)
        tests.append(ranks)
    assert len(tests) == 6 and all(sorted(v) == [30, 32, 32] for v in tests)
    assert [sum(v[j] == 30 for v in tests) for j in range(3)] == [2, 2, 2]
    print("All F4 quadratic selectors", tests)


if __name__ == "__main__":
    check_support()
    check_fourier()
    check_diamond()
    check_shared_grade()
    check_interior()
    spectra([243], [3])
    spectra([27, 25], [3, 5])
    check_unbalanced()
    check_extensions()
