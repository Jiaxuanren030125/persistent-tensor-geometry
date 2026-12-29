"""Finite checks for Parallel.tex. Python 3.10+ standard library only.

Examples exercise formulas and the five-subspace encoding. They do not
verify a complexity class, an asymptotic bound, or an upstream theorem.
"""
from itertools import combinations, product
from functools import lru_cache
from random import Random


def transpose(a):
    return list(zip(*a))


def eye(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def zero(n):
    return [(0,) * n] * n


def vec(a):
    return tuple(x for row in a for x in row)


def mat(v, n):
    return [tuple(v[j:j + n]) for j in range(0, len(v), n)]


def plus(a, b, p, coeff=1):
    return [tuple((x + coeff * y) % p for x, y in zip(v, w))
            for v, w in zip(a, b)]


def multiply(a, b, p):
    bt = transpose(b)
    return [tuple(sum(x * y for x, y in zip(row, col)) % p for col in bt)
            for row in a]


def power(a, n, p):
    result = eye(len(a))
    while n:
        if n & 1:
            result = multiply(result, a, p)
        a = multiply(a, a, p)
        n >>= 1
    return result


def subtract(v, w, factor, p):
    return tuple((x - factor * y) % p for x, y in zip(v, w))


def echelon(rows, p):
    basis = {}
    for v in rows:
        v = tuple(v)
        while any(v):
            i = next(i for i, x in enumerate(v) if x)
            if i not in basis:
                inv = pow(v[i], -1, p)
                basis[i] = tuple(x * inv % p for x in v)
                break
            v = subtract(v, basis[i], v[i], p)
    return dict(sorted(basis.items()))


def reduce_mod(v, basis, p):
    for i, w in basis.items():
        if v[i]:
            v = subtract(v, w, v[i], p)
    return v


def kernel(rows, n, p):
    basis = echelon(rows, p)
    for free in range(n):
        if free not in basis:
            v = [0] * n
            v[free] = 1
            for j in reversed(basis):
                v[j] = -sum(x * y for x, y in zip(v, basis[j])) % p
            yield tuple(v)


def rank(rows, p):
    return len(echelon(rows, p))


def blockdiag(a, b):
    return [tuple(v) + (0,) * len(b) for v in a] + [
        (0,) * len(a) + tuple(v) for v in b]


def lincomb(vectors, coeffs, p):
    return tuple(sum(x * c for x, c in zip(col, coeffs)) % p
                 for col in zip(*vectors))


def centralizer(generators, p):
    n = len(generators[0])
    def equations(x):
        return tuple(t for a in generators for t in vec(plus(
            multiply(x, a, p), multiply(a, x, p), p, -1)))
    cols = [equations(mat(v, n)) for v in eye(n * n)]
    return [mat(x, n) for x in kernel(transpose(cols), n * n, p)]


def radical(basis, p):
    n, d = len(basis[0]), len(basis)
    h = 1
    while h < d:
        h *= p
    mult = [[multiply(a, b, p) for b in basis] for a in basis]
    comm = echelon((vec(plus(mult[i][j], mult[j][i], p, -1))
                    for i in range(d) for j in range(i)), p)
    cols = [tuple(c for prod in row
                  for c in reduce_mod(vec(power(prod, h, p)), comm, p))
            for row in mult]
    b = [vec(a) for a in basis]
    return [mat(lincomb(b, v, p), n)
            for v in kernel(transpose(cols), d, p)]


def compare_one_loop(a, b, p):
    basis = centralizer([blockdiag(a, b)], p)
    rad = radical(basis, p)
    m = len(a)
    def corner(space, i, j):
        rows = [tuple(x[r][s] for r in range(i, i + m)
                      for s in range(j, j + m)) for x in space]
        return rank(rows, p)
    def dim(i, j):
        return corner(basis, i, j) - corner(rad, i, j)
    return (dim(0, 0) + dim(m, m) - 2 * dim(0, m), corner(rad, 0, 0))


def classify2(a, p):
    # An independent classification by characteristic and minimal polynomials.
    tr = (a[0][0] + a[1][1]) % p
    det = (a[0][0] * a[1][1] - a[1][0] * a[0][1]) % p
    roots = [x for x in range(p) if (x*x - tr*x + det) % p == 0]
    if not roots:
        return {("quadratic", tr, det): (2, 1)}, 0
    if len(roots) == 2:
        return {("simple", t): (1, 1) for t in roots}, 0
    t = roots[0]
    if a == [(t, 0), (0, t)]:
        return {("simple", t): (1, 2)}, 0
    return {("Jordan", t): (1, 1)}, 1


def check_comparisons():
    rng = Random(98321)
    pairs = 0
    for p in (2, 3, 5):
        matrices = [mat(x, 2) for x in product(range(p), repeat=4)]
        gl = [g for g in matrices if rank(g, p) == 2]
        inputs = (product(matrices, repeat=2) if p == 2 else
                  [(rng.choice(matrices), rng.choice(matrices)) for _ in range(45)]
                  + [(a, a) for a in matrices[:12]])
        for a, b in inputs:
            delta, dj = compare_one_loop(a, b, p)
            x, expected_j = classify2(a, p)
            y, _ = classify2(b, p)
            expected = 0
            for t in x.keys() | y.keys():
                d, _ = x.get(t, y.get(t))
                expected += d * (x.get(t, (0, 0))[1] - y.get(t, (0, 0))[1]) ** 2
            assert (delta, dj) == (expected, expected_j)
            iso = sum(multiply(g, a, p) == multiply(b, g, p) for g in gl)
            count = p ** dj if delta == 0 else 0
            for d, m in x.values():
                for i in range(m):
                    count *= p ** (d * m) - p ** (d * i)
            assert count == iso
            pairs += 1
    print(f"Powered radical, comparison statistic and brute isomorphism counts: {pairs} pairs")


def check_lifts():
    for p in (2, 3, 5):
        z = [[(1, 1, 0), (0, 0, 0), (0, 0, 0)],
             [(0, 0, 0), (0, 1, 0), (0, 0, 0)],
             [(0, 0, 0), (0, 0, 0), (0, 0, 1)]]
        assert multiply(z[0], z[1], p) != zero(3)
        inv = [(1, p - 1, 0), (0, 1, 0), (0, 0, 1)]
        proj = [multiply(x, inv, p) for x in z]
        assert plus(plus(proj[0], proj[1], p), proj[2], p) == eye(3)
        for i, j in product(range(3), repeat=2):
            assert multiply(proj[i], proj[j], p) == (proj[i] if i == j else zero(3))
    print("Nonorthogonal lifts corrected in the triangular algebra for p = 2, 3, 5")


class Field:
    """Small polynomial-basis fields with exhaustive divisor and root tests."""
    def __init__(self, p, degree):
        self.p, self.degree = p, degree
        self.size = p ** degree
        for low in product(range(p), repeat=degree):
            if not low[0]:
                continue
            f = low + (1,)
            if all(not self.divides(g + (1,), f) for d in range(1, degree // 2 + 1)
                   for g in product(range(p), repeat=d)):
                self.mod = f
                break
        else:
            raise AssertionError("No irreducible polynomial found")

    def divides(self, g, f):
        a = list(f)
        for i in range(len(f) - len(g), -1, -1):
            c = a[i + len(g) - 1]
            for j, t in enumerate(g):
                a[i + j] = (a[i + j] - t * c) % self.p
        return not any(a)

    def digits(self, x):
        return tuple((x // self.p ** i) % self.p for i in range(self.degree))

    def pack(self, z):
        return sum((v % self.p) * self.p ** i for i, v in enumerate(z))

    def add(self, x, y):
        return self.pack([a + b for a, b in zip(self.digits(x), self.digits(y))])

    @lru_cache(maxsize=50000)
    def mul(self, x, y):
        p, d = self.p, self.degree
        a = [0] * (2 * d - 1)
        for i, u in enumerate(self.digits(x)):
            for j, v in enumerate(self.digits(y)):
                a[i+j] += u*v
        for i in range(d-2, -1, -1):
            c = a[i+d] % p
            for j in range(d):
                a[i+j] -= c * self.mod[j]
        return self.pack(a[:d])

    def pow(self, a, n):
        if not a:
            if n < 0:
                raise ZeroDivisionError
            return int(n == 0)
        b = 1
        n %= self.size - 1
        while n:
            if n & 1:
                b = self.mul(b, a)
            a = self.mul(a, a)
            n >>= 1
        return b

    def matrix(self, f):
        return transpose([self.digits(f(self.p ** i)) for i in range(self.degree)])


def check_hash():
    rng = Random(8317)
    r, p = 8, 2
    ext = Field(p, 10)
    for _ in range(8):
        while True:
            basis = [tuple(rng.randrange(p) for i in range(r)) for _ in range(r)]
            if rank(basis, p) == r:
                break
        for t in range(ext.size):
            values = []
            for row in basis:
                x = 0
                for c in reversed(row):
                    x = ext.add(ext.mul(t, x), c)
                values.append(x)
            if len(set(values)) == r:
                break
        assert len(set(values)) == r
        fibers = []
        for lam in values:
            v = [ext.add(x, lam) for x in values]
            fibers.append(tuple(1 - (ext.pow(x, ext.size-1) if x else 0) for x in v))
        assert fibers == eye(r)
    print("Eight scrambled split centers of dimension eight separated by polynomial evaluation")


def check_norm_and_split():
    for p, t, s in [(3, 1, 2), (5, 1, 4), (7, 1, 3), (3, 3, 2)]:
        # H = F_{p^(ts)}, T = F_{p^t}, L = F_{p^s}. These choices satisfy t = 1 mod s.
        ext = Field(p, t * s)
        norm_exponent = (ext.size - 1) // (p**t - 1)
        norm = lambda z: ext.pow(z, norm_exponent)
        for rho in range(1, ext.size):
            lam = ext.pow(rho, s)
            if ext.pow(lam, p**t) != lam:
                continue
            if any(ext.pow(lam, p**i) == lam for i in range(1, t)):
                continue
            if any(ext.pow(rho, p**(t*i)) == rho for i in range(1, s)):
                continue
            break
        else:
            raise AssertionError("No auxiliary field example")
        d = ext.pow(rho, -1)
        if s % 2 == 0:
            order = (ext.size - 1) & -(ext.size - 1)
            base = (p**t - 1) & -(p**t - 1)
            zeta = next(x for x in range(1, ext.size)
                        if ext.pow(x, order // 2) == p - 1)
            corr = ext.pow(zeta, base // 2)
            assert norm(corr) == p - 1
            d = ext.mul(d, corr)
        assert ext.mul(norm(d), lam) == 1
        b0 = next(z for z in range(1, ext.size) if norm(z) == lam)
        b = ext.matrix(lambda x: ext.mul(b0, ext.pow(x, p ** t)))
        u = ext.matrix(lambda x: ext.mul(lam, x))
        assert power(b, s, p) == u
        c = multiply(ext.matrix(lambda x: ext.mul(d, x)), b, p)
        assert power(c, s, p) == eye(t * s)
        x = plus(eye(t * s), c, p, -1)
        assert rank(x, p) == t * (s-1)
        assert 0 < rank(x, p) < t * s
    print("Norm correction and proper zero divisors in 4 examples, including nonscalar b^s")

def binary_rank(rows):
    pivots = {}
    for r in rows:
        while r:
            high = r.bit_length()
            if high not in pivots:
                pivots[high] = r
                break
            r ^= pivots[high]
    return len(pivots)


def hom_dimension(source, target):
    n, m = len(source[0]), len(target[0])
    def equations():
        for a, b in zip(source, target):
            for j, col in enumerate(transpose(a)):
                mask = sum(v << k for k, v in enumerate(col))
                for i, row in enumerate(b):
                    yield ((mask << (n*i)) ^
                           sum(1 << (n*k+j) for k, v in enumerate(row) if v))
    return n*m - binary_rank(equations())


def block_rows(blocks):
    return [tuple(x for v in row for x in v)
            for brow in blocks for row in zip(*brow)]


def kronecker(a, b):
    return block_rows([[b if v else zero(len(b)) for v in row] for row in a])


def encode(x, y, field):
    n, d = len(x), field.degree
    used = {0, 1}
    alphas = []
    for a in range(field.size):
        if a not in used:
            used.update(field.pow(a, 2**i) for i in range(d))
            alphas.append(a)
            if len(alphas) == 5:
                break
    diag = [kronecker(eye(n), field.matrix(lambda z: field.mul(a, z)))
            for a in alphas]
    phi = kronecker(eye(n), field.matrix(lambda z: field.mul(z, z)))
    x = kronecker(x, eye(d))
    y = kronecker(y, eye(d))
    i, z, u = eye(n*d), zero(n*d), diag[4]
    t = block_rows([[diag[a] if a == b else z for b in range(4)]
                    for a in range(4)])
    r = block_rows([[u, i, x, y], [z, u, i, phi], [z, z, u, i], [z, z, z, u]])
    return t, r


def check_leaves(t, r):
    b = len(t)
    i, z = eye(b), zero(b)
    leaves = [i+z, z+i, i+i, i+t, i+r]
    for u, v in combinations(leaves, 2):
        assert rank(transpose(u) + transpose(v), 2) == 2*b
    rels = []
    for j in range(3):
        triple = block_rows([leaves[j:j+3]])
        cols = list(kernel(triple, 3*b, 2))
        assert len(cols) == b
        rels += [(0,)*(j*b) + v + (0,)*((2-j)*b) for v in cols]
    assert rank(rels, 2) == 3*b


def check_embedding():
    f = Field(2, 7)
    x = [(0, 1), (0, 0)]
    pairs = [(x, [(0, a), (1, b)]) for a, b in product(range(2), repeat=2)]
    pairs += [([(1, 0), (0, 0)], [(1, 0), (a, 0)]) for a in (0, 1)]
    images = [encode(a, b, f) for a, b in pairs]
    for t, r in images:
        check_leaves(t, r)
    for i, j in product(range(len(pairs)), repeat=2):
        old = hom_dimension(pairs[i], pairs[j])
        new = hom_dimension(images[i], images[j])
        assert old == new, (i, j, old, new)
        if i < 4 and j < 4:
            assert old == (i == j)
    print("Five-leaf encoding over F2: 36 Hom dimensions, 60 complementary pairs, 6 resolutions")


def check_simplicial_model():
    # Two ambient basis circles and three leaf generators. Check the actual matrices
    # of the degree-one inclusions modulo simplicial boundaries with orientation.
    p = 3
    columns = [(1, 0), (0, 1), (2, 1)]
    circles = [(0, 2*i+1, 2*i+2) for i in range(2+len(columns))]
    num_vertices = 2*len(circles)+1
    triangles = []

    def sides(c):
        return list(zip(c, c[1:]+c[:1]))

    for j, coeffs in enumerate(columns):
        word = list(circles[2+j])
        for h, a in enumerate(coeffs):
            u, v, w = circles[h]
            word.extend([u, w, v]*a)
        top = list(range(num_vertices, num_vertices+len(word)))
        num_vertices += len(word)
        for (a, b), (u, v) in zip(sides(top), sides(word)):
            assert u != v
            triangles.extend((s, t, num_vertices) for s, t in sides([a, b, v, u]))
            num_vertices += 1
        triangles.extend((a, b, num_vertices) for a, b in sides(top))
        num_vertices += 1
    edges = sorted({tuple(sorted(e)) for tri in triangles for e in sides(tri)})
    where = {e: i for i, e in enumerate(edges)}

    def loop(cycle):
        row = [0]*len(edges)
        for a, b in sides(cycle):
            row[where[min(a, b), max(a, b)]] = (1 if a < b else p-1)
        return tuple(row)

    b2 = [loop(t) for t in triangles]
    assert rank(b2, p) == len(triangles)
    b1 = [tuple((int(i == b) - int(i == a)) % p for i in range(num_vertices))
          for a, b in edges]
    assert rank(b1, p) == num_vertices-1
    assert len(edges) - rank(b1, p) - len(triangles) == 2
    basis = [loop(c) for c in circles[:2]]
    assert rank(b2+basis, p) == len(triangles)+2
    for j, coeffs in enumerate(columns):
        rel = subtract(loop(circles[j+2]), lincomb(basis, coeffs, p), 1, p)
        assert rank(b2 + [rel], p) == len(triangles)
    print("Triangulated collars over F3: H0 = 1, H1 = 2, H2 = 0, three prescribed class maps")




def check_brick_paths():
    # Enumerate the possible path counts in all edges of an ordered 4-vertex DAG.
    m = 4
    pairs = list(combinations(range(m), 2))
    cases = 0
    for modulus in (2, 3, 4, 9):
        for bits in product(range(2), repeat=len(pairs)):
            edges = dict(zip(pairs, bits))
            d = [tuple(edges.get((i, j), 0) for j in range(m)) for i in range(m)]
            counts = [0] * m
            counts[-1] = 1
            for i in range(m-2, -1, -1):
                counts[i] = sum(d[i][j] * counts[j] for j in range(i+1, m))
            a = plus(eye(m), d, modulus, -1)
            inv = zero(m)
            for j in range(m):
                inv = plus(inv, power(d, j, modulus), modulus)
            assert multiply(inv, a, modulus) == eye(m)
            assert inv[0][-1] == counts[0] % modulus
            base = blockdiag(eye(1), a)
            cols = [tuple(int(i == m-1) for i in range(m))]
            probe = [(0, 1, 0, 0, 0)] + [(0,) * 5] * 4
            changed = [base[0]] + [(cols[0][i],) + a[i] for i in range(m)]
            trans = multiply(blockdiag(eye(1), inv), changed, modulus)
            assert multiply(base, trans, modulus) == changed
            passes = multiply(probe, trans, modulus) == probe
            assert passes == (counts[0] % modulus == 0)
            cases += 1
    print(f"Brick comparison path-count test: {cases} cases over two fields and two rings")



def check_cube():
    checked = 0
    for p in (2, 3):
        for data in product(range(p), repeat=4):
            a = mat(data, 2)
            shear = block_rows([[eye(2), a], [zero(2), eye(2)]])
            assert rank(shear, p) == 4
            equations, relations = [], []
            for v in (0, 2, 4):
                for w in ((v-1) % 6, (v+1) % 6):
                    op = shear if (v, w) == (0, 5) else eye(4)
                    for i in range(4):
                        eq, rel = [0]*24, [0]*24
                        eq[4*w+i], rel[4*v+i] = p-1, p-1
                        for j in range(4):
                            eq[4*v+j], rel[4*w+j] = op[i][j], op[j][i]
                        equations.append(eq)
                        relations.append(rel)
            representatives = [v[:4] + (0,)*20 for v in kernel(equations, 24, p)]
            gr = rank(relations + representatives, p) - rank(relations, p)
            assert gr == 4-2*rank(a, p)
            checked += 1
    print(f"Six-cycle direct limit-to-colimit ranks: {checked} independent checks")


def check_interval_sweeps():
    # Small F2 modules are sums of known intervals and, on the full grid, a
    # three-leaf indecomposable with three different lines at the middle layer.
    # Use sets instead of bases for the two sweeps to verify the recurrences.
    grid = frozenset(product(range(3), repeat=2))

    def le(a, b):
        return a[0] <= b[0] and a[1] <= b[1]

    def interval(s):
        if any(le(a, b) and le(b, c) for a in s for c in s for b in grid-s):
            return False
        seen = {min(s)}
        while True:
            more = {x for x in s-seen if any(le(x, y) or le(y, x) for y in seen)}
            if not more:
                return len(seen) == len(s)
            seen |= more

    all_intervals = []
    for size in range(1, 10):
        all_intervals.extend(frozenset(s) for s in combinations(sorted(grid), size)
                             if interval(frozenset(s)))
    rng = Random(1028)
    queries = 0
    for outer in [grid, frozenset(v for v in grid if 2 <= sum(v) <= 3),
                  frozenset(v for v in grid if 1 <= sum(v) <= 3)]:
        tests = [s for s in all_intervals if s <= outer]
        for repeat in range(4):
            picks = [rng.choice(tests) for _ in range(3)]
            picks.append(picks[0])
            fork = outer == grid
            def width(x):
                return sum(x in s for s in picks) + (
                    0 if not fork or sum(x) < 2 else (1 if sum(x) == 2 else 2))

            def rows(x, y):
                # Matrix for x <= y as a tuple of binary row bitmasks.
                active = [i for i, s in enumerate(picks) if x in s]
                m = [1 << active.index(i) if i in active else 0
                     for i, s in enumerate(picks) if y in s]
                off = len(active)
                if fork and sum(y) >= 2:
                    if sum(x) < 2:
                        m.extend([0]*(1 if sum(y) == 2 else 2))
                    elif x == y and sum(x) == 2:
                        m.append(1 << off)
                    elif sum(x) == 2:
                        m.extend([int(x[0] != 1) << off, int(x[0] != 0) << off])
                    else:
                        m.extend([1 << off, 2 << off])
                assert len(m) == width(y)
                return m

            def evaluate(s, anchor, dual):
                order = (lambda a, b: le(b, a)) if dual else le
                join = min if dual else max

                def push(x, y, v):
                    if dual:
                        out = 0
                        for j, row in enumerate(rows(y, x)):
                            if v & (1 << j):
                                out ^= row
                        return out
                    return sum(((mask & v).bit_count() % 2) << j
                               for j, mask in enumerate(rows(x, y)))

                def minima(subset):
                    return sorted(x for x in subset
                                  if not any(y != x and order(y, x) for y in subset))

                mins = minima(s)
                unary = {x: set(range(1 << width(x))) for x in mins}
                outs = minima({y for y in outer-s if any(order(x, y) for x in mins)})
                for y in outs:
                    x = next(x for x in mins if order(x, y))
                    unary[x] = {v for v in unary[x] if not push(x, y, v)}
                chosen = next(x for x in mins if order(x, anchor))

                def sweep(path):
                    last, possible = path[0], unary[path[0]]
                    for x in path[1:]:
                        if last == chosen:
                            break
                        top = tuple(join(a, b) for a, b in zip(last, x))
                        assert top in s
                        allowed = {push(last, top, v) for v in possible}
                        possible = {v for v in unary[x] if push(x, top, v) in allowed}
                        last = x
                    return possible
                both = sweep(mins) & sweep(mins[::-1])
                return {push(chosen, anchor, v) for v in both}

            for s in tests:
                anchor = sorted(s)[len(s)//2]
                left, right = evaluate(s, anchor, False), evaluate(s, anchor, True)
                pairing = [sum(((x & y).bit_count() % 2) << j
                               for j, y in enumerate(right)) for x in left]
                assert binary_rank(pairing) == picks.count(s)
                queries += 1
    print(f"Two boundary sweeps: {queries} exact interval multiplicities on three grid domains")


def check_torsion():
    rng = Random(92921)
    cases = 0
    for p, a in ((2, 2), (2, 3), (3, 2)):
        modulus = p**a
        mats = [mat(x, 2) for x in product(range(4), repeat=4)] if a == p == 2 else []
        mats.extend(mat(tuple(rng.randrange(modulus) for _ in range(6)), 3)
                    for _ in range(50))

        def val(x):
            if not x:
                return 10**8
            v = 0
            while x % p == 0:
                v += 1
                x //= p
            return v

        def det(u, v):
            return u[0]*v[1]-u[1]*v[0]

        for matrix in mats:
            rows = transpose(matrix)
            n = len(rows)
            cols = rows + [(modulus, 0), (0, modulus)]
            minors = {(i, j): det(cols[i], cols[j]) for i, j in combinations(range(n+2), 2)}
            def coeffs(omit):
                coeff = [0]*(2*n+4)
                for (i, j), d in minors.items():
                    if omit not in (i, j):
                        coeff[i+j] += d*d
                return coeff
            v, weight = min((val(c), i) for i, c in enumerate(coeffs(None)))
            idx = [i for i in range(n+2) if val(coeffs(i)[weight]) > v]
            assert len(idx) == 2
            i, j = idx
            assert 2*val(minors[i, j]) == v
            g = p ** (v//2)
            inv = pow(minors[i, j] // g, -1, modulus)
            gens = []
            for k in range(n+2):
                if k in idx:
                    continue
                x = [0]*(n+2)
                x[k] = 1
                x[i] = (-det(cols[k], cols[j])//g*inv) % modulus
                x[j] = (-det(cols[i], cols[k])//g*inv) % modulus
                gens.append(tuple(x[:n]))
            vectors = list(product(range(modulus), repeat=n))
            sol = {v for v in vectors if not any(lincomb(rows, v, modulus))}
            predicted = {lincomb(gens, c, modulus) for c in vectors}
            assert predicted == sol
            cases += 1
    print(f"Prime-power weighted minimal minor kernel check: {cases} matrices modulo 4, 8, 9")


if __name__ == "__main__":
    check_comparisons()
    check_lifts()
    check_hash()
    check_norm_and_split()
    check_embedding()
    check_simplicial_model()
    check_brick_paths()
    check_interval_sweeps()
    check_cube()
    check_torsion()
    print("All finite checks passed.")
