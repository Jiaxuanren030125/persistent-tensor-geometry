"""Finite exact checks for Brenier.tex, run with python -B verify.py."""
from fractions import Fraction as F
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Run without -O to keep all checks enabled")


def det(b):
    x, y, z = b
    return sum(x[i] * (y[i-2]*z[i-1] - y[i-1]*z[i-2]) for i in range(3))


def minus(b, c):
    return [tuple(x-y for x, y in zip(u, v)) for u, v in zip(b, c)]


def multiply(b, c):
    return [tuple(sum(x*y for x, y in zip(u, v)) % 2 for v in zip(*c)) for u in b]


I = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
P = [(0, 0, 1), (1, 0, 0), (0, 1, 1)]
N = [(0, 1, 0), (1, 0, 1), (1, 0, 0)]
assert [det(a) for a in [P, N, minus(P, I), minus(N, I), minus(P, N)]] == [1, 1, 1, 1, -1]
gl = [a for a in product(product(range(2), repeat=3), repeat=3) if det(a) % 2]
assert len(gl) == 168 and all(multiply(a, P) != multiply(N, a) for a in gl)
print("Five complementary planes and 168 binary anchor automorphisms passed")


def rank(columns):
    pivots = {}
    for v in columns:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def graph_columns(a):
    return [2**i + sum(2**(j+3)*a[j][i] for j in range(3)) for i in range(3)]


def cycle_test(words):
    """Check the kernel of H_1 of the base graph -> H_1 of the attached complex over F2."""
    edges, triangles = {}, []
    def edge(x, y):
        assert x != y
        return 1 << edges.setdefault(tuple(sorted((x, y))), len(edges))
    def triangle(x, y, z):
        triangles.append(edge(x, y) ^ edge(x, z) ^ edge(y, z))
    base = [edge(0, i) ^ edge(i, i+1) ^ edge(i+1, 0) for i in range(1, 13, 2)]
    top = 13
    for word in words:
        path = sum(([0, 2*i+1, 2*i+2] for i in range(6) if word >> i & 1), [])
        size = len(path)
        for i, x in enumerate(path):
            j = (i+1) % size
            y = path[j]
            triangle(top+i, top+j, y)
            triangle(top+i, x, y)
            triangle(top+size, top+i, top+j)
        top += size+1
    rb = rank(triangles)
    assert len(edges)-top+1-rb == 6-rank(words) == rank(triangles+base)-rb
    for word in words:
        cycle = sum(v for i, v in enumerate(base) if word >> i & 1)
        assert rank(triangles + [cycle]) == rb


planes = [[1, 2, 4], [8, 16, 32], *map(graph_columns, (I, P, N))]
for mask in range(32):
    words = sum((v for i, v in enumerate(planes) if mask >> i & 1), [])
    assert rank(words) == min(6, len(words))
    cycle_test(words)
print("All 32 simplicial attachment patterns over F2 passed")


def tensor_test(target):
    """Columns of the Hom constraints for the four arms of the exact star."""
    columns = []
    for j in range(6):
        for i in range(6):
            column = 0
            for arm, domain in enumerate(planes[:4]):
                kill = planes[arm] if arm < 3 else target
                for node, bits in enumerate(domain):
                    value = (1 << i) if (bits >> j & 1) else 0
                    if kill is not None:
                        # Reduce the image modulo the given graph or first/second coordinate plane.
                        for basis in kill:
                            if value & (basis & -basis):
                                value ^= basis
                    column |= value << (6*(3*arm+node))
            columns.append(column)
    return rank(columns)


def multiply8(a, b):
    # F8 defined by x^3 + x + 1.
    accum = 0
    while a:
        if a & 1:
            accum ^= b
        a >>= 1
        b <<= 1
        if b & 8:
            b ^= 11
    return accum


def spectral_test(t):
    rows = []
    for i, domain in enumerate(planes[:4]):
        for bits in domain:
            base = [bits >> j & 1 for j in range(6)]
            a, b = [(0, 1), (1, 0), (1, 1), (t, 1)][i]
            rows.append([v*x for v in (a, b) for x in base])
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            x = row[i]
            if not x:
                continue
            if i in pivots:
                row = [u ^ multiply8(x, v) for u, v in zip(row, pivots[i])]
            else:
                inv = next(c for c in range(1, 8) if multiply8(c, x) == 1)
                pivots[i] = [multiply8(inv, v) for v in row]
                break
    return len(pivots)


assert [tensor_test(k) for k in (None, planes[3], planes[4])] == [36, 33, 36]
for t in range(2, 8):
    t2 = multiply8(t, t)
    t3 = multiply8(t, t2)
    plus, minus = t3 ^ t2 ^ 1, t3 ^ t ^ 1
    assert (plus == 0) != (minus == 0)
    assert spectral_test(t) == (11 if plus == 0 else 12)
print("Ranks 36, 33 and 36, and all six F8 eigenvalue tests passed")


def sparse_rank_mod(p, rows):
    pivots = {}
    for a in rows:
        a = {i: x % p for i, x in a.items() if x % p}
        while a:
            j = min(a)
            factor = a[j]
            if j not in pivots:
                inverse = pow(factor, -1, p)
                pivots[j] = {i: x*inverse % p for i, x in a.items()}
                break
            for i, x in pivots[j].items():
                v = (a.get(i, 0) - x*factor) % p
                if v:
                    a[i] = v
                else:
                    a.pop(i, None)
    return len(pivots)


def large_pair(n, p):
    dim = 4*n
    def matrix(plus):
        arr = [dict() for _ in range(dim)]
        for i in range(2*n):
            arr[2*i][2*i+1] = -1
            arr[2*i+1].update({2*i: 1, 2*i+1: 1})
        for i in range(1, 2*n):
            if i == (n if plus else n-6):
                continue
            for j in (2*i-2, 2*i-1):
                if plus:
                    arr[j][j+2] = 1
                else:
                    arr[j+2][j] = 1
        return arr
    b0, b1 = matrix(True), matrix(False)
    diff = [{i: a.get(i, 0)-b.get(i, 0) for i in a.keys() | b.keys()} for a, b in zip(b0, b1)]
    assert sparse_rank_mod(p, diff) == dim
    root = next((a for a in range(p) if (a*a-a+1) % p == 0), None)
    factor = [1, -1, 1] if root is None else [-root, 1]
    e, h = len(factor)-1, 2 if p == 3 else 1
    poly = [1]
    for _ in range(n-5):
        new = [0]*(len(poly)+e)
        for i, a in enumerate(poly):
            for j, b in enumerate(factor):
                new[i+j] += a*b
        poly = new
    size = e*(n-5)
    assert len(poly) == size+1 and poly[-1] == 1
    # Enforce B D = D J column by column, with J the companion of g^(n-5).
    def rows(matrix):
        for j in range(size):
            for i, b in enumerate(matrix):
                row = {k*size+j: x for k, x in b.items()}
                entries = [(j+1, -1)] if j+1 < size else enumerate(poly[:-1])
                for k, value in entries:
                    q = i*size+k
                    row[q] = row.get(q, 0)+value
                yield row
    nullities = [size*dim-sparse_rank_mod(p, rows(b)) for b in (b0, b1)]
    assert nullities == [2*h*size, 2*h*size-h*e]
    return tuple(nullities)


print("Large pair n=12, intertwiner nullities", {p: large_pair(12, p) for p in (2, 3, 5, 7)})


def sweeps():
    weights = [F(1, 8), F(1, 16), F(1, 32)]
    tgrid = [(-w, F(), w) for w in weights]
    # Coordinates with the infinite geometric tail retained and just three readings used.
    points = [(6+8*sum(weights[:i]), 2+16*weights[i]) for i in range(3)]
    count = 0
    for t in product(*tgrid):
        entries = [(2, 8, 0), (3, 7, 1), (4, 6, 2)]
        for i, (x, y) in enumerate(points):
            entries.extend([(x, y-t[i], 3), (x, y+t[i], 4)])
        def kernel(x, y):
            return {i for u, v, i in entries if u <= x and v <= y}
        for i, ((x, y), w) in enumerate(zip(points, weights)):
            for shift in (-w/2, F(), w/2):
                # X(p) = M(t)(p+shift). The translation has interleaving cost at most |shift|.
                cut = w
                last = 36
                for k in range(-16, 17):
                    v = w*k/16
                    assert not kernel(1-v+shift, 1-v+shift)
                    assert all(kernel(m+F(1,4)+v+shift, 10-m+F(1,4)+v+shift) == {m-2}
                               for m in (2, 3, 4))
                    active = kernel(x+2*w+v+shift, y+v+shift)
                    assert active <= {3, 4}
                    value = 27 if len(active) == 2 else 33 if 3 in active else 36
                    assert value <= last and (value < 36) == (v+shift >= -t[i])
                    if value < 36:
                        cut = min(cut, v)
                    last = value
                    count += 1
                assert abs(-cut-t[i]) <= abs(shift)
    return count


print(sweeps(), "rank sweep checks including translated diagrams passed")


def sign_erosions():
    # All coordinates are scaled by 32. Probe each first activation from both diagrams.
    weights = [4, 2, 1]
    points = [(192+8*sum(weights[:i]), 64+16*weights[i]) for i in range(3)]
    def stack(a, b):
        if not a or not b:
            return 6
        if len(a) == len(b) == 2:
            return 0
        return 3 if a & b else 6
    def signs(t, x, y):
        return {bit for (p, q), z in zip(points, t) for bit in (-1, 1)
                if p <= x and q+bit*z <= y}
    def detects(t, u, delta, arity):
        targets = [(x, y-abs(z)) for (x, y), z in zip(points, t)]
        k = [signs(t, x, y) for x, y in targets]
        l = [signs(u, x+delta, y+delta) for x, y in targets]
        return any(stack(k[i], k[j]) < stack(l[i], l[j])
                   for i in range(3) for j in range(3) if arity == 2 or i == j)
    grid = list(product(*[(-a, 0, a) for a in weights]))
    for t, u in product(grid, repeat=2):
        e1 = max(abs(abs(x)-abs(y)) for x, y in zip(t, u))
        e2 = min(max(abs(x+s*y) for x, y in zip(t, u)) for s in (-1, 1))
        for arity, distance in enumerate((e1, e2), 1):
            for delta in range(distance+1):
                found = detects(t, u, delta, arity) or detects(u, t, delta, arity)
                assert found == (delta < distance)
    return len(grid)**2


print(sign_erosions(), "ordered diagram pairs, single and stacked erosion witnesses passed")


def solve(a, y):
    rows = [list(r)+[b] for r, b in zip(a, y)]
    for i in range(len(rows)):
        c = rows[i][i]
        assert c > 0
        rows[i] = [x/c for x in rows[i]]
        for j in range(len(rows)):
            if j != i:
                rows[j] = [x-rows[j][i]*z for x, z in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


def response(h, z):
    # Prescribe cells and reconstruct a continuous convex width.
    b, l = z*h, h*h/1024
    # Dyadic h = 2^(-4t), so both fractional powers are rational.
    t = (h.denominator.bit_length()-1)//4
    slope = [-F(1, 2), b, F(1, 2**(2*t)), F(3, 4)]
    s = F(1, 2**(t+4))
    x = [-1, -1+l, 1-s-l, 1-l, 1]
    c = [h+(b-slope[0])*x[1], h]
    for i in (2, 3):
        c.append(c[-1]+(slope[i-1]-slope[i])*x[i])
    width = lambda i, u: c[i]+slope[i]*u
    d = [y-x0 for x0, y in zip(x, x[1:])]
    def masses(a):
        u = [-1]+[(a[i-1]-a[i])/(slope[i]-slope[i-1]) for i in range(1, 4)]+[1]
        assert u == sorted(u) and min(a[i]+slope[i]*u[i] for i in range(4)) > 0
        return [(2*a[i]+slope[i]*(u[i]+u[i+1]))*(u[i+1]-u[i])/4 for i in range(4)]
    mu = masses(c)
    assert mu[1]*64 > 63*sum(mu) and sum(mu) < F(1, 32)
    mat = [[F(i == j)*d[i] for j in range(4)] for i in range(4)]
    for i in range(3):
        tcut = x[i+1]
        assert width(i, tcut) == width(i+1, tcut)
        coeff = width(i, tcut)/(slope[i+1]-slope[i])
        for j in (i, i+1):
            mat[j][j] += coeff
            mat[j][2*i+1-j] -= coeff
    q = solve(mat, [0, 2, 0, 0])
    assert q[1] >= q[0] > F(3, 4) and q[1] >= q[2] >= q[3] > 0
    if t == 5:
        # The small-width requirement matters numerically for this example.
        assert F(1, 4) < q[3] < F(1, 2)
    else:
        assert q[3] < F(1, 4)
    assert sum(a*b for a, b in zip(d, q)) == 2
    vals = [width(i, x[i])*q[i] + slope[i]*sum(d[j]*q[j] for j in range(i, 4))
            for i in range(1, 4)]
    assert len(set(vals)) == 1
    # A centred difference of quadratic masses gives the exact differential.
    for r in product((-1, 1), repeat=4):
        dt = l/256
        u, v = [masses([ci+sign*dt*ri for ci, ri in zip(c, r)]) for sign in (1, -1)]
        dm = [(a-b)/(2*dt) for a, b in zip(u, v)]
        assert [2*a for a in dm] == [sum(a*b for a, b in zip(row, r)) for row in mat]
        assert sum(a*b for a, b in zip(dm, q)) == r[1]


for power in (5, 6, 7, 8):
    for z in (F(21, 100), F(3, 10)):
        response(F(1, 2**(4*power)), z)
print("128 exact mass derivatives, dual responses and conserved quantities passed")


def compensate(m):
    # Explicit finite instances via Lagrange interpolation on odd nodes.
    b = F(1, 2**23)
    k = F(1, 256)
    nodes = [F(2*i-m, m) for i in range(m+1)]
    def weight(x, a):
        return prod((x-y)/(a-y) for y in nodes if y != a)
    r = [-(1-k)*(weight(b, a)-weight(-b, a))/(2*k) for a in nodes]
    assert sum(map(abs, r)) <= 1
    law = [(b, 1-k), (F(), k*(1-sum(map(abs, r))))]
    law.extend((a if u >= 0 else -a, k*abs(u)) for a, u in zip(nodes, r))
    assert sum(mass for _, mass in law) == 1
    for i in range(m+1):
        assert sum(mass*(x**i-(-x)**i) for x, mass in law) == 0


for degree in (3, 5, 7, 9, 11, 13):
    compensate(degree)

p = q = [1]
for _ in range(9):
    p, q = p+q, p+[-v for v in q]
    assert set(p+q) <= {1, -1}
    for j in range(len(p)):
        val = sum(a*b for u in (p, q) for a, b in zip(u, u[j:]))
        assert val == (2*len(p) if j == 0 else 0)
assert F(9, 100)-2*(F(21, 100)*F(61, 100)-F(1, 10)) > 0
assert F(12, 100)-2*(1-F(1, 128)+F(3, 10)*F(6, 10)-F(111, 100)) < 0
print("Six reflected moment pairs, nine sign recursions and calibration signs passed")
