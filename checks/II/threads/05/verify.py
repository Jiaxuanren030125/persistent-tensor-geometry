"""Independent finite checks for the finite-precision note. Python >= 3.10.

Run python -B verify.py, with assertions on. Uses no local data and no floats.
All numbers in the gap table are obtained from integer enclosures.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, isqrt, prod

SITES = ((0, 0, 0), (4, 0, 0), (0, 5, 0), (1, 2, 6))
VEL = ((1, 2, -1), (-2, 1, 0), (3, -1, 2), (0, 2, 3))
PAIRS = list(combinations(range(4), 2))


# Integer polynomials in increasing degree. A coordinate is a polynomial.
def add(p, q):
    return tuple((p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q))))


def neg(p):
    return tuple(-a for a in p)


def mul(p, q):
    w = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            w[i+j] += x*y
    return tuple(w)


def sub(a, b):
    return [add(x, neg(y)) for x, y in zip(a, b)]


def cross(a, b):
    return [add(mul(a[i-2], b[i-1]), neg(mul(a[i-1], b[i-2]))) for i in range(3)]


def dot(a, b):
    s = (0,)
    for x, y in zip(a, b):
        s = add(s, mul(x, y))
    return s


def polynomials(A, B):
    pts = [list(zip(p, q)) for p, q in zip(A, B)]
    edges = [sub(pts[i], pts[j]) for i, j in PAIRS]
    e0, e1, e2 = [sub(pts[i], pts[0]) for i in (1, 2, 3)]
    V = dot(cross(e0, e1), e2)
    normals = []
    for i in range(4):
        a, b, c = [p for j, p in enumerate(pts) if j != i]
        n = cross(sub(b, a), sub(c, a))
        if dot(n, sub(pts[i], a))[0] > 0:
            n = [neg(x) for x in n]
        normals.append(n)
    Q = [dot(e, e) for e in edges]
    F = [dot(n, n) for n in normals]
    C = [dot(normals[i], normals[j]) for i, j in reversed(PAIRS)]
    # Reversing the edge list gives exactly the opposite pairs.
    for q, c, (i, j) in zip(Q, C, reversed(PAIRS)):
        assert add(mul(c, c), mul(q, mul(V, V))) == mul(F[i], F[j])
    return Q, V, F, C


def gcd_degree_mod(p, q, prime):
    def strip(poly):
        a = [x % prime for x in poly]
        while a and not a[-1]:
            a.pop()
        return a
    p, q = strip(p), strip(q)
    while q:
        while len(p) >= len(q):
            u = p[-1]*pow(q[-1], -1, prime)
            for j in range(len(q)):
                p[j-len(q)] -= u*q[j]
            p = strip(p)
        p, q = q, p
    return len(p)-1


def path_check():
    p = 1000003
    assert all(p % k for k in range(2, isqrt(p)+1))
    Q, V, F, _ = polynomials(SITES, VEL)
    G = (1,)
    for f in Q + F + [V]:
        G = mul(G, f)
    d = gcd_degree_mod(G, [k*a for k, a in enumerate(G)][1:], p)
    assert (len(G)-1, G[-1] % p, d) == (31, 414642, 0)
    assert V[0] == 120 and Q[0][1]*Q[1][0] != Q[1][1]*Q[0][0]
    print("path: degree 31, leading coefficient mod 1000003 = 414642, gcd degree 0")
    # Check a nonzero six by six square-root jet minor at the origin.
    jets = []
    for q in Q:
        a = [Fraction(1)]
        for k in range(1, 6):
            c = Fraction(q[k], q[0]) if k < 3 else 0
            a.append((c-sum(a[j]*a[k-j] for j in range(1, k)))/2)
        jets.append(a)
    det = Fraction(1)
    for i in range(6):
        for j in range(i, 6):
            if jets[j][i]:
                if j != i:
                    jets[i], jets[j] = jets[j], jets[i]
                    det = -det
                break
        assert jets[i][i]
        det *= jets[i][i]
        for j in range(i+1, 6):
            x = jets[j][i] / jets[i][i]
            jets[j] = [u-x*v for u, v in zip(jets[j], jets[i])]
    print("det of coefficients 0..5 of lengths divided by initial lengths:", det)


def five_leg_check():
    """All distance, triangle and tetrahedron Gram polynomials in dimension four."""
    A = ((0, 0, 0, 0), (4, 0, 0, 0), (0, 5, 0, 0), (1, 2, 6, 0), (2, 1, 3, 5))
    B = ((1, 2, -1, 1), (-2, 1, 0, 4), (3, -1, 2, -1), (0, 2, 3, 2), (-3, -2, 5, 1))
    points = [list(zip(x, y)) for x, y in zip(A, B)]
    gram = {}
    g = (1,)
    for k in (1, 2, 3):
        for lab in combinations(range(5), k+1):
            vec = [sub(points[j], points[lab[0]]) for j in lab[1:]]
            res = (0,)
            for perm in permutations(range(k)):
                sign = (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(k), 2))
                term = (sign,)
                for i, j in enumerate(perm):
                    term = mul(term, dot(vec[i], vec[j]))
                res = add(res, term)
            assert res[0] > 0
            gram[lab] = res
            g = mul(g, res)
    p = 1000003
    degree = gcd_degree_mod(g, [k*x for k, x in enumerate(g)][1:], p)
    assert (len(g)-1, g[-1] % p, degree) == (90, 829182, 0)
    assert gram[0, 1][1]*gram[0, 2][0] != gram[0, 2][1]*gram[0, 1][0]
    for F in combinations(range(5), 4):
        for edge in combinations(F, 2):
            i, j = edge
            k, l = [v for v in F if v not in edge]
            d, v, w = [sub(points[h], points[i]) for h in (j, k, l)]
            c = add(mul(dot(d, v), dot(d, w)), neg(mul(gram[edge], dot(v, w))))
            a, b = [gram[tuple(sorted((*edge, h)))] for h in (k, l)]
            assert add(mul(c, c), mul(gram[edge], gram[F])) == mul(a, b)
    # Twice the singleton and pair split coefficients, with quarters cleared.
    pairs = list(combinations(range(5), 2))
    faces = list(combinations(range(5), 4))
    for mask in range(1, 31):
        def split(I):
            return int(len({(mask >> i) & 1 for i in I}) > 1)
        assert 2*sum(map(split, faces))-sum(map(split, pairs)) == 4
    print("five legs: degree 90, leading coefficient mod 1000003 = 829182, gcd degree 0")


# Outward rounding on a fixed integer lattice.
S = 1 << 170
OUT = 1 << 90


def up(a, b):
    return -((-a)//b)


@dataclass(frozen=True)
class I:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, y):
        if isinstance(y, int):
            y = point(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        if isinstance(y, int):
            return I(self.lo*y, self.hi*y) if y >= 0 else -self*(-y)
        vals = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(vals)//S, up(max(vals), S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if isinstance(y, int):
            assert y > 0
            return I(self.lo//y, up(self.hi, y))
        assert y.lo > 0
        return self*I(S*S//y.hi, up(S*S, y.lo))

    def sqrt(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*S), isqrt(self.hi*S)+1)


def point(x):
    return I(x*S, x*S)


def atan_small(x):
    assert 0 <= x.lo <= x.hi <= S//2
    a, t = point(0), x
    for j in range(100):
        a = a + (-1)**j*(t/(2*j+1))
        t = t*x*x
    # Alternating tail is positive and at most the first omitted term.
    return I(a.lo, (a+t/201).hi)


PI = 16*atan_small(point(1)/5) - 4*atan_small(point(1)/239)


def angle(c, d, v):
    # Exterior angle has atan2 coordinates (c, d |v|).
    if c == 0:
        return PI/2
    y = d*abs(v)
    assert y.lo > 0
    a = abs(c)
    if a*S <= y.lo:
        x = point(a)/y
        swap = True
    else:
        x = y/a
        swap = False
    b = 2*atan_small(x/(1+(1+x*x).sqrt()))
    if swap:
        b = PI/2-b
    return b if c > 0 else PI-b


def log_small(k):
    # 2 atanh((k-1)/(k+1)) with ratio of consecutive terms at most 1/4.
    x = point(k-1)/(k+1)
    assert 0 <= x.lo <= x.hi <= S//2
    t, a = x, point(0)
    for i in range(100):
        a = a+t/(2*i+1)
        t = t*x*x
    return I(2*a.lo, 2*a.hi + 4*t.hi)


def exp_small(x):
    assert 0 <= x.lo <= x.hi <= 2*S
    t = a = point(1)
    for i in range(1, 81):
        t = t*x/i
        a = a+t
    return I(a.lo, a.hi + 2*(t*x/81).hi)


COLORS = [None]+list(product(range(1, 4), repeat=6))


def centers(num, den):
    # The common dilation den preserves the normalized exponent.
    A = [[den*x+num*y for x, y in zip(a, b)] for a, b in zip(SITES, VEL)]
    Q, V, F, C = polynomials(A, VEL)
    lengths = [point(q[0]).sqrt() for q in Q]
    angles = [angle(c[0], d, V[0]) for c, d in zip(C, lengths)]
    W = sum(d*a for d, a in zip(lengths, angles))/(2*PI)
    assert V[0] > 0 and W.lo > 0
    logs = [log_small(i) for i in (1, 2, 3)]
    factors = [[exp_small(x*d/W) for x in logs] for d in lengths]
    result = [0]
    for color in COLORS[1:]:
        a = prod((row[k-1] for k, row in zip(color, factors)), start=point(1))
        z = (a.lo+a.hi)*OUT//(2*S)
        assert (z-1)*S <= a.lo*OUT <= a.hi*OUT <= (z+1)*S
        result.append(z)
    return result


def decimal(n, digits=18):
    a, b = divmod(n, 10**digits)
    return str(a)+"."+str(b).zfill(digits)


def report(name, result):
    dist, pair = result
    # Each reading adds at most two errors of one unit.
    low, high = dist-4, dist+4
    assert low > 0
    p = 0
    while low*(1 << p) <= 2*OUT:
        p += 1
    assert p > 0 and high*(1 << (p-1)) <= 2*OUT
    ends = decimal(low*10**18//OUT), decimal(up(high*10**18, OUT))
    print(name, "gap in", ends, "minimum p", p)
    print("  witness:", [tuple(COLORS[k] for k in ab if k) for ab in pair])
    return p


def finite_gaps():
    X, Y = centers(-1, 6), centers(1, 2)
    cuts = [tuple(k for k, (i, j) in enumerate(PAIRS) if ((c>>i) ^ (c>>j)) & 1)
            for c in range(1, 8)]
    ranks = [(0,)*7]+[tuple(prod(d[i] for i in c) for c in cuts) for d in COLORS[1:]]
    pts = sorted((X[i]+X[j], Y[i]+Y[j], i, j)
                 for i, j in combinations_with_replacement(range(len(COLORS)), 2))
    assert len(pts) == 266815
    print("finite dictionary:", len(pts), "multisets, empty and repeats included")
    data = {}
    best1 = best2 = best7 = (1000*OUT, None)
    for k, (x, y, i, j) in enumerate(pts):
        if k:
            u, v, a, b = pts[k-1]
            if x-u < best1[0]:
                best1 = x-u, ((a, b), (i, j))
        # Every pair closer than the incumbent lies inside this x strip.
        t = k-1
        while t >= 0 and x-pts[t][0] < best2[0]:
            u, v, a, b = pts[t]
            dist = max(x-u, abs(y-v))
            if dist < best2[0]:
                best2 = dist, ((a, b), (i, j))
            t -= 1
        key = tuple(a+b for a, b in zip(ranks[i], ranks[j]))
        count = 0
        if key in data:
            count, u, a, b = data[key]
            if x-u < best7[0]:
                best7 = x-u, ((a, b), (i, j))
        data[key] = count+1, x, i, j
    counts = Counter(row[0] for row in data.values())
    print("cut classes:", len(data), "size histogram", sorted(counts.items()))
    assert len(data) == 263086 and max(counts) == 7
    p = [report("single", best1), report("pair", best2), report("cuts + single", best7)]
    assert p == [31, 17, 12]
    return p


def clipped_rank_checks():
    """Replay the adaptive comparison using only its scalar oracle."""
    R = 10
    trials, high = 0, 0
    for n in range(1, 7):
        for data in combinations_with_replacement(range(1, R+1), n):
            asked = {}

            def read(t):
                assert 1 <= t <= R
                if t not in asked:
                    asked[t] = sum(min(t, x) for x in data)
                return asked[t]

            def visit(count, total, lower_sum, higher_count):
                t = total//count
                v = read(t)-lower_sum-t*higher_count
                if v == total:
                    assert t*count == total
                    return [t]*count
                gt = read(t+1)-read(t)-higher_count
                le_sum = v-t*gt
                assert 0 < gt < count
                left = visit(count-gt, le_sum, lower_sum, higher_count+gt)
                right = visit(gt, total-le_sum, lower_sum+le_sum, higher_count)
                return left+right

            assert tuple(visit(read(1), read(R), 0, 0)) == data
            assert len(asked) <= 3*len(set(data))
            high = max(high, len(asked))
            trials += 1
    assert trials == comb(R+6, 6)-1
    print("adaptive clipped rank:", trials, "histograms, max calls", high)


def chain_check():
    """Tiny dictionary cross-check of the projected pencil, including negative logs."""
    from wire import hankel, inertia
    R, s, L = 3, 2, 3
    lam = Fraction(1, 128*L*R**3)
    h = Fraction(1, 16*s*L)
    gap = h*lam/(4*R**2)
    gamma = s*(3/gap)**(s-1)
    zeta = h*lam/(1024*R**3)
    sigma = zeta/(16*s*gamma**2)
    logs = [None]+[log_small(i) for i in range(1, R+1)]

    def scale(x, u):
        return x*u.numerator/u.denominator

    def exp_signed(x):
        if x.lo >= 0:
            return exp_small(x)
        if x.hi <= 0:
            return point(1)/exp_small(-x)
        return I((point(1)/exp_small(I(0, -x.lo))).lo, exp_small(I(0, x.hi)).hi)

    def center(x):
        return Fraction(x.lo+x.hi, 2*S)

    shapes = {}
    for a, b, c in product(range(1, R+1), repeat=3):
        key = Fraction(b, a), Fraction(c, a)
        x, y = logs[b]-logs[a], logs[c]-logs[a]
        node = exp_signed(scale(x+scale(y, lam), h))
        g = exp_signed((x+y)/4)
        shapes[key] = node, g
    ordered = sorted(shapes, key=lambda k: center(shapes[k][0]))
    assert all(Fraction(shapes[y][0].lo-shapes[x][0].hi, S) > gap
               for x, y in zip(ordered, ordered[1:]))
    datasets = [
        [(3, 2, 1, 2), (3, 2, 3, 5)],
        [(3, 3, 1, 1), (2, 2, 3, 4)],
        [(2, 1, 1, 3), (1, 3, 2, 1)],
    ]
    for data in datasets:
        readings = []
        for j in range(2*s):
            w1, w2 = Fraction(1, 4)+j*h, Fraction(1, 4)+j*h*lam
            exact = sum(n*exp_small(scale(logs[a], 1-w1-w2)+scale(logs[b], w1)
                                    +scale(logs[c], w2)) for a, b, c, n in data)
            assert Fraction(exact.hi-exact.lo, S) < sigma/16
            readings.append(center(exact) + (-1)**j*sigma*7/8)
        H, M = hankel(readings, s), hankel(readings, s, 1)
        assert inertia(H, H, 0)[2] == s
        found = []
        for index in (1, 2):
            a, b = Fraction(1, 2), Fraction(2)
            while b-a > zeta/4:
                t = (a+b)/2
                neg, zero, _ = inertia(H, M, t)
                if neg+zero >= index:
                    b = t
                else:
                    a = t
            choices = [k for k in ordered if abs(center(shapes[k][0])-(a+b)/2) < zeta]
            assert len(choices) == 1
            found.append(choices[0])
        nodes = [center(shapes[k][0]) for k in found]
        recovered = {}
        for i, key in enumerate(found):
            mass = (readings[1]-nodes[1-i]*readings[0])/(nodes[i]-nodes[1-i])
            recovered[key] = round(mass/center(shapes[key][1]))
        assert recovered == {(Fraction(b, a), Fraction(c, a)): a*n for a, b, c, n in data}
    print("projected pencil:", len(ordered), "rational shapes,", len(datasets), "noisy pairs")


def other_checks():
    # Finite difference cancellation through order k-1, with equal masses.
    for k in range(2, 31):
        w = [(-1)**j*comb(k, j) for j in range(k+1)]
        assert sum(max(c, 0) for c in w) == 1 << (k-1)
        for a in range(k):
            assert sum(c*j**a for j, c in enumerate(w)) == 0
        assert abs(sum(c*j**k for j, c in enumerate(w))) == factorial(k)
    # S04, first placement and small graph.
    assert 1414**2 < 2*1000**2 and 1733**2 > 3*1000**2
    assert 1012**100 > 3*1000**100
    gap = Fraction(3828, 1012)-Fraction(3733, 1000)
    assert gap > Fraction(49, 1000) > Fraction(2, 64)
    print("finite differences k=2..30 and S04 lower bound", gap)
    n = 4
    nu = comb(n, 2)
    M = (28+3)*nu
    N = (1 << 6)*(M+1)*comb(M+6, 6)
    T = N*(2*M+6)+27*comb(N, 2)
    print("coarse 3D upper bound m=4, s=2: M, N, K =", M, N, T+N+n-2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    path_check()
    five_leg_check()
    other_checks()
    clipped_rank_checks()
    chain_check()
    print("p profile:", finite_gaps())

