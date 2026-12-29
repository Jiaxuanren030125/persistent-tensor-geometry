"""Certified reconstruction of sum n_d d^t with integer d in [1,R].

decode(s,R,B,readings) takes 2s rational readings, in order 1-j/N.
Use parameters(s,R) to obtain N and the error tolerance 2^(-p).
The main block simulates noise, including low rank and a near-cancelling pair.
All computations, including bracketing the nonintegral powers, are rational.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, prod


def parameters(s, R):
    assert s >= 2 and R >= 2
    k = 2*s-1
    N = max(2*k, (R-1).bit_length())
    b = Q(1, 4*k*(s+1))
    lam = (b/s**3)*(b/2)**(2*s-2)
    D = 1+4*s/lam
    A = (k+1)*(8*(k+1)*N)**k*(2*R)**(k-2)
    C = 4*N*k*(k-1)*R**(k-1)
    inv = max(4*D*A, Q(8*C))
    p = ((inv.numerator-1)//inv.denominator).bit_length()
    assert 2**p >= inv > 2**(p-1)
    return N, p, lam, C


def root_floor(x, n, bits):
    """Largest multiple of 2^(-bits) no greater than x^(1/n)."""
    x = Q(x)
    assert n >= 1 and x >= 0
    target = (x.numerator << (bits*n))//x.denominator
    a, b = 0, 1 << ((target.bit_length()+n-1)//n)
    while a+1 < b:
        mid = (a+b)//2
        if mid**n <= target:
            a = mid
        else:
            b = mid
    return Q(a, 1 << bits)


def hankel(y, n, shift=0):
    return [[Q(y[i+j+shift]) for j in range(n)] for i in range(n)]


def solve(A, B):
    n = len(A)
    rows = [list(map(Q, x+y)) for x, y in zip(A, B)]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(n):
            if j != i:
                r = rows[j][i]
                rows[j] = [x-r*y for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def inertia(H, M, z):
    """Negative, zero and positive inertia of M-zH by symmetric elimination."""
    A = [[y-z*x for x, y in zip(h, m)] for h, m in zip(H, M)]
    neg = pos = 0
    while A:
        n = len(A)
        i = next((i for i in range(n) if A[i][i]), None)
        if i is None:
            # An off-diagonal 2 by 2 pivot has one sign of each kind.
            pair = next(((i, j) for i in range(n) for j in range(i) if A[i][j]), None)
            if pair is None:
                return neg, n, pos
            i, j = pair
            indices = [k for k in range(n) if k not in pair]
            A = [[A[k][l]-(A[k][i]*A[j][l]+A[k][j]*A[i][l])/A[i][j]
                  for l in indices] for k in indices]
            neg += 1
            pos += 1
        else:
            pos += int(A[i][i] > 0)
            neg += int(A[i][i] < 0)
            indices = [k for k in range(n) if k != i]
            A = [[A[k][l]-A[k][i]*A[i][l]/A[i][i] for l in indices]
                 for k in indices]
    return neg, 0, pos


def roots(H, M, R, bits):
    """Dyadic enclosures for all ordered generalized eigenvalues."""
    out = []
    for j in range(1, len(H)+1):
        lo, hi = Q(1), Q(R)
        while hi-lo > Q(1, 1 << bits):
            mid = (lo+hi)/2
            below, equal, _ = inertia(H, M, mid)
            if below < j <= below+equal:
                lo = hi = mid
            elif below >= j:
                hi = mid
            else:
                lo = mid
        out.append(Interval(lo, hi))
    return out


def matvec(A, v):
    return [sum(x*y for x, y in zip(row, v)) for row in A]


def first_moments(y, s, R, N, sigma, lam):
    """Move the data into the positive moment cone and extrapolate."""
    a = root_floor(Q(1, R), N, (8*N).bit_length())
    assert a**N <= Q(1, R) and a**N >= Q(1, 2*R)
    nodes = [a+(1-a)*j/(s+1) for j in range(1, s+1)]
    assert 1-a >= Q(1, 4*(2*s-1))
    z = [sum(x**j for x in nodes)/s for j in range(2*s)]
    lifted = [v+4*s*sigma/lam*w for v, w in zip(y, z)]
    H, M = hankel(lifted, s), hankel(lifted, s, 1)
    assert inertia(H, M, a)[2] == inertia(H, M, 1)[0] == s
    T, invT = solve(H, M), solve(M, H)
    out = []
    for ell in range(2*s-1):
        exponent = N*(1-ell)
        v = [Q(1)]+[Q(0)]*(s-1)
        for _ in range(abs(exponent)):
            v = matvec(T if exponent > 0 else invT, v)
        value = sum(x*y for x, y in zip(H[0], v))
        assert abs(value-round(value)) <= Q(1, 4)
        out.append(round(value))
    return out


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, y):
        return Interval(self.lo+y.lo, self.hi+y.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        v = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(v), max(v))

    def inverse(self):
        assert self.lo*self.hi > 0
        return Interval(1/self.hi, 1/self.lo)


def point(q):
    return Interval(Q(q), Q(q))


def evaluate(H, M, R, N, C):
    """Return g(T) to error <=1/(8C) using Lagrange weights."""
    bits = max(16, C.bit_length())
    while True:
        nodes = roots(H, M, R, bits)
        if all(a.hi < b.lo for a, b in zip(nodes, nodes[1:])):
            val = point(0)
            for i, x in enumerate(nodes):
                poly, den = [point(1)], point(1)
                for j, y in enumerate(nodes):
                    if i != j:
                        poly = [u-y*v for u, v in zip([point(0)]+poly, poly+[point(0)])]
                        den = den*(x-y)
                weight = sum((v*point(m) for v, m in zip(poly, H[0])), point(0))*den.inverse()
                low = root_floor(x.lo**(N-1), N, bits)
                high = root_floor(x.hi**(N-1), N, bits) + Q(1, 1 << bits)
                val = val+weight*Interval(low, high)
            if val.hi-val.lo <= Q(1, 4*C):
                return (val.hi+val.lo)/2
        bits *= 2


def recover_atoms(H, M, R, B):
    nodes = [round((x.lo+x.hi)/2) for x in roots(H, M, R, 3)]
    assert all(1 <= x <= R and inertia(H, M, x)[1] == 1 for x in nodes)
    V = [[x**j for x in nodes] for j in range(len(nodes))]
    counts = [v[0] for v in solve(V, [[v] for v in H[0]])]
    assert all(v > 0 and v.denominator == 1 for v in counts)
    assert sum(counts) <= B
    return dict(zip(nodes, map(int, counts)))


def decode(s, R, B, readings):
    """Decode under the height, sparsity, integrality and sensor promises."""
    N, p, lam, C = parameters(s, R)
    assert len(readings) == 2*s
    y = list(map(Q, readings))
    m = first_moments(y, s, R, N, Q(1, 1 << p), lam)
    H = hankel(m, s)
    rank = inertia(H, H, 0)[2]
    if rank == 0:
        return {}
    if rank < s:
        return recover_atoms(hankel(m, rank), hankel(m, rank, 1), R, B)
    left, right = 0, B*R**(2*s-1)
    while left <= right:
        t = (left+right)//2
        M = hankel(m+[t], s, 1)
        if inertia(H, M, 1)[0]:
            left = t+1
            continue
        if inertia(H, M, R)[2]:
            right = t-1
            continue
        residual = evaluate(H, M, R, N, C)-y[1]
        if abs(residual) <= Q(1, 2*C):
            return recover_atoms(H, M, R, B)
        if residual < 0:
            left = t+1
        else:
            right = t-1
    raise ValueError("data inconsistent with the exact promises")


def simulate(atoms, s, R, B, phase):
    N, p, _, _ = parameters(s, R)
    bits = p+B.bit_length()+6
    readings = []
    for j in range(2*s):
        lo = sum(n*root_floor(Q(d**(N-j)), N, bits) for d, n in atoms.items())
        # Net error < (7/8 + 1/64) 2^(-p), even when the signs align.
        readings.append(lo+Q(7*(-1)**(j+phase), 8 << p))
    value = decode(s, R, B, readings)
    assert value == atoms
    print(f"s={s} R={R} B={B} N={N} p={p} phase={phase} recovered {value}")


def extra_tests():
    """Exhaust small supports, then include deterministic higher-rank cases."""
    from collections import Counter
    from itertools import combinations_with_replacement
    from random import Random

    rng = Random(491027)
    tests = 0

    def run(atoms, s, R, B):
        nonlocal tests
        N, p, _, _ = parameters(s, R)
        eps = Q(1, 1 << p)
        bits = p+B.bit_length()+8
        readings = []
        for j in range(2*s):
            lo = sum(v*root_floor(Q(d**(N-j)), N, bits) for d, v in atoms.items())
            # The root truncation adds less than eps/256 in absolute value.
            readings.append(lo+eps*rng.choice([-1, 1])*Q(127, 128))
        assert decode(s, R, B, readings) == dict(atoms)
        tests += 1

    for R in range(2, 8):
        for n in range(5):
            for data in combinations_with_replacement(range(1, R+1), n):
                a = Counter(data)
                if len(a) <= 2:
                    run(a, 2, R, 4)
    for s in (2, 3, 4):
        for R in (16, 37, 389, 3001):
            for k in (s-1, s):
                ds = rng.sample(range(1, R+1), k)
                run({d: rng.randint(1, 2000) for d in ds}, s, R, 1000000)
    assert tests == 474
    print("additional end-to-end wire cases:", tests)


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    simulate({}, 2, 19, 7, 1)
    simulate({1: 2**40+5}, 3, 97, 2**41, 0)
    simulate({1: 3, 37: 8, 128: 1}, 3, 128, 12, 1)
    for phase in (0, 1):
        simulate({1000-j: comb(3, j) for j in range(phase, 4, 2)}, 2, 1000, 4, phase)
    simulate({1: 7, 2**24-3: 2**12}, 2, 2**24, 2**13, 1)
    if "--stress" in sys.argv:
        extra_tests()

