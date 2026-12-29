"""Finite checks for Adaptation.tex. Python 3.10+, standard library only.

The matrix checks evaluate the reduced endomorphism after elimination of the
unique arm-assignment variables. No measured matrix rank uses orbit counting.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random
import sys

FULL = "--full" in sys.argv
rng = Random(12292026)


def binary_mod(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def binary_prime(f):
    n = f.bit_length() - 1
    return all(binary_mod(f, b) for b in range(2, 1 << (n // 2 + 1)))


def binary_rank(cols):
    basis = {}
    for x in cols:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def sieve_and_short_lists():
    checked = buckets = 0
    for n in range(2, 11):
        inputs = []
        for f in range(1 << n, 2 << n):
            cols = [binary_mod(1 << (2 * j), f) for j in range(n)]
            fixed = binary_rank([x ^ (1 << j) for j, x in enumerate(cols)])
            isp = binary_rank(cols) == n and fixed == n - 1
            assert isp == binary_prime(f)
            checked += 1
            if isp:
                inputs.append(f)
        for m in range(1, n):
            primes = [p for p in range(2, 2 << (m // 2)) if binary_prime(p)]
            total = Fraction(0)
            for a in range(1, 2 << (m // 2)):
                squarefree = True
                r, phi = a, 1
                for p in primes:
                    if binary_mod(r, p):
                        continue
                    phi *= (1 << (p.bit_length() - 1)) - 1
                    quotient, dividend = 0, r
                    while dividend.bit_length() >= p.bit_length():
                        shift = dividend.bit_length() - p.bit_length()
                        quotient ^= 1 << shift
                        dividend ^= p << shift
                    r = quotient
                    if binary_mod(r, p) == 0:
                        squarefree = False
                        break
                if squarefree:
                    total += Fraction(1, phi)
            per_head = Counter(f >> m for f in inputs)
            assert max(per_head.values()) * total <= 2**m
            buckets += len(per_head)
            radix = max(per_head.values())
            for length in (1, 2, 3):
                digits = [0] * length
                cap = [radix] + [1] * (length - 1)
                for _ in range(n - m):
                    i = cap.index(min(cap))
                    digits[i] += 1
                    cap[i] *= 2
                seen, used = set(), Counter()
                for f in inputs:
                    head = f >> m
                    x = head - (1 << (n - m))
                    code = []
                    for d in digits:
                        code.append(x % (1 << d))
                        x >>= d
                    code[0] = radix * code[0] + used[head]
                    used[head] += 1
                    assert not x and tuple(code) not in seen
                    seen.add(tuple(code))
    print(f"Sieve and Frobenius matrix     {checked} polynomials, {buckets} nonempty buckets")


class Field:
    """Binary extension in the polynomial basis."""
    def __init__(self, n):
        self.n, self.size = n, 1 << n
        self.modulus = next(f for f in range((1 << n) + 1, 2 << n, 2)
                            if binary_prime(f))

    @lru_cache(maxsize=300000)
    def mul(self, a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & self.size:
                a ^= self.modulus
        return out

    def power(self, a, n):
        z = 1
        while n:
            if n & 1:
                z = self.mul(z, a)
            a = self.mul(a, a)
            n >>= 1
        return z

    def frob(self, a, steps):
        for _ in range(steps % self.n):
            a = self.mul(a, a)
        return a

    def orbit(self, a, stride=1):
        out = []
        while a not in out:
            out.append(a)
            a = self.frob(a, stride)
        return out

    def subfield(self, degree):
        assert self.n % degree == 0
        exponent = (self.size - 1) // ((1 << degree) - 1)
        for a in range(2, self.size):
            b = self.power(a, exponent)
            elems = sorted({0} | {self.power(b, i) for i in range((1 << degree) - 1)})
            if len(elems) == 1 << degree:
                return elems
        raise AssertionError("no generator")

    def rank(self, rows):
        pivots = {}
        for raw in rows:
            row = list(raw)
            for j, v in enumerate(row):
                if not v:
                    continue
                if j not in pivots:
                    inv = self.power(v, self.size - 2)
                    pivots[j] = [(t, self.mul(u, inv)) for t, u in enumerate(row) if u]
                    break
                for t, c in pivots[j]:
                    row[t] ^= self.mul(v, c)
        return len(pivots)

    def trace(self, x, step):
        assert self.n % step == 0
        return xor_sum(self.frob(x, i) for i in range(0, self.n, step))


def xor_sum(xs):
    ans = 0
    for x in xs:
        ans ^= x
    return ans


def short_relation(F, y, e, k):
    """Two linear combinations of weight at most k take the same value."""
    scalars = F.subfield(e)[1:]
    table = [[F.mul(a, F.frob(y, t)) for a in scalars] for t in range(F.n)]
    seen = {0}
    for s in range(1, k + 1):
        for js in combinations(range(F.n), s):
            for values in product(*(table[j] for j in js)):
                z = xor_sum(values)
                if z in seen:
                    return True
                seen.add(z)
    return False


def reduced_operator(F, labels, h, k, lam):
    """Evaluate equation (projection) on tensor powers of a companion."""
    n, a = len(labels), F.n // k
    coeff = [1]
    for x in labels:
        coeff = [F.mul(x, c) ^ d for c, d in zip(coeff + [0], [0] + coeff)]
    assert coeff[-1] == 1
    dimension = n**k
    matrix = [[0] * dimension for _ in range(dimension)]
    for slot in range(k):
        stride = n**slot
        scalar = F.frob(lam, a * slot)
        shift = (a * slot) % (F.n // n)
        for col in range(dimension):
            digit = (col // stride) % n
            v = [int(i == digit) for i in range(n)]
            for s in range(1, (max(h) << shift) + 1):
                v = [(v[i-1] if i else 0) ^ F.mul(v[-1], coeff[i]) for i in range(n)]
                if s in {degree << shift for degree in h}:
                    for u, b in enumerate(v):
                        matrix[col + (u - digit) * stride][col] ^= F.mul(scalar, b)
    return matrix


def projections():
    tuples = matrices = clean = extra = 0
    orientation = False
    for e, n, k in [(1, 4, 2), (1, 6, 2), (1, 6, 3),
                    (2, 3, 2), (2, 5, 2), (2, 9, 2), (3, 3, 3)]:
        F = Field(e * n)
        a = F.n // k
        lam = next(x for x in F.subfield(e)[1:] if len(F.orbit(x)) == e)
        K = F.subfield(a)
        seen = set()
        for x in range(2, F.size):
            labels = F.orbit(x, e)
            if len(labels) != n or x in seen:
                continue
            seen.update(labels)
            if e == 2 and n % 2 and len(F.orbit(x)) == 2 * n:
                z = F.frob(x, a)
                assert z not in labels and F.trace(z, a) == F.trace(x, a)
                if F.trace(F.mul(lam, z), a) not in F.orbit(F.trace(F.mul(lam, x), a), e):
                    orientation = True
            for h in [(1,), (3,), (1, 3), (5,)]:
                y = xor_sum(F.power(x, j) for j in h)
                true = F.trace(F.mul(lam, y), a)
                wanted = set(F.orbit(true, e))
                exceptional = short_relation(F, y, e, k)
                if not exceptional:
                    clean += 1
                terms = [[F.frob(F.mul(lam, y), e*t + (i*a) % e)
                          for t in range(n)] for i in range(k)]
                hits = Counter(xor_sum(term) for term in product(*terms))
                tuples += n**k
                observed = {c for c in K if c and hits[c]}
                assert wanted - {0} <= observed
                if observed != wanted - {0}:
                    extra += 1
                    assert exceptional
                if not exceptional:
                    assert true and observed == wanted
                sample = n**k <= 81 and len(seen) <= (n if n == 9 else 3*n)
                if sample or (FULL and (n <= 5 or len(seen) <= n)):
                    A = reduced_operator(F, labels, h, k, lam)
                    for c in (K if len(K) <= 32 else [0, K[1], K[2], true]):
                        rows = [[u ^ (c if i == j else 0) for j, u in enumerate(row)]
                                for i, row in enumerate(A)]
                        assert len(A) - F.rank(rows) == hits[c]
                        matrices += 1
            if n == 9 and len(seen) >= 20 * n:
                break
    assert orientation and clean and extra
    print(f"Projections and companion      {tuples} tuples, {matrices} ranks, "
          f"{clean} clean and {extra} spurious examples")


def interpolation_jets():
    count = 0
    for n, k, l in [(3, 2, 3), (4, 3, 2), (2, 3, 3)]:
        F = Field(n)
        for gaps in product(range(n + 1), repeat=k):
            if sum(gaps) != n:
                continue
            offsets = [sum(gaps[:i]) for i in range(k)]
            box = list(product(*(range(1 << g) for g in gaps)))
            zero = (0,) * k
            jets = [alpha for alpha in product(range(l), repeat=k) if sum(alpha) < l]
            def multiply(left, right):
                out = {}
                for a, u in left.items():
                    for b, v in right.items():
                        c = tuple(i+j for i, j in zip(a, b))
                        if sum(c) < l:
                            out[c] = out.get(c, 0) ^ F.mul(u, v)
                return out
            rows = []
            for x in range(F.size):
                y = [F.frob(x, s) for s in offsets]
                unit = [tuple(int(i == j) for i in range(k)) for j in range(k)]
                terms = [{zero: v, unit[i]: 1} for i, v in enumerate(y)]
                linear = []
                for i, g in enumerate(gaps):
                    b = {unit[(i+1) % k]: 1}
                    if 1 << g < l:
                        b[tuple(u << g for u in unit[i])] = 1
                    linear.append(b)
                columns = []
                for beta, alpha in product(box, jets):
                    data = {zero: 1}
                    for factor, power in zip(terms + linear, beta + alpha):
                        for _ in range(power):
                            data = multiply(data, factor)
                    columns.append(data)
                rows.extend([[col.get(a, 0) for col in columns] for a in jets])
            assert len(rows) == F.size * comb(k + l - 1, k) == F.rank(rows)
            count += 1
    print(f"Taylor interpolation          {count} full-rank jet matrices with repeated labels allowed")


def jacobians():
    F = Field(14)
    lam = F.subfield(2)[2]
    x = next(x for x in range(2, F.size) if len(F.orbit(x)) == 14)
    z = F.frob(x, 1)
    points = [x, F.frob(x, 7), z, F.frob(z, 7)]
    assert len(set(points)) == 4
    rows = [[F.mul(F.frob(lam, 7 * (i % 2)),
                   xor_sum(F.power(v, 2*j) for j in range(8) if bits & (1 << j)))
             for i, v in enumerate(points)] for bits in range(256)]
    for mask in range(256):
        selected = [r for bits, r in enumerate(rows) if (bits & mask).bit_count() % 2 == 0]
        assert F.rank(selected) == 4
        assert F.rank([r[:2] for r in selected]) == 2
    print("Derivative spans              256 subspaces, each at 2 and 4 labels")


def inverse_image():
    F = Field(6)
    checked = 0
    for r in (2, 3, 5):
        for x in range(F.size):
            y = F.power(x, r) ^ x
            # W contains y and is defined by t^(2^3)+t = y^(2^3)+y.
            offset = F.frob(y, 3) ^ y
            ys = [F.frob(y, i) for i in range(3)]
            for i in range(3, 12):
                ys.append(ys[i-3] ^ F.frob(offset, i-3))
            basis = [F.power(x, i) for i in range(r)]
            for j, v in enumerate(ys):
                assert v == F.frob(y, j)
                powers = basis[:]
                for i in range(r, 2*r - 1):
                    powers.append(powers[i-r+1] ^ F.mul(v, powers[i-r]))
                basis = powers[::2]
                assert basis == [F.power(F.frob(x, j+1), i) for i in range(r)]
                checked += 1
    print(f"Polynomial inverse images     {checked} recurrence steps")


def odd_subsequence():
    hits = ranks = 0
    for d, M in [(1, 2), (3, 2)]:
        n = (2*M+1)*d
        F = Field(n)
        K = F.subfield(d)
        x = next(u for u in range(2, F.size) if len(F.orbit(u)) == n)
        labels = F.orbit(x)

        def linear(a, X, Y):
            terms = [F.mul(F.frob(a, i*d), F.frob(X, i*d)) ^
                     F.mul(F.frob(a, (M+i)*d), F.frob(Y, i*d)) for i in range(M)]
            return xor_sum(terms)

        for X in labels:
            Y = F.frob(X, M*d)
            for _ in range(25):
                a, b = rng.randrange(1, F.size), rng.randrange(1, F.size)
                ratio = F.mul(a, F.power(b, F.size-2))
                if ratio in K:
                    continue
                theta = F.frob(ratio, 2*M*d)
                u, v = rng.choice(K), rng.choice(K)
                observed = (linear(a, X, Y) ^ u) == F.mul(theta, linear(b, X, Y) ^ v)
                expected = (F.trace(F.mul(a, X), d), F.trace(F.mul(b, X), d)) == (u, v)
                assert observed == expected
                hits += 1
            for other in labels:
                if other == Y:
                    continue
                cs = range(F.size) if d == 1 else [rng.randrange(F.size) for _ in range(4)]
                for c in cs:
                    cols = [linear(1 << i, X, other) ^ F.mul(c, F.frob(1 << i, 2*M*d))
                            for i in range(n)]
                    assert binary_rank(cols) >= M*d
                    ranks += 1
    print(f"Odd-degree two-trace test     {hits} genuine systems, {ranks} wrong-pair ranks")


def mixed_degrees():
    """Check the short-relation split for mixed and wrong-degree trace tests."""
    checked = near = mixed = discarded = 0
    for e, k, m0 in [(2, 2, 5), (2, 2, 7), (3, 3, 4)]:
        F = Field(e*m0)
        lam = next(z for z in F.subfield(e)[1:] if len(F.orbit(z)) == e)
        small = F.subfield(e)[2:]
        large = next(x for x in range(2, F.size) if len(F.orbit(x)) == e*m0)
        choices = list(range(m0)) + [-i-1 for i in range(len(small))]
        for m in [m0-1, m0, m0+1]:
            a = e*m//k
            if m != m0:
                assert all((s*a) % F.n for s in range(1, k+1))
            for labels in product(choices, repeat=k):
                checked += 1
                slots = [(e*t + i*a % e) % F.n for i, t in enumerate(labels) if t >= 0]
                y = xor_sum(F.frob(F.mul(lam, large), s) for s in slots)
                z = xor_sum(F.frob(F.mul(lam, small[-1-t]), i*a)
                            for i, t in enumerate(labels) if t < 0)
                if F.frob(y ^ z, a) != y ^ z:
                    continue
                if m != m0:
                    near += 1
                if 0 < len(slots) < k:
                    mixed += 1
                reduced = Counter(slots)
                reduced.update((s+a) % F.n for s in slots)
                if any(n % 2 for n in reduced.values()):
                    assert F.frob(y, a) ^ y == z ^ F.frob(z, a)
                elif m != m0 or len(slots) < k:
                    assert y == 0
                    discarded += 1
                else:
                    assert y == 0 or y in F.orbit(F.trace(F.mul(lam, large), a), e)
    assert discarded and near and mixed
    print(f"Regular mixed tuples          {checked} tested, {near} wrong-degree hits, "
          f"{mixed} mixed hits, {discarded} discarded")


if __name__ == "__main__":
    sieve_and_short_lists()
    interpolation_jets()
    projections()
    jacobians()
    inverse_image()
    odd_subsequence()
    mixed_degrees()
    print("All finite checks passed.")

