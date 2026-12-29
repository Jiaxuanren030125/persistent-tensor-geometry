"""Small deterministic checks for OrbitGrowth. Only the standard library."""
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations, permutations, product
from math import factorial, gcd, prod
from operator import xor


# Polynomial representations over F_2. The supplied moduli are checked below.
MOD = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011}


class GF:
    def __init__(self, m):
        self.size = 1 << m
        self.mod = MOD[m]
        self.el = range(self.size)
        assert all(self.power(x, self.size - 1) == 1 for x in self.el if x)

    @cache
    def mul(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & self.size:
                a ^= self.mod
        return r

    @cache
    def power(self, a, e):
        assert e >= 0
        if not e:
            return 1
        if e & 1:
            return self.mul(a, self.power(a, e - 1))
        return self.power(self.mul(a, a), e // 2)

    def inv(self, a):
        assert a
        return self.power(a, self.size - 2)

    def prod(self, it):
        return reduce(self.mul, it, 1)

    def orbit(self, x, q=2):
        xs = []
        while x not in xs:
            xs.append(x)
            x = self.power(x, q)
        return tuple(xs)

    def poly(self, roots):
        coeff = [1]
        for z in roots:
            coeff = [u ^ self.mul(z, v)
                     for u, v in zip([0] + coeff, coeff + [0])]
        return coeff

    def rank(self, rows):
        basis = {}
        for a in rows:
            row = list(a)
            for i, c in enumerate(row):
                if not c:
                    continue
                if i in basis:
                    row[:] = [u ^ self.mul(v, c)
                              for u, v in zip(row, basis[i])]
                else:
                    basis[i] = [self.mul(v, self.inv(c)) for v in row]
                    break
        return len(basis)


def add(it):
    return reduce(xor, it, 0)


def check_shift():
    f = GF(3)
    x = 3
    for b in range(5):
        orders = list(permutations((1, 2, 4, 5)[:b]))
        digits = list(product(*(range(i) for i in range(b, 0, -1))))
        L = factorial(b)
        basis = [{z: f.prod(f.power(v, a) for v, a in zip(z, d))
                  for z in orders} for d in digits]
        zero = dict.fromkeys(orders, 0)

        def component(h, i, a):
            out = {}
            for z in orders:
                terms = []
                for u in range(i, b):
                    other = [z[t] for t in range(i, b) if t != u]
                    denom = f.prod(z[u] ^ t for t in other)
                    swap = list(z)
                    swap[i], swap[u] = swap[u], swap[i]
                    terms.append(f.prod((f.poly(other)[a], f.inv(denom),
                                         h[tuple(swap)])))
                out[z] = add(terms)
            return out

        def extract(h, d):
            for i in reversed(range(b)):
                h = component(h, i, d[i])
            assert len(set(h.values())) == 1
            return h[orders[0]]

        def shift(h, i):
            if i < 0:
                return zero
            r = b - i
            top = component(h, i, r - 1)
            carry = shift(top, i - 1)
            return {z: f.mul(z[i], h[z] ^ f.mul(f.power(z[i], r - 1),
                                                top[z])) ^ carry[z]
                    for z in orders}

        assert f.rank([list(v.values()) for v in basis]) == L
        for idx, h in enumerate(basis):
            assert shift(h, b - 1) == (basis + [zero])[idx + 1]
            for i, d in enumerate(digits):
                assert extract(h, d) == int(i == idx)
        # Check the implicit equation, including uniqueness in value coordinates.
        cols = []
        for y in orders:
            unit = {z: int(y == z) for z in orders}
            shifted = shift(unit, b - 1)
            cols.append([unit[z] ^ f.mul(x, shifted[z]) for z in orders])
        assert f.rank(cols) == L
        v = {z: add(f.mul(f.power(x, i), h[z]) for i, h in enumerate(basis))
             for z in orders}
        u = shift(v, b - 1)
        assert all(v[z] == 1 ^ f.mul(x, u[z]) for z in orders)
        for N in range(3 * L + 2):
            a, r = divmod(N, L)
            block = f.mul(x, extract(v, digits[-1]))
            assert f.mul(f.power(block, a), extract(v, digits[r])) == f.power(x, N)
    print("Mixed-radix basis, shift, extraction, linear feedback and powers passed")


def check_mask():
    f = GF(3)
    coords = list(product(range(3), repeat=3))
    delta = [f.prod(a ^ b for a, b in combinations(z, 2)) for z in coords]
    rows = [[z[0] * int(z == y) ^ int(tuple(reversed(z)) == y)
             for y in coords] for z in coords]
    masked = [[f.mul(v, d) for v, d in zip(row, delta)] for row in rows]
    selected = [[v for v, d in zip(row, delta) if d] for row in rows]
    assert len(coords) - f.rank(masked) - delta.count(0) == 6 - f.rank(selected)
    print("Vandermonde restriction on 27 coordinates, including 21 collisions, passed")


def check_paths():
    tested = 0
    for n in range(2, 7):
        f = GF(n)
        roots = next(f.orbit(x) for x in f.el if len(f.orbit(x)) == n)
        for j in range(2, n + 1):
            lengths = [(n + i) // j for i in range(j)]
            for u in (0, 1, 2, 3):
                trace = {x: add(f.power(f.mul(u, x), 2**a)
                                for a in range(n)) for x in roots}
                total = [0, 0]
                for sub in combinations(roots, j):
                    rel, weighted = [], []
                    endrows, sums = [[0] * j for _ in sub], [[0] * j for _ in sub]
                    for c, x in enumerate(sub):
                        z, s, acc = x, 0, 0
                        for length in lengths:
                            for a in range(length):
                                acc ^= f.mul(f.power(u, 2**(a+s)), f.power(z, 2**a))
                            y = f.power(z, 2**length)
                            if y == z or y not in sub:
                                rel.append([int(i == c) for i in range(j)])
                                break
                            s += length
                            z = y
                        else:
                            assert acc == trace[x] and z == x
                            endrows[sub.index(z)][c] = 1
                            sums[sub.index(z)][c] = acc
                    # Eliminate the individual edge variables, keeping both returns.
                    for r, row in enumerate(endrows):
                        row[r] ^= 1
                        rel.append(row)
                        weighted.append([f.mul(v, x) for v, x in zip(row, sub)])
                    for d in (0, 1):
                        tests = [[v ^ d * int(c == r) for c, v in enumerate(row)]
                                 for r, row in enumerate(sums)]
                        total[d] += j - f.rank(rel + weighted + tests)
                    tested += 1
                assert total == [list(trace.values()).count(d) for d in (0, 1)]
    f = GF(3)
    xs = f.orbit(2)
    assert len(xs) == 3
    R = [[int(x == y) ^ int(f.power(x, 16) == y) for x in xs] for y in xs]
    RX = [[f.mul(a, x) for a, x in zip(row, xs)] for row in R]
    assert f.rank(R) == 2 and f.rank(R + RX) == 3
    print(tested, "transport systems passed, including the separate false-cycle check")


def check_subfields():
    ntests = 0
    for e, n, k in ((1, 6, 2), (1, 6, 3), (2, 3, 2), (2, 3, 3), (3, 2, 2)):
        f = GF(e*n)
        q, a = 2**e, e*n//k
        K = {x for x in f.el if f.power(x, 2**a) == x}
        reps = {min(f.orbit(c, q)) for c in K}
        assert sum(len(f.orbit(c, q)) for c in reps) == 2**a
        for x in f.el:
            labels = f.orbit(x, q)
            if len(labels) != n or x != min(labels):
                continue
            coefficients = [set() for _ in range(k)]
            for z in product(labels, repeat=k):
                ys = [f.power(v, 2**((i*a) % e)) for i, v in enumerate(z)]
                for i, c in enumerate(f.poly(ys)[:-1]):
                    if c in reps:
                        coefficients[i].update(f.orbit(c, q))
            true = f.poly(f.power(x, 2**(i*a)) for i in range(k))[:-1]
            assert all(c in C for c, C in zip(true, coefficients))
            assert all(len(C) <= n**k for C in coefficients)
            ntests += 1
    print(ntests, "absolute-degree coefficient lists passed, including non-nested fields")


def check_affine():
    f = GF(4)
    ntests = 0
    for q in (2, 4):
        scalars = [a for a in f.el if f.power(a, q) == a]
        todo = [(frozenset([0]), [1])]
        seen = set()
        while todo:
            W, c = todo.pop()
            if W in seen:
                continue
            seen.add(W)
            val = {x: add(f.mul(v, f.power(x, q**i))
                          for i, v in enumerate(c)) for x in f.el}
            for t in f.el:
                assert {x for x in f.el if val[x] == val[t]} == {x ^ t for x in W}
                ntests += 1
            for a in f.el:
                if a in W:
                    continue
                ext = frozenset(x ^ f.mul(a, u) for x in W for u in scalars)
                coeff = [f.power(v, q) ^ f.mul(w, f.power(val[a], q-1))
                         for v, w in zip([0]+c, c+[0])]
                todo.append((ext, coeff))
    print(ntests, "affine vanishing polynomial tests passed")


def check_gaps():
    total = 0
    for n in range(2, 9):
        for j in range(1, min(5, n) + 1):
            q = 2**j
            s = 0
            for u in product(range(n), repeat=j):
                v = sorted(u)
                gap = max(y - x for x, y in zip(v, v[1:] + [v[0] + n]))
                s += q**(n-gap)
                for d in (1, 2, 3):
                    translates = {tuple(sorted((x + t*d) % n for x in v))
                                  for t in range(n // gcd(n, d))}
                    assert len(translates)*j*gcd(n, d) >= n
                total += 1
            bound = n*factorial(j-1)*Fraction(q-1, q)*Fraction(2**j, 2**n)
            assert Fraction(s, q**n) <= bound
    print(total, "ordered gap tuples and translation multiplicities passed")



def check_two_minors():
    # Exact box counts for distinct nonconstant affine equations over F2.
    boxes = 0
    for r in (2, 3):
        f = GF(2*r)
        points = [tuple(f.power(x, 4**i) for i in range(r)) for x in f.el]
        forms = [a for a in product(range(2), repeat=r+1) if any(a[1:])]
        sets = [{z for z in points if add(v for c, v in zip(a, (1,)+z) if c) == 0}
                for a in forms]
        for i, j in combinations(range(len(forms)), 2):
            a, b = forms[i][1:], forms[j][1:]
            bound = (len(points) - prod(4-v for v in a) - prod(4-v for v in b)
                     + prod(4-u-v for u, v in zip(a, b)))
            assert len(sets[i] & sets[j]) <= bound
            assert 16*bound <= r*(r-1)*f.size
            boxes += 1

    shifts = omissions = 0
    for j in range(3, 7):
        for gaps in product(range(4), repeat=j):
            n = sum(gaps)
            if not 2 <= n <= 6:
                continue
            cuts = [i for i in range(j) if gaps[i] and gaps[i-1]]
            if len(cuts) < 2:
                continue
            H = 3
            for p0, i in zip(cuts[-1:] + cuts[:-1], cuts):
                arc = [(p0+a) % j for a in range(1, (i-p0) % j + 1)]
                d = sum(gaps[z] for z in arc[:-1])
                dp = sum(gaps[z-1] for z in arc[:-1])
                assert dp + H - gaps[p0] == d + H - gaps[i-1]
                start = sum(gaps[:arc[0]])
                for pos, z in enumerate(arc):
                    off = sum(gaps[u-1] for u in arc[:pos])
                    assert (start+H-gaps[p0]+off-sum(gaps[:(z-1) % j])-H) % n == 0
                shifts += 1
                omissions += int(any(v == 0 for v in gaps))
    print(boxes, "coprime box pairs and", shifts, "arc substitutions passed,",
          omissions, "with repeated labels")


def check_factor_matching():
    # Start with a primitive binomial with a nontrivial field coefficient.
    # Check coordinate exponents, inverse Frobenius on coefficients and gap recovery.
    f = GF(3)
    count = 0
    for j in (2, 3):
        for gaps in product(range(1, 5), repeat=j):
            for nu in product(range(4), repeat=j):
                if min(nu) != 0:
                    continue
                h = [4-g for g in gaps]
                a = min(v+l for v, l in zip(nu, h))
                vR = [v+l-a for v, l in zip(nu, h)]
                assert min(vR) == 0
                recovered = tuple(4-(r-v+a) for r, v in zip(vR, nu))
                assert recovered == gaps
                cR = f.power(2, 2**((-a) % 3))
                assert f.power(cR, 2**a) == 2
                if vR == list(nu[1:]) + [nu[0]]:
                    assert sum(gaps) % j == 0
                count += 1
    C, Cp, eta = Fraction(1039, 1000), Fraction(10391, 10000), Fraction(1, 10000)
    assert C < Cp and 25*C*C < 27 and 27*(C*Cp-1) < 2*C*C
    for v in range(900, 1040):
        c = Fraction(v, 1000)
        B = c/6-eta
        assert Fraction(3, 2)*(c*Cp-1) < B*(c-eta)-2*B*B
    print(count, "factor exponent matches and cut inequality samples passed")



def check_jets():
    # Work in one binary splitting field. Use every conjugate equation of
    # the auxiliary field to model expansion of all ground coefficients.
    f = GF(6)
    xs = [x for x in f.el if x == min(f.orbit(x)) and len(f.orbit(x)) == 6]
    tests = misses = 0

    def jet(x, coeff):
        a, b = 0, 0
        for c in reversed(coeff):
            a = f.mul(x, a) ^ b
            b = f.mul(x, b) ^ c
        return a, b

    for x in xs:
        coeff = f.poly(f.orbit(x))
        for degrees in ((1,), (2,), (3,), (1, 2)):
            roots = [next(y for y in f.el if len(f.orbit(y)) == h) for h in degrees]
            fields = [[v for v in f.el if f.power(v, 2**h) == v] for h in degrees]
            true = tuple(f.mul(jet(y, coeff)[0], f.inv(jet(y, coeff)[1])) for y in roots)
            R = sum(degrees)
            d = 6 - R
            F = f.poly(f.orbit(x)[:d+1])
            for values in product(*fields):
                rows = []
                first_only = []
                for beta, c in zip(roots, values):
                    for i, y in enumerate(f.orbit(beta)):
                        u = f.power(c, 2**i)
                        row = []
                        for l in range(R):
                            a, b = jet(y, [0]*l+[1])
                            a ^= f.mul(u, b)
                            for z in f.orbit(x)[:d+1]:
                                a, b = f.mul(y ^ z, a) ^ b, f.mul(y ^ z, b)
                            A, B = jet(y, [0]*l + F)
                            assert a == A ^ f.mul(u, B) and b == B
                            row.append(a)
                        rows.append(row)
                        if i == 0:
                            first_only.append(row)
                assert (f.rank(rows) < R) == (tuple(values) == true)
                if f.rank(first_only) < R and f.rank(rows) == R:
                    misses += 1
                tests += 1
        for d in range(7):
            # A full-rank evaluation space followed by a genuinely dependent one.
            for last in ([0]*d+[1], coeff):
                basis = [[0]*i+[1] for i in range(d)] + [last]
                A = [[jet(y, g)[1] for g in basis] for y in (f.orbit(x)+ (x,))[:d+1]]
                assert (f.rank(A) < d+1) == (d == 6 or last == coeff)
    assert misses > 0
    print(tests, "jet matrices passed,", misses, "false positives if embeddings are dropped")


if __name__ == "__main__":
    check_shift()
    check_mask()
    check_paths()
    check_subfields()
    check_affine()
    check_gaps()
    check_two_minors()
    check_factor_matching()
    check_jets()
