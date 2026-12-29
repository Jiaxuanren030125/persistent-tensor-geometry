"""Tiny exact finite fields and low-coefficient-first polynomials.

Elements are integers used as indices into operation tables. In a degree-r
extension of a field of order Q they encode r base-Q digits, constant first.
The extension's first Q elements are its embedded coefficient field.
"""

from functools import cache
from itertools import product
from math import isqrt


def trim(a):
    i = len(a)
    while i and not a[i - 1]:
        i -= 1
    return tuple(a[:i])


def plus(F, a, b):
    c = list(a if len(a) >= len(b) else b)
    for i, (x, y) in enumerate(zip(a, b)):
        c[i] = F.add[x][y]
    return trim(c)


def minus(F, a, b):
    return plus(F, a, tuple(F.neg[x] for x in b))


def times(F, a, b):
    if not a or not b:
        return ()
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] = F.add[c[i+j]][F.mul[x][y]]
    return trim(c)


def divrem(F, a, b):
    """Polynomial long division. Both inputs must be trimmed."""
    if not b:
        raise ZeroDivisionError
    c = list(a)
    d = [0] * (len(a) - len(b) + 1)
    for k in reversed(range(len(d))):
        d[k] = F.mul[c[k+len(b)-1]][F.inv[b[-1]]]
        if d[k]:
            for i, x in enumerate(b):
                c[k+i] = F.add[c[k+i]][F.neg[F.mul[d[k]][x]]]
    return trim(d), trim(c)


def evaluate(F, p, x):
    a = 0
    for c in reversed(p):
        a = F.add[F.mul[a][x]][c]
    return a


def monic(F, degree):
    for coeff in product(range(F.order), repeat=degree):
        yield coeff + (1,)


def irreducibles(F, degree):
    """Trial division is intentional here. These fields are tiny."""
    divisors = [p for d in range(1, degree // 2 + 1) for p in monic(F, d)]
    for f in monic(F, degree):
        if all(divrem(F, f, p)[1] for p in divisors):
            yield f


def digits(x, q, n):
    result = []
    for _ in range(n):
        x, c = divmod(x, q)
        result.append(c)
    return tuple(result)


class Field:
    """Use field(q) or extension(F, d) to construct cached tables."""

    def __init__(self, q, base=None, modulus=None):
        if q > 256:
            raise ValueError("This small-table lab supports field sizes up to 256.")
        self.order = q
        self.base = base
        self.modulus = modulus
        self.degree = len(modulus) - 1 if base else 1
        if base is None:
            self.add = [[(i+j) % q for j in range(q)] for i in range(q)]
            self.mul = [[(i*j) % q for j in range(q)] for i in range(q)]
        else:
            radix = base.order
            vectors = [digits(i, radix, self.degree) for i in range(q)]

            def encode(v):
                return sum(c * radix**i for i, c in enumerate(v))

            def multiply(v, w):
                return encode(divrem(base, times(base, v, w), modulus)[1])

            self.add = [[encode(plus(base, v, w)) for w in vectors] for v in vectors]
            self.mul = [[multiply(v, w) for w in vectors] for v in vectors]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]

    def power(self, x, n):
        if n < 0:
            raise ValueError("Use a nonnegative exponent.")
        v = 1
        while n:
            if n & 1:
                v = self.mul[v][x]
            x = self.mul[x][x]
            n //= 2
        return v

    def trace(self, x):
        """Relative trace into the immediate base field."""
        if self.base is None:
            return x
        t = 0
        for _ in range(self.degree):
            t = self.add[t][x]
            x = self.power(x, self.base.order)
        if t >= self.base.order:
            raise ArithmeticError("Trace outside coefficient field.")
        return t


@cache
def field(q):
    if not 2 <= q <= 256:
        raise ValueError("Use a prime power q in [2, 256].")
    p = next((i for i in range(2, isqrt(q) + 1) if q % i == 0), q)
    if p == q:
        return Field(q)
    t, d = q, 0
    while t % p == 0:
        t //= p
        d += 1
    if t != 1:
        raise ValueError("q must be a prime power.")
    return extension(field(p), d)


@cache
def extension(F, degree):
    """Canonical for this lab. Degree one returns F itself."""
    if degree < 1 or degree > 8 or F.order**degree > 256:
        raise ValueError("This small-table lab requires 1 <= degree and q^degree <= 256.")
    if degree == 1:
        return F
    return Field(F.order**degree, F, next(irreducibles(F, degree)))


def roots(E, f):
    return tuple(x for x in range(E.order) if not evaluate(E, f, x))


def from_roots(E, xs):
    p = (1,)
    for x in xs:
        p = times(E, p, (E.neg[x], 1))
    return p
