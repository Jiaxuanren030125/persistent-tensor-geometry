"""Finite checks for REPORT.md. No numerical cutoff is used to infer a limit."""

from fractions import Fraction as F
from itertools import product
from random import Random


def decoupling():
    """Check the elementary three-point inequality on integer triples."""
    triples = list(product(range(-2, 3), repeat=3))
    for u, v in product(triples, repeat=2):
        cross = abs((u[0] - u[1]) * (v[0] - v[2]))
        same = sum(abs((u[i] - u[j]) * (v[i] - v[j]))
                   for i, j in ((0, 1), (0, 2), (1, 2)))
        assert cross <= 4 * same
    return len(triples) ** 2


def empirical():
    """Check the four-copy identity and all repeated-index coefficients."""
    rng = Random(8007)
    cases = 0
    for n in range(1, 8):
        I = range(n)
        for _ in range(30):
            def kernel():
                k = [[0] * n for _ in I]
                for i in I:
                    for j in range(i + 1):
                        k[i][j] = k[j][i] = rng.randint(-15, 15)
                return k

            x, y = kernel(), kernel()
            a = [x[i][i] for i in I]
            b = [y[i][i] for i in I]
            sx, sy = [sum(row) for row in x], [sum(row) for row in y]

            def cycle(k, i, j, r, s):
                return k[i][j] - k[j][r] + k[r][s] - k[s][i]

            four = sum(cycle(x, *e) * cycle(y, *e)
                       for e in product(I, repeat=4))
            first = sum(x[i][j] * y[i][j] for i, j in product(I, repeat=2))
            second = sum(sx[i] * sy[i] for i in I)
            assert four == 4 * (n * n * first - 2 * n * second + sum(sx) * sum(sy))
            diag = sum(a[i] * b[i] for i in I)
            off = sum(x[i][j] * y[i][j] for i in I for j in I if i != j)
            distinct = sum(x[i][j] * y[i][r]
                           for i, j, r in product(I, repeat=3) if len({i, j, r}) == 3)
            rows = sum(a[i] * sy[i] + b[i] * sx[i] for i in I)
            assert first == off + diag
            assert second == distinct + off + rows - diag
            cases += 1
    return cases


def block_construction():
    """Check the two centered Walsh simplices and the exact series scales."""
    for size in (16, 32, 64):
        m = size - 1
        h = [[(-1) ** ((i & j).bit_count()) for j in range(size)]
             for i in range(size)]
        for i, j in product(range(size), repeat=2):
            assert sum(a * b for a, b in zip(h[i], h[j])) == size * (i == j)
        core = [row[1:] for row in h[1:]]
        assert all(sum(row) == -1 for row in core)
        assert all(sum(col) == -1 for col in zip(*core))
        u = [[m * (i == j) - 1 for j in range(m)] for i in range(m)]
        v = [[m * t + 1 for t in row] for row in core]
        for vectors in (u, v):
            assert all(sum(col) == 0 for col in zip(*vectors))
            norm2 = sum(t*t for t in vectors[0])
            for i, j in product(range(m), repeat=2):
                dot = sum(a*b for a, b in zip(vectors[i], vectors[j]))
                assert (m-1) * dot == ((m-1) if i == j else -1) * norm2
        den = sum(t*t for t in u[0]) * sum(t*t for t in v[0])
        for x, y in product(u, v):
            dot = sum(a*b for a, b in zip(x, y))
            assert den <= 4 * m * dot**2 <= 16 * den
    for n in range(1, 41):
        p, N, r4 = F(1, 2**n), 2**(4*n), 2**(7*n)
        # The radius r obeys r^2 = 2^(7n/2). Squaring avoids irrational values.
        assert p**4 * r4 / N == p
        assert p**2 * r4 / N**2 == p**3
        assert p**3 * r4 / N == 1
    return 3, 40


def sparse_tails():
    """Check exact layer-cake values and shell energy for the sparse example."""
    c = F(1, 4)
    shells = {}
    base_mass = F(1)
    for m in range(1, 7):
        k = 2**m
        sample_size = 2**(k // 2)
        mass = c / ((k - 1) * sample_size)
        base_mass -= (k - 1) * mass
        assert base_mass > 0
        for i in range(1, k):
            shells[i, k-i] = mass
        assert sample_size * (k - 1) * mass == c
        assert 2**k * (k - 1) * mass**2 == c**2 / (k - 1)
    shells[0, 0] = base_mass
    lower = sum(2**(i+j) * p*p for (i, j), p in shells.items())
    exact = sum(2**(min(i, r) + min(j, s)) * p*q
                for (i, j), p in shells.items() for (r, s), q in shells.items())
    # (1 + 2 sum_{m>=1} 2^{-m/2})^2 = (3+2sqrt(2))^2 < 34.
    assert lower <= exact < 34 * lower
    return len(shells)


if __name__ == "__main__":
    print("Three-point inequality, integer pairs of triples", decoupling())
    print("Empirical identity and diagonal decomposition, cases", empirical())
    print("Walsh sizes and exact scales", block_construction())
    print("Joint-tail finite support size", sparse_tails())
