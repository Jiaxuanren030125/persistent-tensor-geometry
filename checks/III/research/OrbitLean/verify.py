"""Independent finite checks for the orbit calculations. Python 3 standard library."""

from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod


def width_constant(k):
    return (k * k) ** (k - 1) * factorial(k - 1) * 2**k


def rotation_checks():
    multisets = ordered = layers = 0
    for n in range(1, 13):
        for k in range(1, 7):
            M = n - (n + k - 1) // k
            histogram = Counter()
            for e in combinations_with_replacement(range(n), k):
                multiplicity = factorial(k) // prod(factorial(a) for a in Counter(e).values())
                w = min(max((a + r) % n for a in e) for r in range(n))
                gaps = [v - u for u, v in zip(e, e[1:] + (e[0] + n,))]
                assert w == n - max(gaps)
                assert 0 <= w <= M
                histogram[M - w] += multiplicity
                multisets += 1
            assert histogram[0] > 0
            assert sum(histogram.values()) == n**k
            ordered += n**k
            for t, count in histogram.items():
                limit = n * (k * k) ** (k - 1) * (t + 1) ** (k - 1)
                assert count <= limit
                layers += 1
            for q in (2, 3, 4, 5):
                mass = sum(count * q ** (M - t) for t, count in histogram.items())
                assert mass <= n * min(n ** (k - 1), width_constant(k)) * q**M
    print(f"Rotation and weighted bounds passed for {multisets} multisets, "
          f"{ordered} ordered tuples by multiplicity, {layers} nonempty layers.")


def mul(a, b):
    """Multiplication modulo t^5 + t^2 + 1 over the binary field."""
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 32:
            a ^= 0b100101
    return c


def power(x, n):
    u = 1
    for _ in range(n):
        u = mul(u, x)
    return u


def example_checks():
    # Verify the quotient is a field by testing every nonzero element.
    assert all(power(x, 31) == 1 for x in range(1, 32))
    for x in range(32):
        y = power(x, 16)
        assert power(y, 2) == x
        # [[y, x], [1, y]] has rank one at every x.
        assert mul(y, y) ^ x == 0
    assert 2 * 2 * 2 ** (5 - 3) < 32
    print("All 32 evaluations of the unrotated-rank counterexample passed.")


def order_checks():
    cases = 0
    for k in range(1, 9):
        cutoff = k * k * (2 + 16 * k * k)
        for n in (cutoff + 1, cutoff + 2, cutoff + k + 1):
            for q in (2, 3, 4):
                weights = [n**j * q ** ((n + j - 1) // j) for j in range(1, k + 1)]
                assert weights == sorted(weights, reverse=True)
                cases += 1
    print(f"Order comparison passed in {cases} cases above the explicit cutoff.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    rotation_checks()
    example_checks()
    order_checks()
