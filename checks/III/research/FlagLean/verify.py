"""Finite regression examples for the predecessor cube, using only Python.

This program constructs the actual image spaces by enumerating combinations
of active columns over small prime fields. It computes the ranks of the two
signed differentials directly. The universal argument is in Lean.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def basis(vectors, p):
    """Return independent vectors spanning the input modulo p."""
    pivots = {}
    for vector in vectors:
        w = tuple(a % p for a in vector)
        for col, b in sorted(pivots.items()):
            if w[col]:
                w = tuple((a - w[col] * c) % p for a, c in zip(w, b))
        i = next((i for i, a in enumerate(w) if a), None)
        if i is not None:
            inv = pow(w[i], -1, p)
            pivots[i] = tuple((a * inv) % p for a in w)
    return tuple(pivots.values())


def first_homology(p, columns, targets, sources, wrong_corners=False):
    """Total H1 over the four finite coordinate chains."""
    assert len(columns) == len(targets)
    d = len(sources)
    assert all(len(c) == d for c in columns)
    zero = (0,) * d

    @lru_cache(None)
    def target_image(b, b2):
        active = [c for c, (x, y) in zip(columns, targets) if x <= b and y <= b2]
        image = {zero}
        for col in active:
            image = {tuple((z + a * w) % p for z, w in zip(v, col))
                     for a in range(p) for v in image}
        return image

    @lru_cache(None)
    def value(b, b2, a, a2):
        missing = [i for i, (x, y) in enumerate(sources) if x > a or y > a2]
        return frozenset(v for v in target_image(b, b2) if all(v[i] == 0 for i in missing))

    chains = [range(1 + max((z[i] for z in labels), default=0))
              for labels in (targets, sources) for i in range(2)]
    total = 0
    for point in product(*chains):
        def corner(*axes):
            return value(*(q - (i in axes) for i, q in enumerate(point)))

        sides = [corner(i) for i in range(4)]
        first = [w for space in sides for w in basis(space, p)]
        second = []
        for i, j in combinations(range(4), 2):
            pair = sides[i] & sides[j] if wrong_corners else corner(i, j)
            assert pair <= sides[i] and pair <= sides[j]
            for w in basis(pair, p):
                boundary = [0] * (4 * d)
                boundary[i*d:(i+1)*d] = [-z for z in w]
                boundary[j*d:(j+1)*d] = w
                second.append(boundary)
        number = len(first) - len(basis(first, p)) - len(basis(second, p))
        assert number >= 0
        total += number
    return total


def main():
    crossing = ((0, 1), (1, 0))
    for p in (2, 3, 5):
        c = 1 if p == 2 else 2
        counts = [0] * (c + 1)
        for a, b, u, v in product(range(p), repeat=4):
            h = first_homology(p, ((a, b), (u, v)), crossing, crossing)
            assert h <= c
            counts[h] += 1
        assert counts[c] > 0
        print(f"F_{p} on crossed two-label grids, all {p**4} matrices, histogram {counts}")

    actual = first_homology(2, ((1,), (1,)), crossing, ((0, 0),))
    naive = first_homology(2, ((1,), (1,)), crossing, ((0, 0),), wrong_corners=True)
    assert (actual, naive) == (1, 0)
    print(f"Two equal columns. Actual lower corner gives {actual}, image intersection gives {naive}")

    rng = Random(381)
    checks = 0
    for p in (2, 3):
        c = 1 if p == 2 else 2
        for r in range(5):
            for _ in range(12):
                d = rng.randrange(1, 5)
                columns = [tuple(rng.randrange(p) for _ in range(d)) for _ in range(r)]
                targets = [(rng.randrange(3), rng.randrange(3)) for _ in range(r)]
                sources = [(rng.randrange(3), rng.randrange(3)) for _ in range(d)]
                h = first_homology(p, columns, targets, sources)
                assert h <= c * comb(r + 1, 3)
                checks += 1
    print(f"PASS {checks} seeded grids with possible ties, including zero relation labels")


if __name__ == "__main__":
    main()
