"""Exact finite arithmetic checks on the two inverse constructions.

Run with python -B local_inverse.py. Standard library only. The weakened
path test deliberately permits entries forbidden in the actual geometry.
"""
from itertools import product
from collections import Counter

assert __debug__, "Run without -O."
I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def multiply(a, b, p=None):
    result = tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                         for col in zip(*b, strict=True)) for row in a)
    if p:
        return tuple(tuple(x % p for x in row) for row in result)
    return result


def test_block(q):
    """Exhaust the seven allowed positions in A. Invert by cofactors."""
    found = set()
    for a, b, c, d, e, f, g in product(range(q), repeat=7):
        det = (a*d*g+b*(c*f-d*e)) % q
        if not det:
            continue
        adj = ((d*g, b*f, -b*d), (-c*g, a*g-b*e, b*c), (c*f-d*e, -a*f, a*d))
        if adj[1][1] % q or adj[2][0] % q:
            continue
        x = ((a, 0, b), (c, d, 0), (e, f, g))
        inv = pow(det, -1, q)
        y = tuple(tuple(k*inv % q for k in row) for row in adj)
        assert multiply(x, y, q) == multiply(y, x, q) == I
        assert all((a, b, c, d, e, f, g))
        assert f == d*e*pow(c, -1, q) % q and g == b*e*pow(a, -1, q) % q
        assert sum(bool(t) for row in y for t in row) == 7
        found.add((a, b, c, d, e))
    assert len(found) == (q-1)**5
    print("block", q, "tested", q**7, "legal inverse pairs", len(found))


def full_column_rank(mat, q):
    rows = [list(row) for row in mat]
    for j in range(3):
        piv = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if piv is None:
            return False
        rows[piv], rows[j] = rows[j], rows[piv]
        inv = pow(rows[j][j], -1, q)
        for i in range(j+1, len(rows)):
            if rows[i][j]:
                coef = rows[i][j]*inv
                for k in range(j, 3):
                    rows[i][k] = (rows[i][k]-coef*rows[j][k]) % q
    return True


def test_path(q):
    """Four vertices, two exceptional entries, every permitted B column.

    Entries in A restricted to the four vertices are entirely unrestricted.
    Full column rank on those vertices is equivalent to a left inverse with
    both outside coordinates zero across the whole three-edge block.
    """
    counts = Counter()
    for a, b, c, d, e, f in product(range(q), repeat=6):
        inside = ((a, 0, 0), (b, c, 0), (0, d, e), (0, 0, f))
        rank = full_column_rank(inside, q)
        assert not (rank and a == f == 0)
        for u, v in product(range(q), repeat=2):
            counts["tested"] += 1
            if rank:
                counts["allowed"] += 1
                if u or v:
                    counts["nonzero outside"] += 1
            elif a == f == 0:
                extended = inside + ((u, 0, 0), (0, 0, v))
                if full_column_rank(extended, q):
                    counts["two free if unrestricted"] += 1
    assert counts["tested"] == q**8
    assert counts["nonzero outside"] and counts["two free if unrestricted"]
    print("edge block", q, dict(counts))


def weakened_path():
    # Missing both endpoint rows. Each exceptional direction is excluded from
    # its own edge row only. The full path exclusion fails in this negative
    # control. This example concerns the local E,E identity alone.
    a = ((0, 1, -1, 0, 0, 1), (0, 1, 0, 0, -1, 0), (0, -1, 1, 0, 1, 0))
    b = ((0, 0, 0), (1, 1, 0), (0, 1, 1), (0, 0, 0), (1, 0, 0), (0, 0, 1))
    assert multiply(a, b) == I
    assert a[0][4] == a[2][5] == 0 and not any(b[0]+b[3])
    assert all(not full_column_rank(b[:4], p) for p in (2, 3, 5, 7))
    print("weakened local rank condition fails, as expected")


if __name__ == "__main__":
    for modulus in (2, 3, 5, 7):
        test_block(modulus)
        test_path(modulus)
    weakened_path()
    print("PASS")
