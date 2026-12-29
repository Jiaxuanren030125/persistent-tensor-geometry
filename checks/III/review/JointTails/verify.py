"""Finite exact checks for REPORT.md. Run with Python 3, standard library only."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def clip(x, m):
    return max(-m, min(x, m))


def check_one_sided():
    values = range(-7, 8)
    for a, b, c, d in product(values, repeat=4):
        cross_minus = max(0, -a * d) + max(0, -c * b)
        bound = max(0, -a * b) + max(0, -c * d) + max(0, (a - c) * (b - d))
        assert cross_minus <= bound
    for a, c, m in product(values, values, range(8)):
        total = a + c
        clipped = clip(a, m) + clip(c, m)
        assert clipped * total >= 0 and abs(clipped) <= abs(total)
    print("Scalar sign inequality:", len(values) ** 4, "cases")


def check_thresholds():
    count = 0
    for n in range(1, 26):
        for i in range(n + 1):
            for j in range(n - i + 1):
                for k in range(n - i - j + 1):
                    # Joint counts i,j,k,l for bits 00,01,10,11.
                    l = n - i - j - k
                    p = F(k + l, n)
                    q = F(j + l, n)
                    joint_change = F(2 * i * l + 2 * j * k, n*n)
                    disjoint = 4 * p * (1-p) * q * (1-q)
                    shared = (i*p*q + j*p*(1-q) + k*(1-p)*q + l*(1-p)*(1-q)) / n
                    u = F(l, n) - p*q
                    linear = u * (1-2*p) * (1-2*q)
                    assert shared == disjoint + linear
                    assert joint_change == disjoint + 2*linear + 4*u*u
                    assert 2 * joint_change >= disjoint
                    assert 3 * joint_change >= 2*shared
                    count += 1
    print("Indicator threshold laws:", count)


def centered(matrix, mass):
    total = sum(mass)
    rows = [sum(p * z for p, z in zip(mass, row)) for row in matrix]
    mean = sum(p * r for p, r in zip(mass, rows))
    return [
        [
            v * total**2 - total * (rows[i] + rows[j]) + mean
            for j, v in enumerate(row)
        ]
        for i, row in enumerate(matrix)
    ]


def check_canonical():
    mass = [1, 2, 4, 3, 5]
    size = len(mass)
    indices = range(size)
    for seed in range(10):
        def array(t):
            return [
                [((i + j) * (i * j + t) + t * abs(i - j)) % 11 - 5
                 for j in indices] for i in indices
            ]
        a = centered(array(seed), mass)
        b = centered(array(seed + 3), mass)
        for matrix in (a, b):
            assert all(sum(v * p for v, p in zip(row, mass)) == 0 for row in matrix)
        pair_sum = sum(
            mass[i] * mass[j] * a[i][j] * b[i][j]
            for i, j in product(indices, repeat=2)
        )
        cycle_sum = 0
        cross_sums = [0] * 4
        for i, j, k, l in product(indices, repeat=4):
            p = mass[i] * mass[j] * mass[k] * mass[l]
            x = a[i][j] + a[k][l]
            y = b[i][j] + b[k][l]
            u = a[j][k] + a[l][i]
            v = b[j][k] + b[l][i]
            cycle_sum += p * (x - u) * (y - v)
            for idx, m in enumerate((1, 11, 51, 150)):
                mixed = clip(a[i][j], m) + clip(a[k][l], m)
                cross_sums[idx] += p * mixed * v
        assert cycle_sum == 4 * pair_sum * sum(mass)**2
        assert cross_sums == [0] * len(cross_sums)
    print("Nonuniform canonical laws: 10, clipping thresholds: 4")


def check_simplices():
    for n in (1, 2):
        a = 2**n
        m = a**4
        h = a**2
        indices = range(m)
        # Integer signs of sqrt(m) times the tensor power of (J-2I)/2.
        def entry(i, j):
            same = sum(
                ((i >> k) & 3) == ((j >> k) & 3) for k in range(0, 4 * n, 2)
            )
            return (-1)**same
        matrix = [[entry(i, j) for j in indices] for i in indices]
        for i in indices:
            assert sum(matrix[i]) == h
            for j in range(i + 1):
                dot = sum(x * y for x, y in zip(matrix[i], matrix[j]))
                assert dot == (m if i == j else 0)
        cross = [F(sign * h - 1, m - 1) for sign in matrix[0]]
        assert set(cross) == {F(1, h + 1), F(-1, h - 1)}
        assert sum(cross) == 0 and sum(map(abs, cross)) / m == F(1, h)
        assert (1 + (m - 1) * F(1, m - 1)) / m == F(2, m)
    for beta in (2, 3, 4, 7):
        for n in range(1, 13):
            a = 2**n
            p = F(1, a**(beta + 3))
            root_m = a**2
            b2 = root_m / (p**2 * a**(beta - 1))
            assert p**2 * b2 * a**beta / root_m**2 == F(1, a)
            assert p**2 * b2 * a**(beta - 1) / root_m == 1
    print("Simplex orders: 16 and 256, exact scale checks: 48")


def check_scales():
    # The upper-envelope proof in §3 applies to any finite nonnegative sequence.
    for b in product(range(4), repeat=6):
        selected = [
            i for i, value in enumerate(b)
            if all(x <= 2**abs(j - i) * value for j, x in enumerate(b))
        ]
        assert all(
            any(x * 2**abs(j - i) <= b[i] for i in selected)
            for j, x in enumerate(b)
        )
        assert 3 * sum(x*x for x in b) <= 5 * sum(b[i]**2 for i in selected)
    print("Finite dominant-scale inequalities:", 4**6, "sequences")


def check_negative_examples():
    edges = ((0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 0, -1))
    for y in product((0, 1), repeat=4):
        hat = sum(s * abs(y[i] - y[j]) for i, j, s in edges)
        assert hat in (-2, 0, 2)
        assert all(s * hat >= 0 for i, j, s in edges if y[i] != y[j])
    # The Hilbert construction at alpha=4, delta=1/4 and L=6.
    delta = F(1, 4)
    assert F(1, 6 - 1) < delta
    same_level = 2 - (2 * (1 - delta))**2
    assert same_level == -F(1, 4)
    positive = negative = F(0)
    for n in range(1, 65):
        radius = 6**n
        m = 2**n
        # Unnormalized p_n to remove a common squared factor.
        p = F(1, radius**4)
        positive += 4 * p**2 * radius**8 / m
        negative -= same_level * 2 * p**2 * radius**8 * F(m - 1, m)
    assert positive < 4 and negative > F(63, 2)
    print("Binary sign patterns: 16, Hilbert same-edge levels: 64")


def root_comparison(a, b, c, d):
    """Return the exact sign of sqrt(a)+sqrt(b)-sqrt(c)-sqrt(d)."""
    m = a + b - c - d
    if m < 0:
        return -root_comparison(c, d, a, b)
    t = m*m + 4*a*b - 4*c*d
    if t >= 0:
        return int(t > 0 or m*m*a*b > 0)
    z = 16*m*m*a*b - t*t
    return (z > 0) - (z < 0)


def check_status_table():
    # Sorted lacunary support from §3. Exact half-power comparisons use
    # integer squares, avoiding floating point near zero.
    pairs = [(0, 0)]
    radii = [2, 16, 4096, 2**36]
    for r, s in zip(radii, radii[1:]):
        pairs += [(2*r, s), (s, 2*s)]
    assert len(pairs) == 7
    for points in product(pairs, repeat=4):
        dx, dy = [
            [abs(points[i][coord] - points[(i+1) % 4][coord]) for i in range(4)]
            for coord in (0, 1)
        ]
        for alpha in (1, 2, 3, 4):
            hats = [sum((-1)**i * u**alpha for i, u in enumerate(d)) for d in (dx, dy)]
            assert hats[0] * hats[1] >= 0
        half = [root_comparison(d[0], d[2], d[1], d[3]) for d in (dx, dy)]
        assert half[0] * half[1] >= 0
    # Two ordinary Hilbert levels of §8, with the diagonal correction
    # deliberately excluded exactly as in the sign argument.
    strata = [(0, False), (1, False), (1, True), (2, False), (2, True)]
    for points in product(strata, repeat=4):
        alt_x = alt_y = 0
        for i, (level, is_b) in enumerate(points):
            other, other_b = points[(i+1) % 4]
            if level and level == other:
                value = (-1)**i * 16**level
                alt_y += 2 * value
                if is_b and other_b:
                    alt_x -= value
        assert alt_x * alt_y <= 0
    # Taylor remainder in §7 at the exact exponent two, with c=1/2.
    for m, n in combinations_with_replacement(range(3, 21), 2):
        if m == n:
            continue
        r, s = 2**n, 2**m
        kx = 2 * r * s
        ky = r**2 + s**2 - (r + F(s, 2))**2
        assert ky + F(kx, 2) == F(3 * s**2, 4)
    print("Matching signs:", len(pairs)**4 * 5, "cases")
    print("Negative-block signs:", len(strata)**4, "cases, tree scale pairs: 153")


if __name__ == "__main__":
    check_one_sided()
    check_thresholds()
    check_canonical()
    check_simplices()
    check_scales()
    check_negative_examples()
    check_status_table()
