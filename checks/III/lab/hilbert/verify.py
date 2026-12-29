"""Deterministic exact checks for the lattice disagreement calculator."""

import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import ceil, isqrt
from pathlib import Path

from binary_f2 import corners
from grids import Diagram, rref
from hilbert import barcode, compare_bars, compare_grids, exact_text, inner_product, solve


def example(name):
    path = Path(__file__).with_name("examples") / (name + ".json")
    return json.loads(path.read_text(encoding="utf-8"), parse_float=str)


def split(polygon, a, b):
    """Cut a convex polygon along z = a + b*t, keeping both sides."""
    values = [z - a - b * t for t, z in polygon]
    if min(values) >= 0 or max(values) <= 0:
        return [polygon]
    above, below = [], []
    for i, p in enumerate(polygon):
        q = polygon[i - 1]
        u, v = values[i], values[i - 1]
        if u * v < 0:
            cross = tuple(x + u * (y - x) / (u - v) for x, y in zip(p, q))
            above.append(cross)
            below.append(cross)
        if u >= 0:
            above.append(p)
        if u <= 0:
            below.append(p)
    return [above, below]


def clipped_integral(M, N, c):
    """Independent line calculation using actual lattice indices and all ranks."""
    X, Y, c = barcode(M), barcode(N), F(c)
    cuts = sorted({p for I in X + Y for p in I})
    gap = min(b - a for a, b in zip(cuts, cuts[1:]))
    lo = gap / (2 * (c + 2))  # Deliberately half the calculator's cutoff.
    hi = max((b - a) / 2 for a, b in X + Y)
    limit = 1 + ceil(max(map(abs, cuts)) / (c * lo))
    indices = range(-limit, limit + 1)
    cells = [[(lo, F(0)), (hi, F(0)), (hi, c * hi), (lo, c * lo)]]
    lines = {(p, s - n * c) for n in indices for a, b in X + Y
             for p, s in ((a, 1), (b, -1))}
    for a, b in sorted(lines):
        cells = [piece for cell in cells for piece in split(cell, a, b)]
    total = c * lo**2 / 2
    answer = total if X != Y else F(0)
    for cell in cells:
        t, z = (sum(values) / len(cell) for values in zip(*cell))
        area = sum(cell[i - 1][0] * y - cell[i - 1][1] * x
                   for i, (x, y) in enumerate(cell)) / 2
        assert area > 0
        total += area
        points = [z + n * c * t for n in indices]
        active = [p for p in points if any(a <= p - t and p + t < b for a, b in X + Y)]

        def ranks(Z):
            return [sum(a <= p - t and q + t < b for a, b in Z)
                    for p, q in combinations_with_replacement(active, 2)]

        if ranks(X) != ranks(Y):
            answer += area
    assert total == c * hi**2 / 2
    return answer, len(cells)


def check_integration():
    line = example("line")
    assert solve(line).q2 == F(101, 210)
    cases = [
        (line["M"], line["N"], line["c"]),
        ([(0, 2)], [(0, 1), (1, 2)], 2),
        ([(0, 3), (1, 2)], [(0, 2), (1, 3)], 4),
        ([(-1, 2)] * 2, [(-1, 2), (0, 2)], 3),
        ([(0, 1), (1, 2)], [(1, 2), (0, 1)], 2),
        ([("1/3", "5/3")], [], "2/3"),
    ]
    count = 0
    for M, N, c in cases:
        want, regions = clipped_integral(M, N, c)
        got = compare_bars(M, N, c)
        assert got.q2 == want, (M, N, c, got.q2, want)
        count += regions
    print(f"Polygon clipping and sampled arrow ranks: {len(cases)} pairs, {count} regions")


def check_output_size():
    # See the README for the proof. The checks use the general calculator,
    # which has no special treatment for these separated intervals.
    assert exact_text(F(1, 10**5000 + 1)) == "1/1" + "0" * 4999 + "1"
    for D in (2, 3, 5, 8, 12, 19, 37, 64, 128):
        expected = F(3, 16) - F(1, 16 * (2 * D + 1)) - sum(
            F((k - D)**2, 2 * k * (k * k - 1)) for k in range(D + 1, 2 * D))
        q2 = compare_bars([(0, 1)], [(D, D + 1)], 2).q2
        assert q2 == expected
        for p in range(D + 2, 2 * D - 1):
            if all(p % n for n in range(2, isqrt(p) + 1)):
                assert q2.denominator % p == 0
    print(f"Separated bars: D={D}, linear denominator bits={q2.denominator.bit_length()}")


def matching_costs(M, N):
    """Independent minima over partial matchings for bottleneck and R2 transport."""
    @lru_cache(maxsize=None)
    def costs(left, right):
        if not left:
            radii = [(b - a) / 2 for a, b in right]
            return max(radii, default=F(0)), sum((s**2 for s in radii), F(0))
        a, b = left[0]
        r = (b - a) / 2
        h, w = costs(left[1:], right)
        options = [(max(h, r), w + r**2)]
        for j, (u, v) in enumerate(right):
            s = (v - u) / 2
            h, w = costs(left[1:], right[:j] + right[j + 1:])
            # Deletion and recreation are already covered by the unmatched cases.
            edge = abs(r**2 - s**2) + min(r, s) * abs(a + b - u - v)
            options.append((max(h, abs(a - u), abs(b - v)), w + edge))
        return min(x for x, _ in options), min(y for _, y in options)

    return costs(M, N)


def bounds(q2, d, c, h, mass):
    lower = c**d * h**(d + 1) / ((c + 2)**(d + 1) * (d + 1))
    assert lower <= q2 <= h * mass, (lower, q2, h * mass)


def positive_definite(G):
    while G:
        assert G[0][0] > 0
        G = [[x - row[0] * y / G[0][0] for x, y in zip(row[1:], G[0][1:])]
             for row in G[1:]]


def check_barcodes():
    bars = ((0, 1), (1, 2), (0, 2))
    family = [barcode([bar for bar, n in zip(bars, mult) for _ in range(n)])
              for mult in product(range(3), repeat=3)]
    indices = range(len(family))
    costs = {(i, j): matching_costs(family[i], family[j])
             for i, j in combinations_with_replacement(indices, 2)}
    comparisons = cancellations = 0
    for c in (F(1), F(2), F(7, 2)):
        distances = {}
        for (i, j), (h, D) in costs.items():
            X, Y = family[i], family[j]
            result = compare_bars(X, Y, c)
            v = result.q2
            mass = sum((b - a for a, b in X + Y), F(0))
            bounds(v, 1, c, h, mass)
            assert v <= 2 * D <= h * mass and (v == 0) == (i == j)
            short_energy = sum((u * (b - a - u) for a, b in X + Y
                                for u in [min(h, (b - a) / 2)]), F(0))
            r = max([1] + [sum(a <= p < b for a, b in Z) for Z in (X, Y) for p in (0, 1)])
            assert v <= short_energy <= h * mass
            assert v <= r * D and D >= h**2 / (4 * r)
            distances[i, j] = distances[j, i] = v
            if c == 2:
                Z = barcode([(-1, 1), (0, 2)])
                assert compare_bars(Y, X, c) == result
                assert compare_bars(X + Z, Y + Z, c) == result
                assert compare_bars(3 * X, 3 * Y, c) == result
                cancellations += 1
            comparisons += 1
        for i, j, k in product(indices, repeat=3):
            assert distances[i, k] <= distances[i, j] + distances[j, k]
        # Twice the Gram matrix, anchored at the empty barcode.
        positive_definite([[distances[i, 0] + distances[0, j] - distances[i, j]
                            for j in indices[1:]] for i in indices[1:]])
    print(f"Line bounds: {comparisons} pairs, {cancellations} cancellations and triplings")
    print(f"Triangle inequalities: {3 * len(family)**3}, positive Gram matrices: 3")


def chain(a, b, field):
    data = dict(nodes=[[0, 1], [1, 2], [2, 1]],
                arrows=[[[0], [1], [[a[0]], [a[1]]]], [[1], [2], [list(b)]]])
    x, y = int(any(a)), int(any(b))
    z = sum(u * v for u, v in zip(a, b))
    z = z % 2 if field == "F2" else int(z != 0)
    bars = ([(0, 3)] * z + [(0, 2)] * (x - z) + [(1, 3)] * (y - z)
            + [(0, 1)] * (1 - x) + [(1, 2)] * (2 - x - y + z) + [(2, 3)] * (1 - y))
    return data, bars


def check_chains():
    vectors = list(product(range(2), repeat=2))
    count = 0
    for field in ("Q", "F2"):
        family = [chain(a, b, field) for a, b in product(vectors, repeat=2)]
        for (M, X), (N, Y) in combinations_with_replacement(family, 2):
            assert compare_grids([[0, 1, 2, 3]], M, N, 2, field) == compare_bars(X, Y, 2)
            count += 1
    # The second arrow matrix has determinant -2.
    def arrow(A):
        return dict(nodes=[[0, 3], [1, 3]], arrows=[[[0], [1], A]])

    M = arrow([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    N = arrow([[1, 1, 0], [1, 0, 1], [0, 1, 1]])
    assert compare_grids([[0, 1, 2]], M, N, 2, "Q").q2 == 0
    assert compare_grids([[0, 1, 2]], M, N, 2, "F2").q2 == F(1, 2)
    print(f"Matrix chains versus bar decompositions: {count} pairs, field change checked")


def fork(a, b, common=False):
    nodes = [[0, 1, 1], [1, 0, 1], [1, 1, 2]]
    arrows = [[v, [1, 1], [[u[0]], [u[1]]]] for v, u in zip([[0, 1], [1, 0]], [a, b])]
    if common:
        # Direct sum with the full square indicator. Both new paths are nonzero.
        nodes = [[0, 0, 1]] + [[x, y, d + 1] for x, y, d in nodes]
        arrows = [[v, w, [row + [0] for row in A] + [[0, 1]]] for v, w, A in arrows]
        arrows += [[[0, 0], v, [[0], [1]]] for v in ([0, 1], [1, 0])]
    return dict(nodes=nodes, arrows=arrows)


def check_gl():
    vectors = list(product(range(2), repeat=2))
    keys = (((0, 0), (1, 1)),) * 2
    reps = {(a, b): Diagram((2, 2), fork(a, b), "F2").image(keys)
            for a, b in product(vectors, repeat=2)}
    for pair, U in reps.items():
        # All six elements of GL(2,2), with trivial source automorphisms.
        orbit = {tuple(tuple((x * i + y * j) % 2 for i, j in zip(p, q)) for x, y in pair)
                 for p, q in product(vectors[1:], repeat=2) if p != q}
        for other, V in reps.items():
            assert U.isomorphic(V) == U.isomorphic(V, direct=True) == (other in orbit)
    print(f"F2 forks, radical versus determinants and GL action: {len(reps)**2} ordered pairs")


def check_plane():
    for L in (F(1), F(5, 3)):
        for c in (F(2, 3), F(2), F(4)):
            axes = [[-7, -7 + L], [1, 1 + L]]
            q2 = compare_grids(axes, dict(nodes=[[0, 0, 1]]), dict(nodes=[]), c).q2
            assert q2 == L**3 * (c / (c + 2))**2 / 6
            bounds(q2, 2, c, L / 2, L**2)
    for name, expected, h, mass in (("fork", F(13, 216), F(1, 2), 8),
                                     ("four-lines", F(85, 1512), F(1), 32)):
        obj = example(name)
        size = len(obj["axes"][0]) - 1
        A, B = (Diagram((size, size), obj[k], obj["field"]) for k in ("M", "N"))
        assert A.dims == B.dims
        for u, v in product(A.dims, repeat=2):
            if all(i <= j for i, j in zip(u, v)):
                assert len(rref(A.path(u, v), A.binary)[1]) == len(rref(B.path(u, v), B.binary)[1])
        for c, target in ((4, expected), (2, F(1, 24))):
            result = solve(dict(obj, c=c))
            assert result.q2 == target
            bounds(result.q2, 2, F(c), h, mass)
            if name == "fork":
                X = fork([1, 0], [1, 0], True)
                Y = fork([1, 0], [0, 1], True)
                for field in ("Q", "F2"):
                    assert compare_grids(obj["axes"], X, Y, c, field) == result
                Z = fork(["1/2", "1/3"], [2, "4/3"])
                assert compare_grids(obj["axes"], obj["M"], Z, c).q2 == 0
            print(f"{name}, c={c}, equal point and arrow ranks, Q2={result.q2}")


def check_dyadic():
    for name, kernel in (("fork", F(25, 224)), ("four-lines", F(207, 224))):
        data = example(name)
        for schedule in ("dyadic", "weighted"):
            obj = dict(data, schedule=schedule)
            result = solve(obj)
            assert result.q2 == F(19, 336)
            assert inner_product(obj, result) == kernel
            assert result.prefix_end == F(1, 8) and result.prefix_mass == F(1, 224)
    # Powers of two give closed forms by summing the full shells and the
    # final triangular cap. Include a large scale with a non-unit weight.
    for exponent in (-70, 0, 1, 2, 3, 9, 100):
        L = F(2)**exponent
        X = [(0, L)]
        unweighted = F(5, 48) * L**2
        weighted = unweighted if exponent <= 2 else F(14, 3) - 12 / L
        assert compare_bars(X, [], 2, "dyadic").q2 == unweighted
        assert compare_bars(X, [], 2, "weighted").q2 == weighted
    # At every relevant scale the two separated bars differ by an integer
    # number of steps. Their occupied phases agree but their labels do not.
    far = 2**180
    tiny = F(2)**-64
    X, Y = [(0, 1)], [(far, far + 1)]
    Z = [(far, far + tiny)]
    for schedule in ("dyadic", "weighted"):
        assert compare_bars(X, Y, 2, schedule).q2 == F(5, 48)
        assert compare_bars(X + Z, X, 2, schedule).q2 == F(5, 48) * tiny**2
        assert compare_bars(2 * X, 2 * Y, 2, schedule).q2 == F(5, 48)
    # For the laws (0, X+X)/2 and (X, X)/2 the nonzero-label frequencies
    # give exactly 3/4 times the squared distance from X to zero.
    X = [(0, 8)]
    measures = [([], F(1, 2)), (X + X, F(1, 2)), (X, -F(1))]
    value = sum(a * b * inner_product(dict(M=U, N=V, schedule="weighted"))
                for U, a in measures for V, b in measures)
    assert value == F(3, 4) * F(19, 6)
    print("Dyadic and weighted shells, long gaps, polarization and empirical means checked")


def check_orbit():
    data = example("orbit-f2")
    keys = (tuple((i, i) for i in range(4)),) * 2
    M, N = (Diagram((4, 4), data[k], "F2") for k in ("M", "N"))
    for obj in (M, N):
        arms = [obj.path((i, 3 - i), (3, 3)) for i in range(4)]
        for i, j in product(range(4), repeat=2):
            combined = [a + b for a, b in zip(arms[i], arms[j])]
            assert len(rref(combined, True)[1]) == (3 if i == j else 6)
    A, B = M.image(keys), N.image(keys)
    assert corners(A, A) == (3, 3, 3, 3)
    assert corners(A, B) == (3, 3, 0, 0)
    assert solve(data).q2 == F(2, 7)
    assert solve(dict(data, schedule="linear")).q2 == F(1, 8)
    print("Orbit pair over F2: corner dimensions (3, 3, 0, 0), dyadic 2/7, linear 1/8")


def check_validation():
    bad = fork([1, 0], [1, 0], True)
    bad["arrows"][-1][-1] = [[1], [0]]
    empty = dict(nodes=[])
    for args in [
        dict(M=[[2, 1]], N=[]),
        dict(M=[], N=[], c=0),
        dict(M=[], N=[], c=1.1),
        dict(M=[], N=[], schedule="unknown"),
        dict(M=empty, N=empty, axes=[[0, 1, 1]]),
        dict(M=bad, N=empty, axes=[[0, 1, 2]] * 2),
        dict(M=empty, N=empty, axes=[[0, 1]], field="F3"),
    ]:
        try:
            solve(args)
        except ValueError:
            continue
        raise AssertionError("Invalid input accepted")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions execute")
    check_validation()
    check_integration()
    check_output_size()
    check_barcodes()
    check_chains()
    check_gl()
    check_plane()
    check_dyadic()
    check_orbit()
    print("PASS")
