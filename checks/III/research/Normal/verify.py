"""Independent finite checks for Normal.tex, using only the Python standard library.

Run with Python 3.10 or newer. GF(2) ranks and rational identities are exact.
The real-parameter tests use floating point and explicit tolerances.
None of these checks verifies the continuum arguments or the input theorem.
"""
from fractions import Fraction as Rat
from itertools import product, permutations, combinations_with_replacement
from math import pi, sqrt, isclose
from typing import NamedTuple


def close(x, y):
    assert isclose(x, y, rel_tol=3e-11, abs_tol=5e-13), (x, y)


def insert(basis, value):
    """Rank-one update of a bit-packed GF(2) column basis."""
    while value:
        pivot = value.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = value
            return
        value ^= basis[pivot]


class Graph(NamedTuple):
    vertices: set
    boundaries0: dict
    cycles1: list
    boundaries1: dict


def shell(k, side, lo, hi):
    """Periodic cubical 2-skeleton induced by the transverse shell vertices."""
    pts = list(product(range(side), repeat=k))
    index = {p: i for i, p in enumerate(pts)}
    vertices = {p for p in pts if lo**2 <= sum(min(t, side-t)**2 for t in p) <= hi**2}

    def step(p, a):
        return p[:a] + ((p[a]+1) % side,) + p[a+1:]

    def edge(p, a):
        return 1 << (k*index[p]+a)

    forest, cycles, boundary1 = {}, [], {}
    for p in sorted(vertices):
        for a in range(k):
            q = step(p, a)
            if q not in vertices:
                continue
            c, v = edge(p, a), (1 << index[p]) ^ (1 << index[q])
            while v:
                pivot = v.bit_length() - 1
                if pivot not in forest:
                    forest[pivot] = (v, c)
                    break
                v ^= forest[pivot][0]
                c ^= forest[pivot][1]
            if not v:
                cycles.append(c)
            for b in range(a):
                r = step(p, b)
                if r in vertices and step(q, b) in vertices:
                    insert(boundary1, edge(p, a) ^ edge(p, b) ^ edge(r, a) ^ edge(q, b))
    return Graph({index[p] for p in vertices},
                 {j: v for j, (v, _) in forest.items()}, cycles, boundary1)


def map_rank(g, h, k):
    """rank H1(g x T^(3-k)) -> H1(h x T^(3-k)) by inclusion."""
    assert g.vertices <= h.vertices
    b0, b1 = h.boundaries0.copy(), h.boundaries1.copy()
    for i in g.vertices:
        insert(b0, 1 << i)
    for cycle in g.cycles1:
        insert(b1, cycle)
    return len(b1)-len(h.boundaries1)+(3-k)*(len(b0)-len(h.boundaries0))


def check_shells():
    # Digital tests use radius 3/12 for each model. Thin and empty shells
    # are deliberately excluded. This is not a digital convergence theorem.
    n = 12
    count = 0
    for k in range(1, 4):
        shapes = {(lo, hi): shell(k, n, lo, hi)
                  for lo in (0, 1, 2) for hi in (5, 6, 8, 9, 11)}
        for (l, u), g in shapes.items():
            for (ll, uu), h in shapes.items():
                if ll > l or uu < u:
                    continue
                if k == 3:
                    want = 3*int(2*u >= n)
                elif k == 2:
                    want = 1+2*int(2*u >= n)+int(ll > 0 and 2*uu*uu < n*n)
                else:
                    want = 2+int(l == 0 and 2*u >= n)+2*int(ll > 0 and 2*uu < n)
                got = map_rank(g, h, k)
                assert got == want, (k, (l, u), (ll, uu), got, want)
                count += 1
    return count


def gl3():
    """All invertible maps and their inverses on GF(2)^3, stored by columns."""
    group = []
    for columns in product(range(1, 8), repeat=3):
        images = {((columns[0] if x & 1 else 0)
                   ^ (columns[1] if x & 2 else 0)
                   ^ (columns[2] if x & 4 else 0)): x for x in range(8)}
        if len(images) == 8:
            inv = tuple(images[1 << i] for i in range(3))
            def support(cols):
                return [(i, j) for i in range(3) for j in range(3) if cols[i] & (1 << j)]
            group.append((support(columns), support(inv)))
    assert len(group) == 168
    return group


class Shape(NamedTuple):
    family: str
    radius: float
    volume: float
    spectrum: tuple
    births: tuple


def shape(row, r):
    k = {"B": 3, "C": 2, "S": 1}[row[0]]
    a = .5-r
    v = (2*r, pi*r*r, 4*pi*r**3/3)[k-1]
    q = (2., pi*r, 4*pi*r*r/3)[k-1]
    birth = (a, r if k == 1 else 0.)
    if row.endswith("-"):
        v, birth = 1-v, birth[::-1]
    return Shape(row, r, v, (q,)*k + (0.,)*(3-k), ((0., 0.),)*(3-k)+(birth,)*k)


def maps_cost(A, B, group):
    # Each nonzero matrix coefficient needs its target born after at most
    # the allowed delay. A simultaneous inverse supplies both returns.
    g = [[max(0, c-x, d-y) for c, d in B] for x, y in A]
    h = [[max(0, x-c, y-d) for x, y in A] for c, d in B]
    return min(max(max(g[i][j] for i, j in f), max(h[i][j] for i, j in b))
               for f, b in group)


def metric(A, B):
    return max(abs(x-y) for a, b in zip(A.births, B.births) for x, y in zip(a, b))


def check_distances():
    cases = ([shape(row, r) for row in ("B", "B-") for r in (1e-8, .07, .25, 1/3)] +
             [shape(row, r) for row in ("C", "C-") for r in (2/9, .25, .3, 1/pi)] +
             [shape("S", r) for r in (1/(2*pi), 1/6, .25, .3, .5-1/(2*pi))])
    group = gl3()
    checked = 0
    for A, B in combinations_with_replacement(cases, 2):
        exact = metric(A, B)
        close(exact, maps_cost(A.births, B.births, group))
        for i in range(2):
            x, y = ([b[i] for b in model.births] for model in (A, B))
            best = min(max(abs(t-s) for t, s in zip(x, perm)) for perm in permutations(y))
            close(best, max(abs(t-s) for t, s in zip(x, y)))
        if A.family == B.family:
            close(exact, abs(A.radius-B.radius))
        else:
            assert exact+1e-12 >= 1/6
            for S in (A, B):
                if S.family[0] == "C":
                    assert min(1/sqrt(2)-S.radius, S.radius) <= 2*exact
                if S.family[0] == "S":
                    assert min(.5-S.radius, S.radius) <= 2*exact
        checked += 1

    samples = []
    for i in range(73):
        x = i/72
        for sign in ("", "-"):
            samples.append(shape("B"+sign, max(1e-12, x/3)))
            samples.append(shape("C"+sign, 2/9+x*(1/pi-2/9)))
        samples.append(shape("S", 1/(2*pi)+x*(.5-1/pi)))
    samples.append(shape("S", 1/6))
    constants = [3/sqrt(8*pi), 12-8*pi/9, 1/(6*(sqrt(2*pi/9)-sqrt(4*pi/27)))]
    extrema = [0., 0., 0.]
    n = 0
    for A, B in combinations_with_replacement(samples, 2):
        dist = metric(A, B)
        if dist == 0:
            continue
        diff = abs(A.volume-B.volume)
        q, qq = A.spectrum[0], B.spectrum[0]
        delta = max(diff, abs(q-qq))
        full = max(diff, *(abs(a-b) for a, b in zip(A.spectrum, B.spectrum)))
        root = max(diff, abs(sqrt(q)-sqrt(qq)))
        ratios = [dist/sqrt(delta), full/dist, dist/root]
        for j, ratio in enumerate(ratios):
            assert ratio <= constants[j]+1e-11, (A, B, j, ratio)
            extrema[j] = max(extrema[j], ratio)
        n += 1
    for value, target in zip(extrema, constants):
        close(value, target)
    return checked, n, extrema


def check_geometry():
    R = Rat(13, 20)
    assert (R+Rat(3, 10))**2 > Rat(3, 4)
    assert (Rat(71, 100)-Rat(3, 10))**2 < R*R-Rat(1, 4)
    assert Rat(71, 100)**2 > Rat(1, 2)
    # Use the classical 3 < pi < 22/7 bounds for this contact margin.
    assert Rat(9, 16)+Rat(7, 44)**2 > Rat(49, 64)**2
    assert Rat(24, 100)**3 < Rat(1, 64)-Rat(9, 4*64**2)
    assert Rat(3, 4)-Rat(1, 6)-Rat(2, 64) > 1-2*Rat(24, 100)
    assert Rat(3, 4)*(1+2*Rat(3, 8)) == Rat(21, 16)
    branches = [0, 0]
    for i in range(1, 1025):
        e = i/(64*1025)
        r = (1/64-9*e*e/4)**(1/3)
        p = 1/(2*pi)
        gap0, gap1 = 1-2*r, sqrt(9/16+p*p)-r-e
        b = min(gap0, gap1)/2
        branches[int(gap0 > gap1)] += 1
        close(4*pi*r**3/3+3*pi*e**2, 4*pi/(3*64))
        assert b >= .25 and r+2*b > R
        assert 4*pi*r*r+6*pi*e > pi/4
    assert min(branches) > 0
    S = Rat()
    for n in range(1, 129):
        S += Rat(1, 4*n*n-1)
        assert S == Rat(n, 2*n+1)
        # Fourier envelope with the stated normalization has energy 1/S
        # before multiplying by pi/(2r).
        assert sum(Rat(1, 4*j*j-1)/S**2 for j in range(1, n+1)) == 1/S
    for n in (20, 50, 100, 200):
        b = Rat(1, n)
        for L in (Rat(1, 3), Rat(1, 2), Rat(8, 9)):
            a = (L-b+(n-1)*b**3)/(n+1)
            E, F = [L-b]+[b**3]*(n-1), [2*a]+[a]*(n-1)
            assert sum(E) == sum(F)
            for sequence in (E, F):
                t = Rat()
                for i, length in enumerate(sequence):
                    t += (-1)**i * length
                    assert b**4 < t < L-b**4
    return branches


def check_measurements():
    # Noise thresholds from the two extremal cross-branch pairs.
    for radius, full, threshold in ((1/3, False, pi/27), (1/sqrt(12), True, pi/18)):
        B, C = shape("B", radius), shape("C", 2/9)
        gap = max(abs(B.volume-C.volume), *(abs(x-y) for x, y in
                  list(zip(B.spectrum, C.spectrum))[:3 if full else 1]))
        close(gap, 2*threshold)
        for j in range(1, 50):
            eta = j*threshold/50
            s = 1e-12
            X = shape("B", s)
            Y = shape("B", sqrt(s*s+3*eta/(2*pi)))
            assert abs(X.volume-Y.volume) <= 2*eta
            close(abs(X.spectrum[0]-Y.spectrum[0]), 2*eta)
            close(metric(X, Y)/2, sqrt(3*eta/(8*pi)))

    # Test the algebra of the shifted occupancy detector on periodic
    # strings with a perturbed model interval and isolated changed voxels.
    n, span, shift = 80, 32, 6
    model = set(range(span))
    def gap(i, S):
        return min(min((i-j) % n, (j-i) % n) for j in S)

    d0 = [gap(i, model) for i in range(n)]
    d1 = [gap(i, set(range(n))-model) for i in range(n)]
    count = 0
    for i, j in combinations_with_replacement(range(n), 2):
        occupied = model ^ {i, j}
        J = [int(sum((t+u) % n in occupied for u in (-1, 0, 1)) >= 2)
             for t in range(n)]
        if any((d0[t] > 1 and J[t]) or (d1[t] > 1 and not J[t]) for t in range(n)):
            continue
        factors = [(1-J[t])*(1-J[(t+shift) % n]-J[t-shift]) for t in occupied]
        assert min(factors) >= 0
        h = max(d0[t] for t in occupied)
        assert h >= shift-1 if sum(factors) else h <= shift+1
        count += 1
    return count


if __name__ == "__main__":
    assert __debug__, "Run without Python optimization"
    print("GF(2) induced shell inclusion ranks checked", check_shells())
    algebra, ratios, extrema = check_distances()
    print("Quadrant pairs tested against all 168 GF(2) inverses", algebra)
    print("Distinct-parameter pairs tested numerically", ratios)
    print("Largest three observation ratios", *(f"{x:.11g}" for x in extrema))
    print("Contact cases by minimizing branch", check_geometry())
    print("Shifted patch tests on eligible periodic strings", check_measurements())
    print("PASS. Finite algebra and geometric checks only.")
