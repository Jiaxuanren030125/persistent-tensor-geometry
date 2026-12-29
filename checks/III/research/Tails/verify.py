"""Finite exact audits for Tails.tex. No external dependencies or general proofs."""

from fractions import Fraction as Q
from itertools import product
from math import ceil, floor


def check_windows():
    # One period of arbitrarily repeated bars. Tails are tested analytically in the paper.
    n = 0
    for mesh, period, length in product((1, 2, 3), (8, 10), (Q(7, 2), 4, 5)):
        if period * mesh <= length + mesh:
            continue
        for closed_birth in (True, False):
            critical = length if closed_birth else length - mesh
            for gap in (critical - Q(1, 4), critical, critical + Q(1, 4)):
                points = (Q(j * mesh) for j in range(period))
                survives = any(
                    (0 <= p and p + gap < length) if closed_birth else
                    (0 < p and p + gap <= length) for p in points
                )
                expected = gap < critical if closed_birth else gap <= critical
                assert survives == expected
                n += 1
    for j in range(1, 51):
        assert 4*j-Q(1, 2*j) < 4*j < 4*j+1 < 4*j+1+Q(1, 2*j)
        assert (4*j+1+Q(1, 2*j))-(4*j-Q(1, 2*j)) == 1+Q(1, j)
    return n


def check_lattice_information():
    cases = 0
    for n, j in product(range(1, 8), range(1, 14)):
        # Translate the first active lattice point to 0 and set mesh to 1.
        eps = Q(1, j+1)
        short, long, middle = (0, n-1+eps), (-1+eps, n), (0, n)
        def rank(bar, x, y):
            return int(bar[0] <= x <= y < bar[1])
        for p in range(-2, n+1):
            for q in range(p+1, n+3):
                assert rank(short, p, q) == rank(long, p, q)
                for r in (q-eps, q, q+eps):
                    assert rank(middle, p, r) == rank(long, p, r)
                cases += 1
    return cases


def check_faces():
    # Coordinatewise inequalities, including exact and off-lattice cap positions.
    n = 0
    for radius, x, y in product((Q(3), Q(10, 3), Q(7, 2)), range(-10, 26), range(-10, 26)):
        point = (Q(x, 4), Q(y, 4))
        z = tuple(min(radius, p + Q(5, 4)) for p in point)
        q = tuple(ceil(p) for p in point)
        w = tuple(min(floor(radius), u) for u in q)
        assert all(m <= target for m, target in zip(w, z))
        for before, after in zip(w, q):
            assert before == after or before >= floor(radius)
        for h in (Q(1, 8), Q(1, 4), Q(1, 2)):
            # Compatibility of the two clamping steps in the uniform kernel proof.
            for p, target in zip(point, z):
                midway = min(radius, p+2*h)
                assert min(radius, midway+Q(5, 4)-2*h) == target
        n += 1
    return n


def diagrams(n, u, v, intercept):
    """Restrict to (intercept+u*t, v*t). Return ordinary interval endpoints."""
    length = 2*(n+1)
    ratio = (length + 1)**2

    def insert(bars, x0, x1, y0, y1):
        lo = max((x0-intercept)/u, Q(y0)/v)
        hi = Q(y1)/v
        if x1 is not None:
            hi = min(hi, (x1-intercept)/u)
        if lo < hi:
            bars.append((lo, hi))

    left, right = [], []
    for i in range(1, n):
        insert(right, 0, None, 1, 2*i+1)
    for i in range(1, n+1):
        insert(right, 0, None, 2*i-1, length-1)
    for i in range(1, n-1):
        insert(left, 0, None, 2, 2*i+2)
    for i in range(1, n):
        insert(left, 0, None, 2*i, length-2)

    x, width = 0, 1
    fragments = []
    while x < intercept+length*u/v:
        assert length*x < width
        insert(fragments, x, x+width, 0, length)
        x += (length+1)*width
        width *= ratio
    kept = [(a,b) for a,b in fragments if b-a > 2]
    assert len(kept) <= 1
    for start, end in kept:
        assert start <= max(0, -intercept/u) + 1 or end == length/v
    left.extend(fragments)
    return left, right


def bottleneck_at_most(left, right, r):
    # Independent complete bipartite assignment search, with a private diagonal
    # vertex opposite each bar and edges between all dummy vertices.
    n, m = len(left), len(right)
    edges = []
    for i, (a, b) in enumerate(left):
        row = [j for j, (c, d) in enumerate(right) if max(abs(a-c), abs(b-d)) <= r]
        if b-a <= 2*r:
            row.append(m+i)
        edges.append(row)
    for j, (c, d) in enumerate(right):
        edges.append(([j] if d-c <= 2*r else []) + list(range(m, m+n)))
    mate = {}

    def augment(i, seen):
        for j in edges[i]:
            if j not in seen:
                seen.add(j)
                if j not in mate or augment(mate[j], seen):
                    mate[j] = i
                    return True
        return False

    return all(augment(i, set()) for i in range(m+n))


def check_gap_ranks():
    # The long rectangles admit the extra class throughout a complete test window.
    cases = 0
    for n in range(2, 20):
        length = 2*(n+1)
        fixed = [(2, 2*i+2) for i in range(1, n-1)]
        fixed += [(2*i, length-2) for i in range(1, n)]
        for m in range(1, n):
            ranks = []
            for k in range(-1, 2*length+1):
                y = Q(k, 2)
                active = sum(a <= y and y+2*m < b for a,b in fixed)
                assert active == (n-1-m if 2 <= y < length-2-2*m else 0)
                ranks.append(active+int(0 <= y and y+2*m < length))
            assert max(ranks) == n-m
            assert m+max(ranks)+1 == n+1
            cases += 1
    return cases


def check_thresholds():
    # Rational separations needed by the strict rank jump argument, including M=1.
    cases = 0
    for m, e, b, extra in product(range(1, 20), (Q(1, 10), Q(1), Q(7, 2)),
                                  (Q(1, 7), Q(1), Q(10)), (Q(1, 50), Q(1), Q(8))):
        a = b+2*(m+1)*e+extra
        eta = extra/(4*m+8)
        s = [2*eta+i*(2*e+3*eta) for i in range(m)]
        t = a-2*e-b-2*eta
        assert s[0] > eta
        assert s[-1] + 4*eta < a-b-4*e
        assert all(x+eta+e < y-eta-e for x,y in zip(s, s[1:]+[t]))
        assert a-2*e-(t+eta) > b
        cases += 1
    return cases


def check_lines():
    cases = fragile = 0
    for n in (1, 2, 3, 5, 8):
        length = 2*(n+1)
        ratio = (length+1)**2
        scales = [(Q(1), Q(j, 2)) for j in (2, 3, 6, 11)]
        for j, time in product(range(4), (Q(1, 4), Q(1), Q(2), Q(5, 2), Q(3), Q(length+1))):
            speed = Q(ratio**j)/time
            if speed >= 1:
                scales.append((speed, Q(1)))
        starts = [(length+1)*sum(ratio**i for i in range(j)) for j in range(4)]
        cuts = starts + [start+ratio**i for i, start in enumerate(starts)]
        heights = (Q(-1, 4), Q(0), Q(1, 3), Q(2), Q(n+1), Q(length)-Q(1, 5), Q(length))
        for (u, v), cut, height in product(scales, cuts, heights):
            intercept = cut-u*height/v
            left, right = diagrams(n, u, v, intercept)
            assert bottleneck_at_most(left, right, Q(1)), (n, u, v, intercept, left, right)
            if v == 1 and cut == starts[2] and height == 0:
                fragile += not bottleneck_at_most(left, right, Q(99, 100))
            cases += 1
    assert fragile > 0
    return cases, fragile


def check_corners():
    # Minimal active lattice grades in the three-dimensional staircase.
    nsites = 0
    for n in range(2, 24):
        active = {(x, y) for x, y in product(range(n+1), repeat=2)
                  if any(x >= j and y >= n-j for j in range(1, n))}
        minimal = {(x, y) for x, y in active
                   if (x-1, y) not in active and (x, y-1) not in active}
        assert minimal == {(j, n-j) for j in range(1, n)}
        nsites += len(minimal)
    return nsites


def check_torus():
    # gamma at a rational point of the unit circle, with the four phase shifts.
    # The cosine variables are independently extremized at +/-1.
    cases = 0
    for t in set(Q(j, k) for j in range(-16, 17) for k in range(1, 10)):
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        gamma = [(1+c)*c*c/2 for c in (x, y, -x, -y)]
        assert sum(gamma) == 1
        j = gamma.index(max(gamma))
        beta = [g**4 for g in gamma]
        assert 8*(sum(beta)-beta[j]) <= 1-beta[j]
        for signs in product((-1, 1), repeat=4):
            for coords in ((1, 2, 3, 4), (4, 3, 2, 1)):
                anchors = [a-Q(b, 4) for a, b in zip(coords, signs)]
                f = 7+sum(b*(a-7) for a, b in zip(anchors, beta))
                assert f >= anchors[j]
                cases += 1
    def det(p, q):
        return p[0]*q[1]-p[1]*q[0]
    for m in range(2, 102):
        a, b, c, d = (1, 0), (0, 1), (1, 1), (1, m)
        assert Q(det(a, d)*det(b, c), det(a, c)*det(b, d)) == m
    return cases


if __name__ == "__main__":
    print("window endpoint tests", check_windows())
    print("lattice indistinguishability tests", check_lattice_information())
    print("two-coordinate cap tests", check_faces())
    print("positive gap equality tests", check_gap_ranks())
    print("strict threshold choices", check_thresholds())
    print("rational slices and selected failures below one", check_lines())
    print("minimal staircase sites", check_corners())
    print("Fourier weight and perturbation bounds", check_torus())
    print("PASS finite audits only")
