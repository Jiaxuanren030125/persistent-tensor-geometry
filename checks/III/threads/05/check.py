"""Exact checks for Homogeneity.tex. Run python -B check.py from this directory.

Only the standard library is used. The path search covers finite grids. The
proof for all real paths and all common summands is in the manuscript.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import lcm, prod
from pathlib import Path


if not __debug__:
    raise RuntimeError("Run without -O. The checks use assert.")


VECTORS = ((1, 0, 0), (0, 1, 0), (0, 0, 1),
           (1, 1, 0), (1, 0, 1), (0, 1, 1))
PLANE = 2**22
THICK = 2**14 * 2
DIMS = {"0": 0, "U": 1, "W": 2, "V": 3}


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def apply(mat, vec):
    return tuple(dot(row, vec) for row in mat)


def scalar_scan(prime):
    accepted = 0
    for a in product(range(prime), repeat=9):
        mat = (a[:3], a[3:6], a[6:])
        if all(dot(v, apply(mat, v)) % prime == 0 for v in VECTORS):
            accepted += 1
            assert det3(mat) % prime == 0
    assert accepted == prime**3
    return dict(tested=prime**9, accepted=accepted, invertible=0)


def identity(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def inverse(rows):
    """Rational elimination. A signed unit determinant works over all fields."""
    n = len(rows)
    a = [list(map(Q, row + e)) for row, e in zip(rows, identity(n))]
    det = Q(1)
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        if i != j:
            a[i], a[j] = a[j], a[i]
            det *= -1
        d = a[i][i]
        det *= d
        a[i] = [x / d for x in a[i]]
        for j in range(n):
            if i != j:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    assert abs(det) == 1
    assert all(x.denominator == 1 for row in a for x in row)
    return int(det), [tuple(map(int, row[n:])) for row in a]


def block(n):
    assert n in (2, 3)
    b = [(0, 1)] if n == 2 else [(0, 1), (1, 2)]
    c = [(1, 0)] if n == 2 else [(2, 0), (1, 2)]
    f = [[0]*(3*n) for _ in range(3*n)]
    for i, j, coords in [(0, 1, [(t, t) for t in range(n)]), (0, 2, b), (1, 2, c)]:
        for r, s in coords:
            f[n*i+r][n*j+s] = 1
            f[n*j+r][n*i+s] = -1
    f = list(map(tuple, f))
    determinant, g = inverse(f)
    for v in identity(3*n):
        assert apply(g, apply(f, v)) == v == apply(f, apply(g, v))
    return determinant, f, g


def project(v, i):
    """Retraction onto U_i in each of the n copies."""
    n = len(v) // 3
    line = VECTORS[i]
    j = line.index(1)
    return tuple(c*v[j*n+r] for c in line for r in range(n))


def contains(label, v):
    if label == "0":
        return not any(v)
    if label == "V":
        return True
    i = int(label[1])
    if label[0] == "U":
        return project(v, i) == v
    n = len(v) // 3
    return all(dot(VECTORS[i], v[j::n]) == 0 for j in range(n))


@cache
def basis(label, n):
    if label == "0":
        return ()
    if label == "V":
        return tuple(identity(3*n))
    i = int(label[1])
    # Each projection and its complement restrict to a unimodular choice of basis.
    vecs = []
    for e in identity(3*n):
        if label[0] == "U":
            v = project(e, i)
        else:
            j = VECTORS[i].index(1)
            v = list(e)
            for r in range(n):
                v[j*n+r] -= dot(VECTORS[i], e[r::n])
            v = tuple(v)
        if any(v):
            assert contains(label, v)
            vecs.append(v)
    assert len(vecs) == DIMS[label[0]]*n
    return tuple(vecs)


def plane(side, point):
    x, y = point
    if side == 0:  # M
        if max(x, y) >= 12*PLANE+1:
            return "0"
        x, y = x+1, y+1
    elif max(x, y) >= 12*PLANE:
        return "0"
    active = [i for i in range(6) if i*PLANE <= x and (5-i)*PLANE <= y]
    if not active:
        return "0"
    i = active[0]
    if len(active) > 1 or min(x-i*PLANE, y-(5-i)*PLANE) >= 2:
        return "V"
    return ("U" if side == 0 else "W") + str(i)


def thick(side, point):
    x, y, u = point
    i, j = x // THICK, y // THICK
    if min(i, j) < 0 or max(i, j) > 5 or i+j < 5:
        return "0"
    if i+j == 5:
        width = [2, 1][side]
        return (["U", "W"][side] + str(i)) if -width <= u < width else "0"
    return "V" if -2-side <= u < side else "0"


def refine(cuts):
    vals = sorted({a-j for a in cuts for j in (0, 1, 2)})
    return [vals[0]-1] + vals  # also sample the two infinite cells


def collect(model):
    """Find every cell, cover and return signature on the comparison refinement."""
    if model is plane:
        axis = refine({i*PLANE+j for i in range(6) for j in (-1, 0, 1, 2)}
                      | {12*PLANE, 12*PLANE+1})
        axes = (axis, axis)
    else:
        axis = refine({i*THICK for i in range(7)})
        axes = (axis, axis, refine(range(-3, 3)))
    signatures, arrows = Counter(), Counter()
    labels = {}
    masses = [0, 0]
    for idx in product(*(range(len(a)) for a in axes)):
        p = tuple(a[i] for i, a in zip(idx, axes))
        vol = prod(a[i+1]-a[i] if i+1 < len(a) else 0 for i, a in zip(idx, axes))
        for side in range(2):
            sig = tuple(model((side+j) % 2, tuple(x+j for x in p)) for j in range(3))
            labels[idx, side] = sig
            signatures[side, sig] += 1
            if DIMS[sig[0][0]]:
                assert vol and all(i != 0 for i in idx)
            masses[side] += vol*DIMS[sig[0][0]]
            for k, i in enumerate(idx):
                if i:
                    smaller = idx[:k] + (i-1,) + idx[k+1:]
                    prev = labels[smaller, side]
                    arrows[side, prev[:2], sig[:2]] += 1
    return signatures, arrows, masses


def verify_maps(signatures, arrows, n, f, g):
    """Check at the level of integral basis vectors, including both zero cases."""
    zero = (0,)*(3*n)

    def move(src, dst, v):
        if src == "0" or dst == "0":
            return zero
        assert contains(dst, v)
        return v

    def compare(side, src, dst, v):
        if src == "0" or dst == "0":
            return zero
        y = apply([f, g][side], v)
        if side == 1 and dst[0] == "U":  # in the thick example only
            y = project(y, int(dst[1]))
        assert contains(dst, y)
        return y

    for side, (src, mid, dst) in signatures:
        for v in basis(src, n):
            w = compare(side, src, mid, v)
            assert compare(1-side, mid, dst, w) == move(src, dst, v)
    for side, (a, b), (c, d) in arrows:
        for v in basis(a, n):
            assert move(b, d, compare(side, a, b, v)) == compare(side, c, d, move(a, c, v))
    return dict(return_cells=sum(signatures.values()), directed_covers=sum(arrows.values()),
                distinct_return_signatures=len(signatures), distinct_cover_signatures=len(arrows))


def line(z):
    values = sorted(max(i*PLANE-z, (5-i)*PLANE) for i in range(6))
    a = values[0]
    return a, min(a+2, values[1]), min(12*PLANE-z, 12*PLANE)


def diagonal_masses():
    # The affine pieces of all endpoint functions have slopes 0 or -1.
    # Include switch points and clipping thresholds, then integrate exactly.
    events = {k*PLANE+j for k in range(-13, 14) for j in (-32, -2, -1, 0, 1, 2, 32)}

    def values(z):
        a, c, b = line(z)
        return [max(0, b+2-a)+2*max(0, b+2-c),
                2*max(0, b-a)+max(0, b-c)]

    mass = [Q(0), Q(0)]
    tails = joins = 0
    cuts = sorted(events)
    for x, y in zip(cuts, cuts[1:]):
        mid = Q(x+y, 2)
        a, c, b = line(mid)
        for side, (u, v, w) in enumerate(zip(values(x), values(mid), values(y))):
            assert u+w == 2*v
            mass[side] += v*(y-x)
        if -2 < b-a < 32:
            tails += y-x
        elif b-a >= 32 and c-a < 2:
            joins += y-x
    assert tails == 68 and joins <= 60
    return mass, dict(short_lines=tails, close_births=joins)


def checked_points():
    # Test the extreme offsets of the parameter boxes at a positive delay.
    count = 0
    for s, r, t, h in product((PLANE//4, PLANE//2), (Q(1, 8), Q(3, 8)),
                              (0, Q(1, 4)), (Q(1, 1000), Q(124, 1000))):
        pts = [(i*PLANE+s+r+t, (5-i)*PLANE+r+t) for i in range(6)]
        pts.append((8*PLANE+s+r+t, 8*PLANE+r+t))
        for i, p in enumerate(pts):
            a, c, b = line(p[0]-p[1])
            assert c-a == 2 and b-a >= 32
            assert all(x <= y for x, y in zip(p, pts[-1]))
            for side, rad, sign in product((0, 1), (t, t+h), (-1, 1)):
                label = plane(side, tuple(x+sign*rad for x in p))
                assert label == ("V" if i == 6 else "UW"[side] + str(i))
                count += 1
    return count


def path_checks():
    """Exhaustive DP on finite birth grids for the three short-path rows.

    h=1/m, time jh. Birth and death mesh 1/d with d=lcm(8,2m).
    For fixed duration the smallest admissible death at every internal
    node is the lower envelope max(b-v, b+1-(tau-v)), itself feasible.
    On the source band all such deaths are above the test window.
    Minimize the path charge minus T/4 in units of 1/(16*d*d).
    """
    paths = transitions = 0
    min_slack = None
    for m in (9, 10, 12, 16, 20, 24, 32):
        d = lcm(8, 2*m)
        h = d//m
        b = 32*d
        for steps in range(m, 2*m):
            for start, end in ((0, -d), (0, d), (2*d, d)):
                # First endpoint gets half the edge weight.
                dp = {start: 8*h*(b-start)}
                for j in range(1, steps):
                    v = j*h
                    left = (steps-j)*h
                    death = max(b-v, b+d-left)
                    new = {}
                    for old, val in dp.items():
                        for x in range(max(old-h, end-left), min(old+h, end+left)+1):
                            transitions += 1
                            overlap = max(0, min(x+h, 3*d//8)-max(x, d//8))
                            cost = val + 16*h*(death-x) - d*overlap
                            if x not in new or cost < new[x]:
                                new[x] = cost
                    dp = new
                best = min(dp.values()) + 8*h*(b+d-end)
                target = 8*d*(2*b+d-start-end) - (d*d//4 if (start, end) == (0, d) else 0)
                slack = Q(best-target, 16*d*d)
                assert slack >= 0
                min_slack = slack if min_slack is None else min(slack, min_slack)
                paths += 1
    return dict(endpoint_duration_cases=paths, transitions=transitions,
                minimum_slack_even_without_roundoff=str(min_slack))


def main():
    result = {"one_copy": {str(p): scalar_scan(p) for p in (2, 3)}}
    matrices = {n: block(n) for n in (2, 3)}
    result["integer_determinants"] = {str(n): matrices[n][0] for n in matrices}
    for model in (plane, thick):
        ret, arr, mass = collect(model)
        row = {"mass_M": mass[0], "mass_N": mass[1], "average": str(Q(sum(mass), 2))}
        for n, (_, f, g) in matrices.items():
            row[str(n)+"_copies"] = verify_maps(ret, arr, n, f, g)
        if model is plane:
            second, regions = diagonal_masses()
            by_area = [387*PLANE**2 + 48*PLANE + 44,
                       387*PLANE**2 - 48*PLANE + 24]
            assert second == mass == by_area
            assert Q(sum(mass), 2) == 387*PLANE**2 + 34
            row.update(regions)
            row["test_endpoint_checks"] = checked_points()
            error = 102*68 + 6*60
            gap = PLANE//256-error
            assert error == 7296 and gap == 9088
            row.update(proved_error_bound=error, proved_gap_at_least=gap,
                       single_copy_lower=str(Q(sum(mass), 2)+gap))
        else:
            assert sum(mass) == 2*159*THICK**2
            ratio = (159+Q(1, 16))*(1-Q(1, 4096))
            assert ratio > 159+Q(1, 64)
            row["uniform_coefficient_after_Bernoulli"] = str(ratio)
        result[model.__name__] = row
    result["discounted_path_dp"] = path_checks()
    return result


if __name__ == "__main__":
    summary = main()
    expected = Path(__file__).with_name("checks.json")
    if expected.is_file():
        assert json.loads(expected.read_text(encoding="utf-8")) == summary
    print(json.dumps(summary, indent=2, sort_keys=True))
