"""Finite regression tests for Bands.tex. Python 3.10+, standard library.
The checks do not formalize the general statements or implement the fast sweep.
Run with python verify.py and assertions enabled.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import inf


def le(x, y):
    return y is None or (x is not None and x[0] <= y[0] and x[1] <= y[1])


def shift(x, h):
    return (x[0] + h, x[1] + h)


def project(p, lower, upper):
    x, y = p
    return (max(x, y - upper) if upper is not None else x,
            max(y, x + lower) if lower is not None else y)


def floor_to_band(p, lower, upper):
    x, y = p
    return (min(x, y - lower) if lower is not None else x,
            min(y, x + upper) if upper is not None else y)


def check_projections():
    points = list(product(range(-2, 3), repeat=2))
    count = 0
    for l, u in product([None, -2, -1, 0, 1, 2], repeat=2):
        if l is not None and u is not None and l > u:
            continue
        for p, q in product(points, repeat=2):
            a, b = project(p, l, u), project(q, l, u)
            assert le(a, q) == le(p, floor_to_band(q, l, u))
            assert project(shift(p, 1), l, u) == shift(a, 1)
            if p[0] < q[0] and p[1] > q[1]:
                w = p[1] - q[0]
                inside = (l is None or l < w) and (u is None or u > w)
                assert inside == (not le(a, b) and not le(b, a))
            count += 1
    return count


def check_restrictions():
    # The 3 x 3 grid uses half-open unit cells. Scaled cell minima project to
    # the least possible grade in a band. Comparable cell minima stay ordered.
    points = list(product(range(3), repeat=2))

    def connected(s):
        if not s:
            return True
        seen = {next(iter(s))}
        while True:
            add = {p for p in s-seen if any(le(p, q) or le(q, p) for q in seen)}
            if not add:
                return seen == s
            seen.update(add)

    boxes = {(p,q): {v for v in points if le(p,v) and le(v,q)}
             for p,q in product(points, repeat=2)}
    intervals = []
    for m in range(1, 1 << 9):
        s = {p for i,p in enumerate(points) if m >> i & 1}
        if connected(s) and all(boxes[p,q] <= s for p,q in product(s, repeat=2)):
            intervals.append(s)
    count = 0
    for a,b in ((1,1), (1,2), (2,1)):
        for l,u in combinations_with_replacement(range(-6,7), 2):
            cells = set()
            for i,j in points:
                x,y = project((a*i,b*j), l, u)
                if x < a*(i+1) and y < b*(j+1):
                    cells.add((i,j))
            for s in intervals:
                assert connected(s & cells)
                count += 1
    return len(intervals), count


def check_updates():
    # Columns are bit masks. Updating R by column j += i changes row i of U.
    def add(r,u,i,j):
        r[j] ^= r[i]
        for k,c in enumerate(u):
            if c >> j & 1:
                u[k] ^= 1 << i

    def reduce(r,u):
        pivots = {}
        steps = 0
        for j in range(3):
            while r[j] and r[j].bit_length() in pivots:
                add(r,u,pivots[r[j].bit_length()],j)
                steps += 1
            if r[j]:
                pivots[r[j].bit_length()] = j
        return pivots, steps

    def rows(p,j):
        return [c ^ ((3 << j) if ((c >> j) & 3) in (1,2) else 0) for c in p]

    def columns(p,j):
        p[j],p[j+1] = p[j+1],p[j]

    count = 0
    for p in product(range(8), repeat=3):
        r0,u0 = list(p), [1,2,4]
        reduce(r0,u0)
        for side,j in product((0,1), repeat=2):
            q,r,u = list(p), r0[:], u0[:]
            if side == 0:
                q,r = rows(q,j), rows(r,j)
            else:
                if u[j+1] >> j & 1:
                    add(r,u,j,j+1)
                columns(q,j)
                columns(r,j)
                columns(u,j)
                u = rows(u,j)
            pivots,steps = reduce(r,u)
            assert steps <= 1 and pivots == reduce(q[:], [1,2,4])[0]
            for k,c in enumerate(u):
                assert c.bit_length() == k+1
                v = 0
                for i in range(3):
                    if c >> i & 1:
                        v ^= r[i]
                assert v == q[k]
            count += 1
    return count


def active(bar, p):
    g, z = bar
    return le(g, p) and not le(z, p)


@cache
def crossing(i, j, h):
    """Compute a possible nonzero crossing independently by naturality.

    A natural map from a cyclic interval over F2 is determined by its value
    at the birth. If nonzero it is one on the entire shifted intersection.
    Check that map on a grid cut at every change of either support.
    """
    axes = []
    for a in (0, 1):
        axes.append({p[a] for p in i if p is not None} |
                    {p[a] - h for p in j if p is not None})
    cells = [(p, active(i, p), active(j, shift(p, h))) for p in product(*axes)]
    if not any(x and y for _, x, y in cells):
        return False
    for p, x, y in cells:
        for q, z, w in cells:
            if le(p, q) and (x and z and w) != (x and y and w):
                return False
    return True


def subsets(mask):
    a = mask
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & mask


def choices(source, target, h):
    masks = [sum(1 << j for j, b in enumerate(target) if crossing(a, b, h))
             for a in source]
    return list(product(*(list(subsets(m)) for m in masks)))


def return_conditions(bars, h):
    # Each composite is determined on the birth of each source summand.
    return [sum(1 << k for k, j in enumerate(bars) if active(j, shift(i[0], 2*h)))
            for i in bars]


def composite_ok(f, g, masks):
    for i, column in enumerate(f):
        value = 0
        for j, other in enumerate(g):
            if column >> j & 1:
                value ^= other
        if (value ^ (1 << i)) & masks[i]:
            return False
    return True


def interleaved(x, y, h):
    xmask, ymask = return_conditions(x, h), return_conditions(y, h)
    fs, gs = choices(x, y, h), choices(y, x, h)
    return any(composite_ok(f, g, xmask) and composite_ok(g, f, ymask)
               for f in fs for g in gs)


def distance(p, q):
    if p is None or q is None:
        return 0 if p == q else inf
    return max(abs(p[0]-q[0]), abs(p[1]-q[1]))


def erase(i):
    r = distance(*i)
    return inf if r == inf else F(r, 2)


def bottleneck(x, y):
    # Direct enumeration of partial matchings, including deletion of both.
    if not x:
        return max(map(erase, y), default=0)
    score = max(erase(x[0]), bottleneck(x[1:], y))
    for k, bar in enumerate(y):
        price = max(distance(x[0][a], bar[a]) for a in range(2))
        if price < score:
            score = min(score, max(price, bottleneck(x[1:], y[:k] + y[k+1:])))
    return score


def check_isometry():
    grades = [(0, 0), (0, 4), (2, 2), (4, 0), (4, 4)]
    bars = [(g, z) for g, z in product(grades, grades + [None]) if g != z and le(g, z)]
    sums = [()]
    for k in (1, 2):
        for x in combinations_with_replacement(bars, k):
            if all(le(a[i], b[i]) or le(b[i], a[i])
                   for a, b in combinations(x, 2) for i in (0, 1)):
                sums.append(x)
    count = 0
    for x, y in combinations_with_replacement(sums, 2):
        score = bottleneck(x, y)
        for h in range(5):
            assert (score <= h) == interleaved(x, y, h), (x, y, h, score)
            count += 1
    return len(sums), count


def check_cut_costs():
    """Exact small examples. Each cut label is (-u,u)+H(1,1).

    In either reciprocal chart the cut order is fixed. Within one band,
    enumerate all affine branches of deletion and pairing costs, including
    inactive branches. The maximum of a continuous selector occurs among
    the resulting intersections and endpoints. No numerical sampling.
    """
    points = [(0,0), (1,0), (3,0), (3,1)]
    def band_value(t, swap, lo, hi, H):
        a, b = (1, t) if swap else (t, 1)
        def cut(u):
            return None if u is None else (a+b)*u + (b-a)*H
        return [project((a*x, b*y), cut(lo), cut(hi)) for x, y in points]

    def affine(x0, x1):
        return (x0, x1-x0)

    def roots(lines):
        return {F(b-d, c-a) for (b,a), (d,c) in combinations(set(lines), 2)
                if a != c and 0 < F(b-d, c-a) < 1}

    def maximum(mesh, H):
        score = F(0)
        for swap in (False, True):
            for lo, hi in zip([None] + mesh, mesh + [None]):
                def positions(t):
                    return band_value(t, swap, lo, hi, H)
                pieces = {F(0), F(1)}
                for x, y in points:
                    for u in (lo, hi):
                        if u is None:
                            continue
                        def branch_gap(t):
                            a, b = (1,t) if swap else (t,1)
                            return b*y-a*x-((a+b)*u+(b-a)*H)
                        pieces.update(roots([(0,0), affine(branch_gap(0), branch_gap(1))]))
                samples = set(pieces)
                ordered = sorted(pieces)
                for l, r in zip(ordered, ordered[1:]):
                    pl, pr = positions(l), positions(r)
                    lines = [(0,0)]
                    for i, j in combinations(range(4), 2):
                        div = 2 if i < 2 <= j else 1
                        for a, sign in product((0,1), (1,-1)):
                            v = sign*F(pl[i][a]-pl[j][a], div)
                            w = sign*F(pr[i][a]-pr[j][a], div)
                            lines.append(affine(v, w))
                    samples.update(l + (r-l)*s for s in roots(lines))
                for t in samples:
                    p, q, z, w = positions(t)
                    score = max(score, bottleneck(((p,z), (q,w)), ((p,w), (q,z))))
        return score

    mesh = [F(i, 16) for i in range(-48,49)]
    raw, fine, moved = maximum([], 0), maximum(mesh, 0), maximum(mesh, 24)
    assert (raw, fine, moved) == (1, F(17,63), F(7,9))
    return tuple(map(str, (raw, fine, moved)))


def check_marker():
    """Three-by-three instance, F2. Bit masks encode columns."""
    a, b = (6,5,7), (5,6,7)
    def apply(matrix, vector):
        result = 0
        for i, col in enumerate(matrix):
            if vector >> i & 1:
                result ^= col
        return result
    assert all(apply(a, apply(b, v)) == apply(b, apply(a, v)) == v for v in range(8))
    arrows = [(3*side+i, 3*(1-side)+j) for side, mat in enumerate((a,b))
              for i, j in product(range(3), repeat=2) if mat[i] >> j & 1]
    d = [[0 if i == j else 1 if (i,j) in arrows else 3 for j in range(6)]
         for i in range(6)]
    for k,i,j in product(range(6), repeat=3):
        d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    corners = [[(0,0)] + [(4*(i+1)+d[i][j], -4*(i+1)+d[i][j]) for i in range(6)]
               for j in range(6)]
    def included(i, j, h):
        return all(any(le(q, shift(p, h)) for q in corners[j]) for p in corners[i])
    for i, j, h in product(range(6), range(6), range(4)):
        assert included(i, j, h) == (d[i][j] <= h)
    cost = min(max(max(d[i][j], d[j][i]) for i,j in enumerate(perm))
               for perm in permutations((3,4,5)))
    assert cost == 3
    endos = [m for m in product(range(8), repeat=3)
             if all(apply(m,v) in (0,v) for v in (1,2,4,7))]
    assert endos == [(0,0,0), (1,2,4)]
    return cost, len(endos)


def check_sharp():
    # Multiply all coordinates of the component-rule example by 12.
    a, b, c = (0,0), (12,0), (-3,72)
    z, w, rel = (18,24), (18,16), (12,72)
    left, right, top, side = (-12,12), (6,-12), (30,28), (48,4)
    grades = (a,b,c,z,w,rel,left,right,top,side)

    def y(p):
        return ((le(left,p) or le(right,p)) and
                not (le(top,p) or le(side,p)))

    def grid(h):
        cuts = [sorted({g[k]-j*h for g in grades for j in (0,1,2)})
                for k in (0,1)]
        sample = list(product(*cuts))
        x,r = [sorted(set(s) | {v+h for v in s}) for s in cuts]
        edges = [((i,j),(k,j)) for i,k in zip(x,x[1:]) for j in r]
        edges += [((i,j),(i,k)) for j,k in zip(r,r[1:]) for i in x]
        return sample, list(product(x,r)), edges

    def transport(p, v):
        # An active generator maps by its label in the quotient fibre at p.
        if v & 4 and le(rel,p):
            v ^= 7
        return v & ((1 if active((a,z),p) else 0) |
                    (2 if active((b,w),p) else 0) |
                    (4 if le(c,p) and not le(rel,p) else 0))

    def alpha(p,v):
        return int(y(shift(p,12)) and (v & 3) in (1,2))

    def beta(p):
        return 0 if not y(p) else 1 if p[0] < 6 else 2 if p[1] < 4 else 0

    sample, full, edges = grid(12)
    for p in full:
        assert transport(shift(p,12),beta(p)) == beta(p)
    for p,q in edges:
        for generator in (1,2,4):
            v = transport(p,generator)
            assert alpha(q,transport(q,v)) == (alpha(p,v) if y(shift(q,12)) else 0)
        assert transport(shift(q,12),beta(p)) == (beta(q) if y(p) else 0)
    for p in sample:
        for generator in (1,2,4):
            v = transport(p,generator)
            assert alpha(p,v)*beta(shift(p,12)) == transport(shift(p,24),v)
        assert alpha(shift(p,12),beta(p)) == int(y(p) and y(shift(p,24)))

    def thin_cost_test(bar, h):
        # Independent naturality constraints. Vertices outside the overlap
        # are zero. Propagate equalities, then use one on all remaining sites.
        sample, full, edges = grid(h)
        x = lambda p: active(bar,p)
        def possible(src,dst):
            alive = {p for p in full if src(p) and dst(shift(p,h))}
            pairs = [(p,q) for p,q in edges if src(p) and dst(shift(q,h))]
            while True:
                old = len(alive)
                for p,q in pairs:
                    if p not in alive or q not in alive:
                        alive.discard(p)
                        alive.discard(q)
                if len(alive) == old:
                    return alive
        f,g = possible(x,y), possible(y,x)
        for p in sample:
            if x(p) and x(shift(p,2*h)) and (p not in f or shift(p,h) not in g):
                return False
            if y(p) and y(shift(p,2*h)) and (p not in g or shift(p,h) not in f):
                return False
        return True

    # Critical delays are half-integral on this grid. Test the last open
    # gap below 20 and the boundary, including the two deletion alternatives.
    assert not thin_cost_test((a,z), F(79,4))
    assert not thin_cost_test((b,w), F(79,4))
    assert y(shift(left,40)) and not y(shift(left,42))
    assert thin_cost_test((a,z),20) and erase((b,w)) <= 20
    return len(sample),len(edges),str(F(20,12))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print("Projection and order tests", check_projections())
    print("Interval supports and band restriction tests", check_restrictions())
    print("F2 matrix transposition updates", check_updates())
    print("Hook lists and F2 interleaving decisions", check_isometry())
    print("Marker example lower cost and scalar endomorphisms", check_marker())
    print("Component example return cells, edges and lower-band cost", check_sharp())
    print("Exact crossed costs without cuts, with mesh, translated mesh", check_cut_costs())
