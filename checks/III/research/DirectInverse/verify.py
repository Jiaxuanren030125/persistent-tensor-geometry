"""Exact finite diagnostics for DirectInverse.tex. Python 3.10+ standard library."""
from collections import Counter
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import combinations, pairwise, permutations, product
import json

stats = Counter()


def beta(bars):
    return sum((2 if label == "arrow" else 1) * n for (label, _, _), n in bars.items())


def restrict(bars, cells, t):
    """Concatenate the open-ended intervals surviving a common symmetric trim."""
    coords = {x for _, a, b in bars for x in (a, b)}
    change = {x: sum(max(0, min(x, b - t) - (a + t)) for a, b in cells)
              for x in coords}
    result = Counter()
    for (label, a, b), n in bars.items():
        if change[a] < change[b]:
            result[label, change[a], change[b]] += n
    assert beta(result) <= beta(bars)
    return result


def events(bars, cells, half):
    # All cell loss times strictly before the shortest plateau vanishes.
    cuts = {x for _, a, b in bars for x in (a, b)}
    return {min(x - a, b - x) for a, b in cells for x in cuts
            if a < x < b and min(x - a, b - x) < half}


def exercise_reservations(length, a, b, e, reps, paired):
    L = Q(length)
    full = [(0, length)]

    def tagged(label, spans):
        return Counter((label, Q(x), Q(y)) for x, y in spans)

    def input_pair(x, y):
        bars = tagged("arrow" if paired else "left", x + full)
        return bars + tagged("left", y) + tagged("right", y) if paired else bars

    A, B = input_pair(a, b), input_pair(b, a)
    for u in range(length):
        assert sum(l <= u < r for l, r in a) != sum(l <= u < r for l, r in b)
    # Erode each labelled interval to zero and concatenate the two paths.
    F = Counter()
    for (label, x, y), n in (A + B).items():
        while y - x > 2 * e:
            x, y = x + e, y - e
            F[label, x, y] += n * reps
    W = Counter()
    initial = beta(F)
    error_budget = len({x for _, a0, b0 in A + B for x in (a0, b0) if 0 < x < L}) + 1
    charges = Q(0)
    omitted = 0
    while L > 0:
        U, V, H = A - B, B - A, A & B
        cuts = sorted({0, L} | {x for _, l, r in U + V for x in (l, r)})
        cells = list(pairwise(cuts))
        delta = min(r - l for l, r in cells) / 2
        R = beta(U) + beta(V)
        assert len(cells) <= (1 if paired else 2) * R
        hidden = events(A + B, cells, delta)
        assert events(H + W, cells, delta) <= hidden
        omitted += len(hidden) + 1
        breaks = hidden | events(F, cells, delta) | {Q(0), delta}
        tests = sorted(breaks | {t - e for t in breaks if t >= e})
        for t in tests + [(x + y) / 2 for x, y in pairwise(tests)]:
            if t + e >= delta:
                continue
            ft, fu = (restrict(F, cells, x) for x in (t, t + e))
            ht, hu = (restrict(H, cells, x) for x in (t, t + e))
            wt, wu = (restrict(W, cells, x) for x in (t, t + e))
            for typ, n in (U + V).items():
                x, y = (next(iter(restrict(Counter({typ: 1}), cells, s))) for s in (t, t + e))
                fresh = fu[y] - ft[x]
                previous = wu[y] - wt[x] + reps * (hu[y] - ht[x])
                assert min(fresh, previous) >= 0 and fresh + previous >= reps * n
                if previous:
                    assert any(t < z <= t + e for z in hidden)
                stats["prior_jump_tests"] += int(wu[y] > wt[x])
                stats["shifted_multiplicity_tests"] += 1
        star = (max(breaks - {delta}) + delta) / 2
        restricted = restrict(F, cells, star)
        active = restrict(U + V, cells, star)
        reserved = Counter({typ: restricted[typ] for typ in active if restricted[typ]})
        lower = R * max(0, delta - (1 + len(hidden)) * e)
        assert e * beta(reserved) >= reps * lower
        charges += lower
        stats["stages"] += 1
        stats["reserved_bars"] += beta(reserved)
        L -= 2 * len(cells) * delta
        if not L:
            break
        # Split at star, then pass to the strictly smaller domain at delta.
        points = [Q(0)]
        for l, r in cells:
            points.append(points[-1] + r - l - 2 * star)
        compressed = list(pairwise(points))
        F = restrict(restricted - reserved, compressed, delta - star)
        W = restrict(W, cells, delta) + restrict(reserved, compressed, delta - star)
        A, B = restrict(A, cells, delta), restrict(B, cells, delta)
    assert omitted <= error_budget
    assert reps * charges <= e * initial
    stats["reservation_examples"] += 1


def check_reservations():
    for N, a, b in (
        (20, [(0, 20), (5, 20), (11, 20)], [(7, 20), (14, 20)]),
        (17, [(0, 17), (4, 13)], [(6, 11)]),
        (16, [(0, 16), (1, 16), (8, 15)], [(2, 16)]),
    ):
        for e, reps, paired in product((Q(1, 2), Q(1, 3), Q(1, 4)), (1, 3), (False, True)):
            exercise_reservations(N, a, b, e, reps, paired)
    assert stats["prior_jump_tests"] > 0


def check_removal():
    bars = list(combinations(range(-3, 4), 2))
    cover = lambda I: I is not None and I[0] <= 0 < I[1]
    neighbours = {I: [J for J in bars if max(abs(x-y) for x,y in zip(I,J)) <= 1]
                  + ([None] if I[1]-I[0] <= 2 else []) for I in bars}
    xs, ys = set(range(-3, 0)), set(range(0, 3))

    def ranks(I, x, y):
        return I is not None and I[0] <= x and y < I[1]

    def test(path):
        A, B = path[0], path[-1]
        n = sum(map(cover, path[1:-1]))
        left, right = set(), set()
        if all(map(cover, path)):
            left.update(range(*sorted([A[0], B[0]])))
            right.update(range(*sorted([A[1], B[1]])))
        else:
            for I in (A, B):
                if cover(I):
                    if -I[0] <= I[1]:
                        left.update(range(I[0], 0))
                    else:
                        right.update(range(0, I[1]))
        assert max(len(left), len(right)) <= n + 2
        assert all(ranks(A, x, y) == ranks(B, x, y) for x in xs - left for y in ys - right)
        stats["line_paths"] += 1
        if B is not None and len(path) < 5:
            for C in neighbours[B]:
                test(path + [C])

    for A in bars:
        for B in neighbours[A]:
            test([A, B])


# Two-dimensional matrices over the binary field, stored as tuples of columns.
def apply_matrix(M, x):
    return (M[0] if x & 1 else 0) ^ (M[1] if x & 2 else 0)


def compose(M, N):
    return tuple(apply_matrix(M, x) for x in N)


def check_elimination():
    vectors = range(4)
    matrices = list(product(vectors, repeat=2))
    gl = [M for M in matrices if len(set([0, *M])) == 3]
    seen, orbit_types = {}, {}
    for I, D, O in product(matrices, repeat=3):
        K = tuple(a for a in vectors if apply_matrix(I, a) == 0)
        J = frozenset(apply_matrix(O, x) for x in vectors)
        rel = frozenset((a, apply_matrix(O, x)) for a, x in product(vectors, repeat=2)
                        if apply_matrix(I, a) == apply_matrix(D, x))
        assert all((a, 0) in rel for a in K) and all(b in J for _, b in rel)
        rank = len(set(apply_matrix(D, x) for x in vectors)).bit_length() - 1
        signature = (K, J, rel, rank)
        leader = min((compose(g, I), compose(g, compose(D, f)), compose(O, f))
                     for g, f in product(gl, repeat=2))
        assert seen.setdefault(signature, leader) == leader
        assert orbit_types.setdefault(leader, signature) == signature
        stats["incident_matrix_triples"] += 1
    stats["incident_orbits"] = len(seen)


def check_unfolding():
    # A rectangular interval. At fixed t the transverse support is an interval
    # (2t-height, width-2t). Integrate the periodic count by its breakpoints.
    for width, height, g, t in product(range(1, 7), range(1, 6), (Q(1, 2), Q(3, 4), Q(5, 3)),
                                       (Q(0), Q(1, 3), Q(2, 3), Q(7, 6))):
        if 2 * t >= min(width, height):
            continue
        lo, hi = 2*t-height, width-2*t
        nodes = sorted({Q(0), g, lo % g, hi % g})
        integral = Q(0)
        for l, r in pairwise(nodes):
            xi = (l + r) / 2
            count = sum(lo < xi + b*g < hi for b in range(-20, 21))
            integral += (r - l) * count
        assert integral == width + height - 4*t
        limit = Q(min(width, height), 2)
        assert limit*(width+height) - 2*limit**2 == Q(width*height, 2)
        stats["unfolded_rectangles"] += 1


def binary_rank(columns):
    pivots = {}
    for column in columns:
        while column:
            i = column.bit_length() - 1
            if i not in pivots:
                pivots[i] = column
                break
            column ^= pivots[i]
    return len(pivots)


def check_separate_weights():
    # A two-vertex representation and all subquotients from the standard flags.
    def test(D, x, y, i, j, a, b, c):
        # On source coordinates [i,x) and target coordinates [j,y) use
        # the block matrix with rows (a id, 0) and (b D, c id).
        upper = [a * (1 << (u-i)) | ((b * (D[u] >> j)) << (x-i)) for u in range(i, x)]
        lower = [c * (1 << (v-j+x-i)) for v in range(j, y)]
        return binary_rank(upper + lower)

    for D in product(range(4), repeat=2):
        for x, y in product(range(3), repeat=2):
            if any(z >= 2**y for z in D[:x]):
                continue
            for i, j in product(range(x+1), range(y+1)):
                if any(z >= 2**j for z in D[:i]):
                    continue
                for a, b, c in product(range(2), repeat=3):
                    before = test(D, 2, 2, 0, 0, a, b, c)
                    after = test(D, x, y, i, j, a, b, c)
                    charge = (a|b)*(2-x) + c*(2-y) + a*i + (b|c)*j
                    assert 0 <= before-after <= charge
                    stats["separate_weight_tests"] += 1


def check_phase_sets():
    # Check support labels and retained period lengths in the packing example.
    def inside(v, grade, t):
        return all(lo+t <= z < hi-t for (lo, hi), z in zip(v, grade))

    squares = [((x, x+1), (y, y+1)) for x, y in [(0,1), (1,0), (1,1)]]
    extra = ((7, Q(15,2)), (-3, Q(-5,2)))
    for a, b in product(range(1, 6), range(4)):
        t, xi = Q(a, 24), Q(b, 48)
        phases = [Q(h, 48) for h in range(48)]
        counts = [0, 0]
        for u in phases:
            if t <= u < 1-t-xi:
                grades = [(x+xi+u, y+u) for x, y in ((0,1), (1,0), (1,1))]
                assert all(inside(box, p, t) for box, p in zip(squares, grades))
                assert {x-y-xi for x, y in grades} == {-1, 0, 1}
                counts[0] += 1
            if t <= u < Q(1, 2)-t-xi:
                point = (7+xi+u, -3+u)
                assert inside(extra, point, t)
                assert point[0] - point[1] - xi == 10
                counts[1] += 1
        assert Q(sum(counts), 48) == Q(3,2) - 4*t - 2*xi
        stats["transverse_packings"] += 1


def check_nested_grids():
    # Unit = 1/12. Include ties at cuts, at midpoints and at the box boundary.
    for axes in (((0,12,24), (0,12,36)), ((0,12,24),)*3):
        centres = [set((x+y)//2 for x,y in pairwise(axis)) for axis in axes]
        for p in product(*(range(0, axis[-1], 2) for axis in axes)):
            for e in (1,2,3):
                previous = None
                f = []
                for h in range(e, 6, e):
                    if not all(0 <= x-h and x+h < axis[-1] for x,axis in zip(p, axes)):
                        break
                    grid, rank = [], 1
                    for x, axis, mid in zip(p, axes, centres):
                        idx = lambda y: bisect_right(axis, y) - 1
                        left_cell, right_cell = idx(x-h), idx(x+h)
                        points = mid | ({x} if left_cell == right_cell else set())
                        assert all(idx(q-h)==idx(q+h)==idx(q) for q in points)
                        low = max(q for q in points if q <= x)
                        high = min(q for q in points if q >= x)
                        assert (idx(low),idx(high)) == (left_cell,right_cell)
                        grid.append(points)
                        # Rank on the direct sum of all grid rectangles.
                        rank *= (left_cell+1)*(len(axis)-1-right_cell)
                    if previous:
                        assert all(new <= old for new,old in zip(grid,previous))
                    previous = grid
                    f.append(rank)
                    stats["nested_grid_samples"] += 1
                if f:
                    assert all(x >= y for x,y in pairwise(f))
                    assert sum(f) == sum(i*(x-y) for i,(x,y) in enumerate(pairwise(f+[0]),1))
                    stats["nonconstant_rank_chains"] += int(len(set(f)) > 1)
    assert stats["nonconstant_rank_chains"] > 0


def check_fitting():
    matrices = list(product(range(4), repeat=2))
    for f,g in product(matrices, repeat=2):
        end = compose(g,f)
        square = compose(end,end)
        stable = {apply_matrix(square,x) for x in range(4)}
        assert len({apply_matrix(f,x) for x in stable}) == len(stable)
        for D in matrices:
            if compose(D,end) != D:
                continue
            assert all(apply_matrix(D,x) == 0 for x in range(4) if apply_matrix(square,x) == 0)
            stats["fitting_compatibilities"] += 1


def check_image_extensions():
    # Original minimum spacing 12. Outside both tails use a stable extra point.
    for cuts in ((0,12,24), (0,12,27,45), (-5,14,26,48)):
        pts = list(range(cuts[0]-8, cuts[-1]+9))
        cell = lambda p: bisect_right(cuts,p)
        for delay in range(1,6):
            old = pts
            for h in range(delay,6,delay):
                new = [x for x in pts if cell(x-h)==cell(x+h)]
                assert set(new) <= set(old)
                for p in old:
                    a = max(x for x in new if x<=p)
                    b = min(x for x in new if x>=p)
                    for k in range(h,6,delay):
                        assert cell(a-k)==cell(p-k)
                        assert cell(b+k)==cell(p+k)
                        stats["image_extension_cells"] += 1
                old = new


def check_margins():
    for m in range(2,7):
        cells = tuple(product(range(m), repeat=2))
        supports = {(a,b): tuple(int((x >= a and y == m-1) or (y >= b and x == m-1))
                                 for x,y in cells) for a,b in cells}
        assert len(set(supports.values())) == m*m
        for (a,b), values in supports.items():
            # Each surviving non-corner cell has one exposed upper face.
            single = sum(val for val,(x,y) in zip(values,cells) if (x,y)!=(m-1,m-1))
            assert single == 2*m-2-a-b
            weight = Q(single,4)+Q(1,6)
            assert weight == Q(3*(2*m-2-a-b)+2,12)
        counts = set()
        lists = []
        for perm in permutations(range(m)):
            counts.add(tuple(sum(values) for values in zip(*(supports[i,x] for i,x in enumerate(perm)))))
            lists.append(perm)
        assert len(counts) == 1
        for p,q in combinations(lists,2):
            scaled = sum(3*(2*m-2-i-b)+2 for i,(a,c) in enumerate(zip(p,q)) if a!=c for b in (a,c))
            assert scaled > 0
            if m == 2:
                assert Q(scaled,12) == Q(5,3)
            stats["equal_rank_permutation_pairs"] += 1
    for L in (2,3,4,9):
        mass_sum = lambda t: 2*(L-2*t)**2 + (1-2*t)
        integral = Q(mass_sum(0)+4*mass_sum(Q(1,4))+mass_sum(Q(1,2)),12)
        assert integral == L**2-L+Q(7,12)
        stats["surviving_erosion_constants"] += 1


def check_examples():
    for p in (2, 3, 5, 7):
        M = ((1, 0), (1, 0))
        N = ((1, 0), (0, 1))
        assert all(any(v) for v in M + N)
        assert [int((a*d-b*c) % p != 0) + 1 for ((a,b),(c,d)) in (M, N)] == [1, 2]
        stats["rank_invisible_examples"] += 1
    for n in range(1, 101):
        e = Q(1, 2*n)
        lower = 8*e*sum((1-2*h*e)**2 for h in range(1, n))
        upper = 4*e*sum((1-2*h*e)+(1-2*h*e)**2 for h in range(1, n))
        assert lower <= upper and lower == Q(4, 3) - Q(2, n) + Q(2, 3*n*n)
        assert upper == Q(5, 3) - Q(2, n) + Q(1, 3*n*n)
        stats["finite_grid_bounds"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this diagnostic.")
    check_reservations()
    check_removal()
    check_elimination()
    check_unfolding()
    check_separate_weights()
    check_phase_sets()
    check_nested_grids()
    check_image_extensions()
    check_fitting()
    check_margins()
    check_examples()
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
