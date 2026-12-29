"""Exact threshold test and approximation scheme for lines and caterpillars.

Use integer or Fraction coordinates for a line. Repeated coordinates are allowed.
A caterpillar vertex has type (integer spine position, 0 or 1 for spine or leaf).
Indices keep equal types distinct. See RESULT.md. This is a verification implementation.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from tree_match import perfect_matching


def vertex_distance(a, b):
    """For distinct vertex indices only."""
    return abs(a[0] - b[0]) + a[1] + b[1]


def actual(X, Y, perm):
    assert sorted(perm) == list(range(len(X)))
    return max((abs(vertex_distance(X[i], X[j]) -
                    vertex_distance(Y[perm[i]], Y[perm[j]]))
                for i in range(len(X)) for j in range(i)), default=0)


def caterpillar_types(leaves):
    return [(x, int(j > 0)) for x, count in enumerate(leaves)
            for j in range(count + 1)]


def line_types(points):
    return [(x, 0) for x in points]


def edge_data(e):
    (x, a), (y, b) = e
    return y - x, x + y, b - a


def compatible(e, f, D):
    """For distinct types of assignment edges. Repetitions are handled by capacities."""
    return abs(vertex_distance(e[0], f[0]) - vertex_distance(e[1], f[1])) <= D


def forests(tail, chosen, D):
    """Enumerate conflict-free bipartite forests containing the specified edges."""
    neighbors = defaultdict(set)
    for a, b in chosen:
        neighbors[0, a].add((1, b))
        neighbors[1, b].add((0, a))
    def search(start):
        yield tuple(chosen)
        for p in range(start, len(tail)):
            e = tail[p]
            if any(not compatible(e, f, D) for f in chosen):
                continue
            l, r = (0, e[0]), (1, e[1])
            seen, todo = {l}, [l]
            for u in todo:
                for v in neighbors[u]:
                    if v not in seen:
                        seen.add(v)
                        todo.append(v)
            if r in seen:
                continue
            neighbors[l].add(r)
            neighbors[r].add(l)
            chosen.append(e)
            yield from search(p + 1)
            chosen.pop()
            neighbors[l].remove(r)
            neighbors[r].remove(l)
    yield from search(0)


def solve_oriented(X, Y, D, height, correspondence=False):
    U = D + 2 * height
    edges = {(a, b): edge_data((a, b)) for a in sorted(set(X)) for b in sorted(set(Y))}
    def attempt(allowed):
        mask = set(allowed)
        if correspondence:
            assert height == 0
            if set(X) == {a for a, b in mask} and set(Y) == {b for a, b in mask}:
                return [(i, j) for i, a in enumerate(X) for j, b in enumerate(Y)
                        if (a, b) in mask]
            return None
        return perfect_matching([[j for j, b in enumerate(Y) if (a, b) in mask]
                                 for a in X])
    for lo, (dmin, smin, _) in edges.items():
        for hi, (dmax, smax, _) in edges.items():
            if not 0 <= dmax - dmin <= 3 * U:
                continue
            if lo != hi and not compatible(lo, hi, D):
                continue
            def fits_anchors(e):
                return all(e == a or compatible(e, a, D) for a in (lo, hi))
            safe, far = [], []
            groups = defaultdict(list)
            for e, (d, s, w) in edges.items():
                if not dmin <= d <= dmax or not fits_anchors(e):
                    continue
                low, high = dmax - d, d - dmin
                if max(low, high) <= D - 2 * height:
                    safe.append(e)
                elif max(low, high) > U:
                    if low > U and abs(s - smax) > U:
                        continue
                    if high > U and abs(s - smin) > U:
                        continue
                    far.append(e)
                else:
                    groups[d, w].append(e)
            if attempt(safe + far + [e for values in groups.values() for e in values]) is None:
                continue
            # A middle group is absent or represented by an interval of sum coordinates.
            intervals = []
            members_by_group = []
            for members in groups.values():
                sums = sorted(set(edges[e][1] for e in members))
                forced = {lo, hi}.intersection(members)
                options = [tuple(e for e in members if a <= edges[e][1] <= b)
                           for a, b in combinations_with_replacement(sums, 2)]
                intervals.append([b for b in [()] + options if forced.issubset(b)])
                members_by_group.append(members)
            def finish(p, chosen):
                if p == len(intervals):
                    return attempt(safe + list(chosen))
                if attempt(safe + list(chosen) + [e for members in members_by_group[p:]
                           for e in members if all(compatible(e, f, D) for f in chosen)]) is None:
                    return None
                for block in intervals[p]:
                    if all(compatible(e, f, D) for i, e in enumerate(block)
                           for f in chosen + block[:i]):
                        answer = finish(p + 1, chosen + block)
                        if answer is not None:
                            return answer
                return None
            anchors = list(dict.fromkeys(e for e in (lo, hi) if e in far))
            for forest in forests([e for e in far if e not in anchors], anchors, D):
                result = finish(0, forest)
                if result is not None:
                    return result
    return None


def threshold(X, Y, D):
    assert len(X) == len(Y) >= 1 and D >= 0
    height = max(a for _, a in X + Y)
    assert height in (0, 1)
    if height:
        assert int(D) == D
        for A in (X, Y):
            spine = [x for x, t in A if t == 0]
            assert sorted(spine) == list(range(len(spine)))
            assert all(0 <= x < len(spine) and x == int(x) and t in (0, 1) for x, t in A)
    for Z in (Y, [(-x, h) for x, h in Y]):
        result = solve_oriented(X, Z, D, height)
        if result is not None:
            assert actual(X, Y, result) <= D
            return result
    return None


def approximation(X, Y, epsilon):
    """A (1 + epsilon)-approximation using enumeration of candidate optimal values."""
    assert len(X) == len(Y) >= 1
    eps = Fraction(epsilon)
    assert 0 < eps <= 1
    def distances(A):
        return {vertex_distance(u, v) for i, u in enumerate(A) for v in A[:i]}
    candidates = sorted({0} | {abs(a-b) for a in distances(X) for b in distances(Y)})
    has_leaves = any(t for _, t in X + Y)
    best = None
    for D in candidates:
        if best is not None and D >= best[0]:
            break
        if D == 0 or (has_leaves and eps * D < 8):
            perm = threshold(X, Y, D)
        else:
            step = eps * D / 8
            def grid(A):
                return line_types([x // step for x, _ in A])
            allowance = D + 2 * int(has_leaves) + 2 * step
            perm = threshold(grid(X), grid(Y), allowance // step)
        if perm is not None:
            cost = actual(X, Y, perm)
            assert cost <= (1 + eps) * D
            best = min(best, (cost, perm)) if best else (cost, perm)
    assert best is not None
    return best


def relation_cost(X, Y, relation):
    """Inputs here are plain coordinates. Returns twice the GH candidate value."""
    assert {i for i, j in relation} == set(range(len(X)))
    assert {j for i, j in relation} == set(range(len(Y)))
    return max(abs(abs(X[i]-X[a]) - abs(Y[j]-Y[b]))
               for i, j in relation for a, b in relation)


def gh_threshold(X, Y, D):
    """Return a correspondence of distortion at most D or None for plain coordinates."""
    assert X and Y and D >= 0
    for Z in (Y, [-y for y in Y]):
        result = solve_oriented(line_types(X), line_types(Z), D, 0, correspondence=True)
        if result is not None:
            assert relation_cost(X, Y, result) <= D
            return result
    return None


def gh_approximation(X, Y, epsilon):
    """A (1 + epsilon)-approximation to ordinary GH. Input sizes can differ."""
    eps = Fraction(epsilon)
    assert 0 < eps <= 1 and X and Y
    dx = {abs(i-j) for i in X for j in X}
    dy = {abs(i-j) for i in Y for j in Y}
    best = None
    for D in sorted({abs(i-j) for i in dx for j in dy}):
        if best is not None and D >= best[0]:
            break
        if D == 0:
            relation = gh_threshold(X, Y, 0)
        else:
            step = eps * D / 4
            relation = gh_threshold([x // step for x in X], [y // step for y in Y],
                                    (D + 2 * step) // step)
        if relation is not None:
            cost = relation_cost(X, Y, relation)
            assert cost <= (1 + eps) * D
            best = min(best, (cost, relation)) if best else (cost, relation)
    assert best is not None
    return Fraction(best[0], 2), best[1]
