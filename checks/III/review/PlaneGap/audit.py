"""Independent finite audit of the planar gap construction. Standard library only.

Run with python -B audit.py. Points themselves are the matrix indices. Repeated
coordinates are rejected before masks are formed. No author code or data used.
"""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, pairwise, permutations, product


assert __debug__, "Run without -O."
L = 16
SLOTS = range(3)
ROOTS = set(permutations((1, -1, 0, 0)))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def diff(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def place(c, i, v):
    xyz = v[:3]
    return add(xyz[-i:] + xyz[:-i] + (v[3],), (96*c, 0, 0, -96*c))


@cache
def local(c, name, i=0):
    template = {
        "U": (0, 0, 0, -2), "V": (-1, -1, 1, -1),
        "a": (-1, 0, 0, -1), "r": (-2, 1, 1, -2), "b": (-2, -1, 0, 0),
        "C": (0, 0, 0, 0), "D": (-1, 1, 1, -1), "T": (0, 0, 1, -1)
    }
    return place(c, i, template[name])


def edge(a, b):
    return tuple(map(max, a, b))


def special(c, i):
    return edge(local(c, "a", i), local(c, "b", i))


def terminals(c):
    return [(c, typ, i) for typ in ("a", "r") for i in SLOTS]


@cache
def ray(tip):
    c, typ, i = tip
    if typ == "a":
        return [place(c, i, (-t, 0, 0, t-2)) for t in range(3, (16, 16, 48)[i]+1)]
    return [place(c, i, (-t, t-1, 1, -2)) for t in range(2, (32, 16, 16)[i]+1)]


def fixed(c):
    x = [local(c, "U")] + [local(c, typ, i) for typ in "Vabr" for i in SLOTS]
    y = [local(c, "C")] + [local(c, typ, i) for typ in "DT" for i in SLOTS]
    return x, y


def lift(xyz):
    return (*xyz, -2-sum(xyz))


def shaft(tip, height):
    c, typ, i = tip
    x, y, z = ray(tip)[-1][:3]
    if typ == "a":
        x = 96*c + (-16, -8, 32)[i]
    return [ray(tip)[-1][:3], (x, y, z), (x, y, height), (x, 64, height)]


def axis_walk(a, b):
    """Every integer point on the open-closed spatial segment (a,b]."""
    axes = [i for i in SLOTS if a[i] != b[i]]
    if axes:
        i, = axes
        h = 1 if a[i] < b[i] else -1
        for t in range(a[i]+h, b[i]+h, h):
            yield lift(a[:i] + (t,) + a[i+1:])


def induced_path(walk):
    vertices = set(walk)
    assert len(vertices) == len(walk)
    assert all(diff(a, b) in ROOTS for a, b in pairwise(walk))
    source, sink = walk[0], walk[-1]
    parent = {source: None}
    queue = deque([source])
    while sink not in parent:
        v = queue.popleft()
        for step in sorted(ROOTS):
            w = add(v, step)
            if w in vertices and w not in parent:
                parent[w] = v
                queue.append(w)
    rev = []
    while sink is not None:
        rev.append(sink)
        sink = parent[sink]
    seen = set()
    for j, v in enumerate(rev):
        assert sum(add(v, d) in seen for d in ROOTS) == int(j > 0)
        seen.add(v)
    return rev[::-1]


def prefix(tip):
    c, typ, i = tip
    return [] if typ == "r" else [local(c, "a", i), local(c, "b", i)]


class Route:
    def __init__(self, left, right, number):
        assert left[0] != right[0] and number > 0
        self.tips = left, right
        self.number = number
        height = (4+number)*L
        bends = shaft(left, height) + shaft(right, height)[::-1]
        walk = ray(left).copy()
        self.boxes = []
        for a, b in pairwise(bends):
            if a != b:
                walk.extend(axis_walk(a, b))
                self.boxes.append((tuple(map(min, a, b)), tuple(map(max, a, b))))
        assert walk[-1] == ray(right)[-1]
        walk.extend(ray(right)[-2::-1])
        core = induced_path(walk)
        self.removed = len(walk)-len(core)
        self.path = prefix(left) + core + prefix(right)[::-1]
        assert len(self.path) >= 4
        assert self.path[0] == local(*left) and self.path[-1] == local(*right)
        self.edges = [edge(a, b) for a, b in pairwise(self.path)]
        assert len(set(self.edges)) == len(self.edges)
        assert all(sum(y) == -1 for y in self.edges)


def gap(box1, box2):
    """Exact spatial sup distance between two axis-aligned closed segments."""
    a, b = box1
    c, d = box2
    return max(0, a[0]-d[0], a[1]-d[1], a[2]-d[2], c[0]-b[0], c[1]-b[1], c[2]-b[2])


def clearance(route, m):
    points = [p for c in range(m) for group in fixed(c) for p in group]
    for c in range(m):
        for tip in terminals(c):
            if tip not in route.tips:
                points.extend(ray(tip))
    return min(gap(segment, (p, p)) for p in points for segment in route.boxes)


def separation(first, second):
    return min(gap(a, b) for a in first.boxes for b in second.boxes)


# Generate ALL possible relative displacements using the proved layer sums.
# A separate quadratic scan with raw grades below checks this acceleration.
OFFSETS = {}
for layer in (0, -1):
    candidates = [v for v in product(range(-3, 4), repeat=4) if sum(v)+layer in (-2, -3)]
    OFFSETS[layer] = ([v for v in candidates if min(v) >= -1],
                      [v for v in candidates if max(v) <= 0])


def masks(x, y):
    assert {sum(p) for p in x} <= {-2, -3} and {sum(q) for q in y} <= {0, -1}
    def select(q, side):
        return {p for v in OFFSETS[sum(q)][side] if (p := add(q, v)) in x}
    return [{q: select(q, side) for q in y} for side in (0, 1)]


def direct_scan(x, y, a, b):
    """No locality filter, summation rule or scaled-mask formula here."""
    raw_x = {p: tuple(2*t for t in p) for p in x}
    raw_y = {q: tuple(2*t-1 for t in q) for q in y}
    all_grades = list(raw_x.values()) + list(raw_y.values())
    bottom, top = min(map(min, all_grades)), max(map(max, all_grades))
    width = top-bottom
    for u in all_grades:
        rectangle = (u[0]-bottom, u[1]-bottom, width+10+u[2]-bottom, width+10+u[3]-bottom)
        assert max(rectangle[:2]) <= width and min(rectangle[2:]) > width+6
    for q, (i, j, k, l) in raw_y.items():
        aa, bb = set(), set()
        for p, (r, s, t, u) in raw_x.items():
            ca = max(i-r, j-s, k-t, l-u)
            cb = max(r-i, s-j, t-k, u-l)
            assert ca >= 1 and cb >= 1 and ca % 2 == cb % 2 == 1
            if ca <= 2:
                aa.add(p)
            if cb <= 2:
                bb.add(p)
        assert aa == a[q] and bb == b[q]
    return len(x)*len(y)


def central(m, a, b):
    for c in range(m):
        group = lambda name: {local(c, name, i) for i in SLOTS}
        u, q = local(c, "U"), local(c, "C")
        assert a[q] == group("a") | group("V")
        assert b[q] == group("a") | group("b") | {u}
        for i in SLOTS:
            j, k = (i+1)%3, (i-1)%3
            x, r, v = (local(c, name, i) for name in "arV")
            d, t = local(c, "D", i), local(c, "T", i)
            assert a[d] == {x, r, u}
            assert b[d] == {x, r, v, local(c, "V", k)}
            # Check the actual sets, stronger than the paper's T inclusions.
            assert a[t] == {x, local(c, "a", j), u, v}
            assert b[t] == group("a") | {u, v}


def check_route(route, a, b):
    extras = {}
    for c, typ, i in route.tips:
        if typ == "a":
            extras[special(c, i)] = local(c, "b", (i-1)%3)
            special_row = {local(c, name, j) for name in "aV" for j in SLOTS}
            special_row.add(local(c, "b", i))
            assert a[special(c, i)] == special_row
            start = {local(c, "b", i), ray((c, typ, i))[0]}
            assert a[edge(*start)] == start
    outside = set(extras.values())
    assert outside.isdisjoint(route.path)
    for q, (v, w) in zip(route.edges, pairwise(route.path), strict=True):
        assert {v, w} <= a[q]
        assert len(a[q]) <= 7
        desired = {v, w} | ({extras[q]} if q in extras else set())
        assert b[q] == desired
        assert outside.isdisjoint(a[q])


def test_two_clauses():
    tips = terminals(0) + terminals(1)
    pool = set(p for c in (0, 1) for p in fixed(c)[0])
    pool.update(p for tip in tips for p in ray(tip))
    centers = set(q for c in (0, 1) for q in fixed(c)[1])
    routes = []
    for first, last, f in product(terminals(0), terminals(1), range(1, 7)):
        route = Route(first, last, f)
        # A shortcut can remove the last point of an incident original ray.
        # Keep all points on *other* rays for this stronger adversarial check.
        kept = pool.difference(ray(first), ray(last)).union(route.path)
        a, b = masks(kept, centers.union(route.edges))
        central(2, a, b)
        check_route(route, a, b)
        routes.append(route)
    near = min(clearance(route, 2) for route in routes)
    pairs, small = 0, 10**6
    for r, s in combinations(routes, 2):
        if r.number != s.number and set(r.tips).isdisjoint(s.tips):
            pairs += 1
            small = min(small, separation(r, s))
    assert (len(routes), pairs) == (216, 13500)
    assert min(near, small) >= 6
    print("two-clause routes", len(routes), "pairs", pairs,
          "min clearances", near, small, "vertices removed", sum(r.removed for r in routes))
    # A deliberately incorrect retention of a discarded original vertex.
    route = Route((0, "a", 0), (1, "r", 2), 1)
    removed = (111, 1, -16, -98)
    chord = ((111, 1, -15, -99), (110, 1, -15, -98))
    assert removed in ray(route.tips[1]) and removed not in route.path
    assert chord in set(pairwise(route.path))
    bound = edge(*chord)
    assert all(u <= v for u, v in zip(removed, bound))
    print("negative control: retained old bend produces a third column entry")


def layer_comparisons(points):
    # Point sums are two consecutive integers, so a strict comparison moves by
    # exactly one of the four basis vectors. Equal points were checked elsewhere.
    assert max(map(sum, points)) - min(map(sum, points)) == 1
    unit = set(permutations((1, 0, 0, 0)))
    return {(p, q) for p in points for v in unit if (q := add(p, v)) in points}


def incidence(clauses, double):
    n = len(clauses)
    sequence = [(c, i, literal) for c, clause in enumerate(clauses)
                for i, literal in enumerate(clause)]
    table = defaultdict(list)
    for c, i, literal in sequence:
        a, r = ("a", "r") if literal > 0 else ("r", "a")
        for d in ((c, c+n) if double else (c,)):
            table[abs(literal)].append(((d, a, i), (d, r, i)))
    pairs = []
    for var in sorted(table):
        cycle = table[var]
        pairs.extend((r, a) for (_, r), (a, _) in pairwise(cycle + cycle[:1]))
    return pairs, sorted(table)


def reverse_degree(mat):
    return max(Counter(x for row in mat.values() for x in row).values())


class Layout:
    def __init__(self, base, double=True, scan=False):
        pairs, self.variables = incidence(base, double)
        self.clauses = base + base if double else base
        m = self.m = len(self.clauses)
        assert len(pairs) == 3*m
        self.routes = [Route(a, b, i+1) for i, (a, b) in enumerate(pairs)]
        assert min(clearance(r, m) for r in self.routes) >= 6
        assert min(separation(p, q) for p, q in combinations(self.routes, 2)) >= 6
        x = [x for r in self.routes for x in r.path]
        y = [q for r in self.routes for q in r.edges]
        self.path_x = set(x)
        self.edges = set(y)
        self.stars = {special(c, i) for c in range(m) for i in SLOTS}
        for c in range(m):
            x.extend([local(c, "U")] + [local(c, "V", i) for i in SLOTS])
            y.extend(fixed(c)[1])
            assert set(fixed(c)[0]) <= set(x)
        assert len(x) == len(y) == len(set(x)) == len(set(y))
        self.x, self.y = set(x), set(y)
        assert not layer_comparisons(self.x)
        assert layer_comparisons(self.y) == {(special(c, i), local(c, "C"))
                                              for c in range(m) for i in SLOTS}
        a, b = masks(self.x, self.y)
        self.a, self.b = a, b
        central(m, a, b)
        for route in self.routes:
            check_route(route, a, b)
        bound = (max(map(len, a.values())), max(map(len, b.values())),
                 reverse_degree(a), reverse_degree(b))
        assert bound == (7, 7, 7, 6)
        print("clauses", m, "side size", len(x), "degrees Arow Bcol Acol Brow", bound)
        if scan:
            print("unfiltered raw-grade pair comparisons", direct_scan(self.x, self.y, a, b))
        # Check the Hall obstruction directly on the graph of actual mutual pairs.
        demand = self.edges | {local(c, "D", i) for c in range(m) for i in SLOTS}
        assert set.union(*(a[q] & b[q] for q in demand)) == self.path_x
        assert len(demand) == len(self.path_x)
        assert all(a[local(c, "C")] & b[local(c, "C")] <= self.path_x for c in range(m))

    def assignments(self):
        for values in product((False, True), repeat=len(self.variables)):
            assignment = dict(zip(self.variables, values))
            reserved = set()
            satisfied = 0
            for c, clause in enumerate(self.clauses):
                for i, literal in enumerate(clause):
                    truth = assignment[abs(literal)] == (literal > 0)
                    reserved.add(local(c, "a" if truth else "r", i))
                    if truth:
                        satisfied |= 1 << c
            yield frozenset(reserved), satisfied


def enumerate_necessity(layout):
    """Use only diagonal products, singleton intersections and rank.

    No variable names, signs or SAT clauses enter the derivation. Every actual
    inverse must give one of the witness choices counted here. Compare against
    truth-table assignments only at the end.
    """
    a, b, m = layout.a, layout.b, layout.m
    paths = [frozenset((r.path[0], r.path[-1])) for r in layout.routes]
    hits = defaultdict(set)
    for q in layout.edges:
        for x in b[q]:
            hits[x].add(q)
    for r in layout.routes:
        # All products contributing to the path's E,E block stay on its vertices.
        union_a = set.union(*(a[q] for q in r.edges))
        union_b = set.union(*(b[q] for q in r.edges))
        assert (union_a & union_b) == set(r.path)
    def options(y):
        result = a[y] & b[y]
        for x in result:
            e, = hits[x]
            assert a[y] & b[e] == {x}
        return result
    d_options = [options(local(c, "D", i)) for c in range(m) for i in SLOTS]
    c_options = [options(local(c, "C")) for c in range(m)]
    assert set(map(len, d_options)) == {2} and set(map(len, c_options)) == {3}
    accepted = set()
    tried = 0
    for chosen in product(*d_options):
        tried += 1
        killed = frozenset(chosen)
        # A path whose two endpoint rows die cannot have full column rank.
        if any(p <= killed for p in paths):
            continue
        assert all(len(killed & p) == 1 for p in paths)
        available = 0
        for c, opts in enumerate(c_options):
            possible = {x for x in opts if all(not p <= (killed | {x}) for p in paths)}
            assert possible == opts & killed
            if possible:
                available |= 1 << c
        accepted.add((killed, available))
    assert accepted == set(layout.assignments())
    cases = range(1 << m)
    feasible = {keep for keep in cases if any(keep & ~sat == 0 for _, sat in accepted)}
    print("D witness choices", tried, "survivors", len(accepted), "feasible subsets", len(feasible))

    # Geometric T masks leave a direct sum by clause after deleting edge pivots.
    for killed, _ in accepted:
        residual = (layout.x - layout.path_x) | killed
        # The only geometrically allowed edge entries in residual rows are
        # exactly the entries forced zero by the chosen D witnesses above.
        assert residual & set.union(*(b[q] for q in layout.edges)) == killed
        for c in range(m):
            x, y = fixed(c)
            block = set(x) & residual
            assert len(block) == len(y) == 7
            assert all((b[q] & residual) <= block for q in y)
    balanced = possible = 0
    for u, c in product(cases, repeat=2):
        if u.bit_count() == c.bit_count():
            balanced += 1
            square = all(6+((u >> i) & 1) == 6+((c >> i) & 1) for i in range(m))
            assert square == (u == c)
            possible += square and c in feasible
    assert possible == len(feasible)
    print("balanced independent deletions", balanced, "possible", possible)


def transpose(rows):
    out = defaultdict(dict)
    for i, row in rows.items():
        for j, v in row.items():
            out[j][i] = v
    return out


def product_is_identity(rows, other):
    for i, row in rows.items():
        acc = defaultdict(int)
        for k, v in row.items():
            for j, w in other[k].items():
                acc[j] += v*w
        assert {j: val for j, val in acc.items() if val} == {i: 1}


def integral_witness(layout, reserved, keep, matching=False, shear=True):
    """Build and multiply both sparse integer matrices, allowing genuine extras."""
    a, b = {}, {}    # A rows and B columns, respectively
    x, y = layout.x.copy(), layout.y.copy()
    def pair(q, p):
        assert q not in a
        a[q] = {p: 1}
        b[q] = {p: 1}
    for route in layout.routes:
        assert len(set(route.path) & reserved) == 1
        offset = int(route.path[0] in reserved)
        for j, q in enumerate(route.edges):
            pair(q, route.path[j+offset])
    added = 0
    for c in range(layout.m):
        u, clause = local(c, "U"), local(c, "C")
        for i in SLOTS:
            tip, = reserved & {local(c, "a", i), local(c, "r", i)}
            pair(local(c, "D", i), tip)
            pair(local(c, "T", i), local(c, "V", i))
        if not keep & (1 << c):
            x.remove(u)
            y.remove(clause)
        elif matching:
            pair(clause, u)
        else:
            i = next(i for i in SLOTS if local(c, "a", i) in reserved)
            p, v = local(c, "a", i), local(c, "V", i)
            d, t = local(c, "D", i), local(c, "T", i)
            a[clause], b[clause] = {p: 1, v: -1}, {p: 1, u: 1}
            a[d], b[d] = {p: 1, u: -1}, {p: 1, v: 1}
            a[t], b[t] = {p: -1, u: 1, v: 1}, {p: 1, u: 1, v: 1}
        if shear and not matching:
            for i in SLOTS:
                k = (i-1) % 3
                p = local(c, "a", i)
                if p not in reserved and local(c, "a", k) in reserved:
                    e, f = special(c, i), special(c, k)
                    w = local(c, "b", k)
                    assert b[e] == a[e] == {p: 1}
                    assert b[f] == a[f] == {w: 1}
                    b[e][w], a[f][p] = 1, -1
                    added += 1
    assert set(a) == set(b) == y
    if matching:
        assert a == b and set.union(*(set(row) for row in a.values())) == x
        costs = Counter(max(abs(2*r-2*s+1) for r, s in zip(next(iter(a[q])), q)) for q in y)
        assert costs == Counter({1: len(y)-keep.bit_count(), 3: keep.bit_count()})
        return 0
    for q in y:
        assert set(a[q]) <= layout.a[q] and set(b[q]) <= layout.b[q]
    brow = transpose(b)
    assert set(brow) == set(transpose(a)) == x
    product_is_identity(a, brow)
    product_is_identity(brow, a)
    return added


def check_layout(clauses, scan=False):
    layout = Layout(clauses, scan=scan)
    enumerate_necessity(layout)
    witnesses = extras = 0
    for reserved, satisfied in layout.assignments():
        for keep in range(1 << layout.m):
            integral_witness(layout, reserved, keep, matching=True)
            if keep & ~satisfied == 0:
                integral_witness(layout, reserved, keep, shear=False)
                extras += integral_witness(layout, reserved, keep)
                witnesses += 1
    print("assignment-subset witnesses", witnesses, "nonzero exceptional entries", extras)
    return extras


if __name__ == "__main__":
    test_two_clauses()
    assert check_layout([(1, -2, 3)], scan=True) > 0
    check_layout([(1, 1, 1), (-1, -1, -1)])
    assert check_layout([(1, -2, 1), (-1, 2, -3)]) > 0
    # Every variable occurs once in each of the eight sign patterns. Consecutive
    # clauses are distinct even before duplication. No assignment satisfies all.
    stress = Layout([tuple((i+1)*s for i, s in enumerate(signs))
                     for signs in product((-1, 1), repeat=3)], double=False)
    assert {v.bit_count() for _, v in stress.assignments()} == {7}
    for chosen, v in stress.assignments():
        integral_witness(stress, chosen, v)
    print("PASS")
