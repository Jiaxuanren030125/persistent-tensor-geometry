"""Finite, exact tests for FourBox. Run python -B verify.py. No dependencies."""
from collections import Counter, defaultdict
from itertools import product, permutations, combinations
from fractions import Fraction

if not __debug__:
    raise SystemExit("The tests require assertions.")


def truth_assignments(formula):
    variables = sorted({abs(a) for c in formula for a in c})
    for s in product(*[(i, -i) for i in variables]):
        if all(set(c).intersection(s) for c in formula):
            yield set(s)


def occurrence_cycles(original):
    by_var = defaultdict(list)
    literals, triples = [], []
    for clause in original:
        row = []
        for literal in clause:
            i = len(literals) + 1
            row.append(i)
            literals.append(literal)
            by_var[abs(literal)].append(i if literal > 0 else -i)
        triples.append(tuple(row))
    arrows = {}
    for cycle in by_var.values():
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            arrows[abs(i)] = (-i, j)
    assert len(arrows) == len(literals)
    return triples + [arrows[i] for i in sorted(arrows)], literals


def contiguous(formula):
    k = n = max(abs(t) for c in formula for t in c)
    groups = defaultdict(list)
    rows = []
    for c in formula:
        new = []
        for t in c:
            k += 1
            new.append(k)
            groups[t].append((-k, t))
        rows.append(tuple(new))
    return rows + [z for t in sorted(groups) for z in groups[t]], n


def extension(ordered, old, true):
    extended = set(true)
    for i, a in ordered[len(old):]:
        extended.add(-i if a in true else i)
    assert all(set(c).intersection(extended) for c in ordered)
    return extended


def delta(p, q):
    """Largest directed rise from p to q."""
    return max(b - a for a, b in zip(p, q))


def dist(p, q):
    return max(delta(p, q), delta(q, p))


def box_system(cnf, power=False, groups=None):
    n, m = max(abs(t) for c in cnf for t in c), len(cnf)
    if groups is not None:
        n = len(groups)
    symbols = 2*n if groups is None else sum(map(len, groups))
    N = symbols + n + 2*m + 3
    R = 1 << (2*N-1).bit_length() if power else 2*N
    T, H = (3*n if groups is None else symbols) + 2, m + 5
    D = T + m + 1
    clauses = range(1, m+1)
    # Each event is a pair (key, kind). Kinds 0,1,2 are lower, point, upper.
    def lower(k):
        return k, 0

    def upper(k):
        return k, 2

    point = {"e": (1, D+1, H, 2), "f": (1, D+1, 0, 3), "d": (D, D, 2, 2)}
    test = {0: (upper(1), lower(0), lower(2), lower(2)),
            "*": (lower(0), lower(D+1), lower(0), upper(2))}
    # Build the masks directly from the clauses, independently of sorting.
    ar = {0: {"e", "d"}, "*": {"e", "f"}}
    bc = {0: {"e", "f"}, "*": {"e", "d"}}
    offset = 2
    for i in range(1, n+1):
        b = ("b", i)
        if groups is None:
            block = [(i, 3*i-1), (-i, 3*i+1)]
            point[b] = (3*i, T+1-3*i, 0, 0)
        else:
            block = [(t, j) for j, t in enumerate(groups[i-1], offset)]
            point[b] = (offset, T+1-block[-1][1], 0, 0)
            offset += len(block)
        bc["*"].add(b)
        for t, j in block:
            hits = [c for c in clauses if t in cnf[c-1]]
            if hits:
                assert hits == list(range(hits[0], hits[-1]+1))
                z, w = 3 + hits[0], 3 + m - hits[-1]
            else:
                z = w = H-1
            point[t] = (j, T+1-j, z, w)
            a, bpos = sorted((j, 3*i)) if groups is None else (j, j)
            test[t] = (upper(bpos), upper(T+1-a), lower(0), lower(0))
            bc[t] = {b, t}
            ar[0].add(t)
    for c in clauses:
        point["r", c] = (T+c, D-c, 0, 4+m-c)
        point["s", c] = (T+c, D-c, 4+c, 0)
        test["C", c] = lower(T+c), lower(D-c), upper(3+c), upper(3+m-c)
        ar["C", c] = {"d", ("r", c), ("s", c)}
        bc["*"].add(("s", c))
        bc["C", c] = ({"d", "f", *cnf[c-1]} | {("b", i) for i in range(1, n+1)}
                      | {("r", i) for i in clauses if i > c}
                      | {("s", i) for i in clauses if i < c})
    for i in range(n+m+1):
        test["new", i] = (lower(0),)*4
    assert len(point) == len(test) == N
    P, Q = {x: [] for x in point}, {y: [] for y in test}
    for h in range(4):
        def key(x):
            if h == 0 and x == "e":
                return 3, 0
            if h == 3 and (x == "f" or isinstance(x, tuple) and x[0] == "r"):
                return 0, 0
            return (1, x) if isinstance(x, int) else (2, 0)
        events = [((p[h], 1), key(x), x) for x, p in point.items()]
        events += [(a[h], (0, 0), y) for y, a in test.items()]
        for j, ((_, kind), _, v) in enumerate(sorted(events, key=lambda item: item[:2])):
            (P if kind == 1 else Q)[v].append(j + (2-kind)*R)
    return R, {x: tuple(p) for x, p in P.items()}, {y: tuple(q) for y, q in Q.items()}, ar, bc


def audit(cnf, system):
    R, P, Q, ar, bc = system
    assert 2*len(P) <= R < 4*len(P)
    assert min(min(v) for v in (*P.values(), *Q.values())) >= 0
    assert max(max(v) for v in (*P.values(), *Q.values())) < 3*R
    for row in zip(*P.values(), *Q.values()):
        assert sorted(v % R for v in row) == list(range(2*len(P)))
    common = (3*R, 3*R)
    for a, b, c, d in (*P.values(), *Q.values()):
        assert a <= common[0] and b <= common[1]
        assert common[0]+2*(R+1) < 8*R+c and common[1]+2*(R+1) < 8*R+d
    for y, q in Q.items():
        for x, p in P.items():
            assert (delta(p, q) < R) == (x in ar.get(y, P))
            assert (delta(q, p) < R) == (x in bc.get(y, P))
    assert delta(Q[0], P["e"]) == R-1
    assert all({x for x, p in P.items() if dist(p, Q[y]) <= R} == {"e"}
               for y in (0, "*"))
    matching = {0: "e", "*": "f"}
    for y in bc:
        if isinstance(y, int) and y:
            matching[y] = y
        if isinstance(y, tuple) and y[0] == "C":
            matching[y] = ("r", y[1])
    matching.update(zip(Q.keys()-matching.keys(), P.keys()-set(matching.values())))
    assert len(set(matching.values())) == len(P)
    assert max(dist(P[x], Q[y]) for y, x in matching.items()) == R+1
    assert dist(P["f"], Q["*"]) == R+1
    assert all(dist(P["r", c], Q["C", c]) == R+1 for c in range(1, len(cnf)+1))


def lane(cnf, true):
    chosen = [None] + [next(t for t in c if t in true) for c in cnf]
    m = len(cnf)
    A = {0: {"e": 1, "d": 1}, "*": {"e": 1, "f": 1}}
    B = {0: {"e": 1, "f": -1}, "*": {"e": 1, "d": -1}}
    for t in true:
        A[0][t] = 1
    for i in range(1, m+1):
        y = ("C", i)
        A[y] = {"d": 1, ("r", i): 1, ("s", i): 1}
        B[y] = {"d": 1, chosen[i]: -1}
        B["*"]["s", i] = 1
        for j in range(1, m+1):
            if j != i:
                B[y]["r" if j > i else "s", j] = -1
    pairs = [("f", "*")] + [(("r", i), ("C", i)) for i in range(1, m+1)]
    pairs += [(t, 0) for t in sorted(true)]
    for j, (slot, col) in enumerate(pairs):
        y = ("new", j)
        z = int(slot == "f")
        a = {slot: 1, "e": z, "d": int(slot == chosen[1] or slot in
                                       {("r", i) for i in range(2, m+1)})}
        for i in range(1, m):
            a["s", i] = (int(slot == ("r", i+1)) + int(slot == chosen[i])
                         - int(slot == chosen[i+1]))
        a["s", m] = int(slot == chosen[m]) - z
        A[y] = {x: v for x, v in a.items() if v}
        B[y] = {x: -v for x, v in B[col].items()}
        assert slot not in B[y]
        B[y][slot] = 1
    # Elementary column operations, inverse row operations, then sign flips.
    base = ("new", 0)

    def add(v, w, factor):
        d = dict(v)
        for key, coefficient in w.items():
            d[key] = d.get(key, 0) + factor*coefficient
        return {x: a for x, a in d.items() if a}

    for j in range(m+1, len(pairs)):
        y = ("new", j)
        B[y] = add(B[y], B[base], -1)
        A[base] = add(A[base], A[y], 1)
    for y in A:
        for mat in (A, B):
            for x in mat[y]:
                if (x in ("d", "f")) != (y == base or isinstance(y, tuple) and y[0] == "C"):
                    mat[y][x] = -mat[y][x]
    return A, B


def signed_inverse(cnf, true, system):
    A, B = lane(cnf, true)
    for t in true:
        A[t] = B[t] = {("b", abs(t)): 1}
        A[-t] = B[-t] = {-t: 1}
    check_matrices(A, B, *system[:3])


def check_matrices(A, B, R, P, Q):
    assert A.keys() == B.keys() == Q.keys()
    for y, q in Q.items():
        assert all(abs(v) == 1 and delta(P[x], q) <= R-1 for x, v in A[y].items())
        assert all(v == 1 and delta(q, P[x]) <= R-1 for x, v in B[y].items())

    def transpose(rows):
        reverse = defaultdict(dict)
        for j, row in rows.items():
            for i, value in row.items():
                reverse[i][j] = value
        return reverse

    def inverse(rows, other):
        assert len(rows) == len(other) == len(P)
        for i, row in rows.items():
            acc = defaultdict(int)
            for x, v in row.items():
                for j, w in other[x].items():
                    acc[j] += v*w
            assert {j: v for j, v in acc.items() if v} == {i: 1}
    Bt = transpose(B)
    inverse(A, Bt)
    inverse(Bt, A)


def exact_f2(system):
    """Exhaust restricted forward rows. For each choice solve all return systems.

    Columns for unrestricted rows must admit independent representatives in
    the common kernel. The other columns have independent specified images.
    This procedure reads just the coordinates. It uses no variable gadgets.
    """
    R, P, Q, _, _ = system
    bits = {x: 1 << i for i, x in enumerate(P)}
    allbits = (1 << len(P)) - 1
    rows = {y: sum(bits[x] for x in P if delta(P[x], q) <= R) for y, q in Q.items()}
    cols = {y: sum(bits[x] for x in P if delta(q, P[x]) <= R) for y, q in Q.items()}
    core = [y for y in Q if rows[y] != allbits or cols[y] != allbits]
    restricted = sorted((y for y in core if rows[y] != allbits),
                        key=lambda y: rows[y].bit_count())

    def nonzero(mask):
        subset = mask
        while subset:
            yield subset
            subset = (subset - 1) & mask

    def independent(options, span):
        if not options:
            return True
        first, *rest = options
        return any(independent(rest, span | {v ^ u for u in span}) for v in first if v not in span)

    def solve(k, possible):
        if k == len(restricted):
            return independent([possible[y] for y in core if y not in restricted], {0})
        y = restricted[k]
        for row in nonzero(rows[y]):
            narrowed = {}
            for z in core:
                want = int(z == y)
                narrowed[z] = [b for b in possible[z] if (b & row).bit_count() % 2 == want]
                if not narrowed[z]:
                    break
            else:
                if solve(k+1, narrowed):
                    return True
        return False

    return solve(0, {y: list(nonzero(cols[y])) for y in core})


def check_small():
    clauses = [(1,), (-1,), (2,), (-2,), (1, 2), (1, -2), (-1, 2), (-1, -2)]
    cases = list(product(clauses, repeat=1)) + list(product(clauses, repeat=2))
    cases += [((1,), (1,), (-1,)), ((1,), (1,), (1,))]
    negative = witness = 0
    for cnf in cases:
        if all(abs(t) == 2 for c in cnf for t in c):
            cnf = [tuple(t//2 for t in c) for c in cnf]
        system = box_system(cnf)
        audit(cnf, system)
        truths = list(truth_assignments(cnf))
        assert exact_f2(system) == bool(truths)
        negative += not truths
        for true in truths:
            signed_inverse(cnf, true, system)
            witness += 1
    print(f"{len(cases)} binary feasibility searches, {negative} negative, {witness} full signed inverses.")


def check_reference():
    triples = list(product((1, -1), (2, -2), (3, -3)))
    originals = list(product(triples, repeat=2))
    originals += [[(1, 1, 1), (-1, -1, -1)], [(1, -1, 1), (2, 2, 2)], triples]
    baselines = {}
    total = witness = 0
    for original in originals:
        formula, literals = occurrence_cycles(original)
        ordered, k = contiguous(formula)
        assert len(formula) == 4*len(original)
        assert len(ordered) == 13*len(original)
        system = box_system(ordered, power=len(original) == 8)
        R, P, Q, _, _ = system
        assert len(P) == 62*len(original)+3
        audit(ordered, system)
        fixed = {x: p[:2] if isinstance(x, int) and x < -k else p for x, p in P.items()}
        upper = Counter(p[2:] for x, p in P.items() if isinstance(x, int) and x < -k)
        key = (fixed, upper, Q)
        assert baselines.setdefault(len(original), key) == key
        total += 2*len(P)**2
        truth = next(truth_assignments(original), None)
        if truth is not None:
            s = {i if t in truth else -i for i, t in enumerate(literals, 1)}
            signed_inverse(ordered, extension(ordered, formula, s), system)
            witness += 1
    print(f"{len(originals)} occurrence formulas, {total} mask entries, {witness} lifted signed inverses.")


def routing(permutation):
    """Realize input -> output by a binary switching network."""
    n = len(permutation)
    if n == 1:
        return [0]
    inv = [0]*n
    for i, j in enumerate(permutation):
        inv[j] = i
    colors = {}
    for i in range(n):
        if i in colors:
            continue
        colors[i] = 0
        stack = [i]
        while stack:
            v = stack.pop()
            for w in (v ^ 1, inv[permutation[v] ^ 1]):
                if w in colors:
                    assert colors[w] != colors[v]
                else:
                    colors[w] = 1-colors[v]
                    stack.append(w)
    paths = []
    for bit in (0, 1):
        selected = [i for i in range(n) if colors[i] == bit]
        assert [i//2 for i in selected] == list(range(n//2))
        paths.append(routing([permutation[i]//2 for i in selected]))
    exits = [2*paths[colors[i]][i//2] + permutation[i] % 2 for i in range(n)]
    assert sorted(exits) == list(range(n))
    return exits


def pinned(b0, b1):
    clauses = [(1, -2, -2), (-1, 2, 2), (3, 3, 3)]
    for j, bit in enumerate((b0, b1), 1):
        lit = j if bit else -j
        clauses += [(lit, -3, -3), (-lit, 3, 3)]
    ordered, _ = contiguous(clauses)
    truth = next(truth_assignments(clauses), None)
    assert (truth is not None) == (b0 == b1)
    system = box_system(ordered)
    audit(ordered, system)
    if truth:
        signed_inverse(ordered, extension(ordered, clauses, truth), system)
    return system[:3]


def rectangles(paired, marker_parity, W, s, a):
    for j, p in paired:
        yield p[0], p[1], 4*W+p[2], 256*s*W+p[3]
    for t in product(range(2), repeat=4):
        if sum(t) % 2 == marker_parity:
            yield (2*W+a*t[0], 2*s*W+a*t[1],
                   6*W+a*t[2], 2*s*W+s*(4*W+a)-a+a*t[3])


def projected(boxes):
    return [Counter(v[:i]+v[i+1:] for v in boxes) for i in range(4)]


def along(boxes, slope, intercept):
    # Scale line time by slope to keep all tests integral.
    intervals = Counter()
    for x, y, u, v in boxes:
        start, stop = max(x*slope, y-intercept), min(u*slope, v-intercept)
        if start < stop:
            intervals[start, stop] += 1
    return intervals


def check_layers():
    systems = [pinned(*b) for b in product((0, 1), repeat=2)]
    R, P, Q = systems[0]
    assert all(r == R and q == Q for r, _, q in systems)
    for _, p, _ in systems:
        assert {x: v[:2] for x, v in P.items()} == {x: v[:2] for x, v in p.items()}
    changes = [{x for x in P if P[x] != p[x]} for _, p, _ in systems]
    assert len(changes[1]) == len(changes[2]) == 2
    assert changes[3] == changes[1] | changes[2] and len(changes[3]) == 4
    W, s, a = 18*R, 7, R-1
    baseline = None
    for case in range(4):
        A, B = [], []
        for j in product(range(4), repeat=4):
            color = sum(j) % 4
            left, right = [(systems[case][1], Q), (systems[3-case][1], Q),
                           (Q, systems[0][1]), (Q, systems[3][1])][color]
            for side, points in ((A, left), (B, right)):
                for p in points.values():
                    side.append((j, tuple(t+5*R*i for t, i in zip(p, j))))
        boxes = list(rectangles(A, 0, W, s, a))
        ref = list(rectangles(B, 1, W, s, a))
        assert len(boxes) == len(set(boxes)) == len(set(ref)) == 256*len(P)+8
        assert all(x <= 3*W and y <= 3*s*W and 3*W+2*(R+1) < u and 3*s*W+2*(R+1) < v
                   for x, y, u, v in boxes+ref)
        if baseline is None:
            baseline = ref
            expected = projected(ref)
        assert baseline == ref and expected == projected(boxes)
        for slope, intercept in [(1, 0), (s-1, 0), (s-1, 2*W), (1, 256*s*W)]:
            assert along(boxes, slope, intercept) == along(ref, slope, intercept)
        start, stop = 2*W*s, (6*W+a)*s
        assert along(boxes, s, 0)[start, stop] == 1
        assert all(max(abs(x-start), abs(y-stop)) >= a for x, y in along(ref, s, 0))
    print(f"Four pin strings, {len(boxes)} distinct rectangles per list. All triple projections agree.")


def check_chords():
    # All elementary samples use exact rational line slopes and offsets.
    D, a, s = 20, 3, 5
    E = s*(D+a)-a
    maximum = Fraction(0)
    count = 0
    for v in range(1, 101):
        rho = Fraction(v, 10)
        for j in range(-100, 51):
            b = Fraction(j, 10)
            def chord(x, y):
                start = max(x, (y-b)/rho)
                stop = min(x+a, (y+a-b)/rho)
                return max(0, stop-start)
            width = min(chord(0, 0), chord(D, E))
            assert width <= Fraction(a, s)
            assert not width or rho > s-1
            maximum = max(maximum, width)
            count += 1
    assert maximum == Fraction(a, s)
    print(f"{count} rational marker lines. Maximum simultaneous chord {maximum}.")


def check_boundaries():
    """All arrows on a doubled integer grid, including deaths at the queried shift."""
    sides = list(combinations((0, 2, 4, 6), 2))
    boxes = [(x, y, u, v) for (x, u), (y, v) in product(sides, repeat=2)]

    def member(p, box):
        x, y, u, v = box
        return x <= p[0] < u and y <= p[1] < v

    def later(p, d):
        return p[0]+d, p[1]+d

    structure = {}
    for box in boxes:
        x, y, u, v = box
        structure[box] = set(product(range(x, u), range(y, v)))

    def allowed(I, J, d):
        overlap = {p for p in structure[I] if member(later(p, d), J)}
        natural = True
        for p in structure[I]:
            for q in ((p[0]+1, p[1]), (p[0], p[1]+1)):
                left = (p in overlap and member(later(q, d), J))
                right = (q in overlap and q in structure[I])
                if left != right:
                    natural = False
        active = overlap if natural else set()
        x, y, u, v = I
        w, z, r, s = J
        assert bool(active) == (w <= x+d < r <= u+d and z <= y+d < s <= v+d)
        return active

    tests = 0
    for I, J in product(boxes, repeat=2):
        width = max(min(a[2]-a[0], a[3]-a[1])//2 for a in (I, J))
        for d in range(7):
            A, B = allowed(I, J, d), allowed(J, I, d)
            success = True
            for box, first, second in ((I, A, B), (J, B, A)):
                success &= all((p in first and later(p, d) in second) == member(later(p, 2*d), box)
                               for p in structure[box])
            assert success == (min(width, dist(I, J)) <= d)
            tests += 1
    print(f"Individual rectangles: {tests} two-way naturality and return tests on the doubled grid.")


def capacities(clauses, k):
    variables = sorted({abs(t) for c in clauses for t in c})
    for ranks in product(range(k+1), repeat=len(variables)):
        u = dict(zip(variables, ranks))
        u.update({-v: k-u[v] for v in variables})
        if all(sum(u[t] for t in c) >= k for c in clauses):
            return u


def repeated_witness(clauses, k, u, groups=None):
    ordered, old = contiguous(clauses)
    if groups is not None:
        groups = groups + [(t, -t) for c in ordered[:len(clauses)] for t in c]
    system = box_system(ordered, groups=groups)
    R, P, Q, _, _ = system
    if groups is not None:
        audit(ordered, system)
    labels = set(range(k))
    sets = {t: set(range(r)) for t, r in u.items()}
    for original, clause in zip(clauses, ordered):
        start = 0
        for literal, slot in zip(original, clause):
            sets[slot] = {j % k for j in range(start, start+u[literal])}
            sets[-slot] = labels - sets[literal]
            start += u[literal]
        assert start >= k
    A, B = {}, {}
    if groups is None:
        groups = [(i, -i) for i in range(1, max(sets)+1)]
    for i, group in enumerate(groups, 1):
        middles = iter(range(k))
        for t in group:
            slots = [(t, j) for j in labels - sets[t]]
            slots.extend((("b", i), next(middles)) for _ in sets[t])
            assert len(slots) == k
            for j, x in enumerate(slots):
                A[t, j] = B[t, j] = {x: 1}
        assert next(middles, None) is None
    unrestricted = iter((y, j) for y in Q if isinstance(y, tuple) and y[0] == "new"
                        for j in range(k))
    for j in range(k):
        marked = {s for s in sets if j in sets[s]}
        assert all(marked.intersection(c) for c in ordered)
        left, right = lane(ordered, marked)
        for y in left:
            key = next(unrestricted) if isinstance(y, tuple) and y[0] == "new" else (y, j)
            assert key not in A
            A[key] = {(x, j): v for x, v in left[y].items()}
            B[key] = {(x, j): v for x, v in right[y].items()}
    assert next(unrestricted, None) is None
    Pk = {(x, j): p for x, p in P.items() for j in range(k)}
    Qk = {(y, j): q for y, q in Q.items() for j in range(k)}
    check_matrices(A, B, R, Pk, Qk)


def propagated(clauses, k):
    if k == 1:
        return next(truth_assignments(clauses), None) is not None
    while (literal := next((c[0] for c in clauses if len(c) == 1), None)) is not None:
        clauses = [tuple(t for t in c if t != -literal) for c in clauses if literal not in c]
        if () in clauses:
            return False
    return k % 2 == 0 or next(truth_assignments([c for c in clauses if len(c) == 2]), None) is not None


def check_repetitions():
    pairs = list(product((1, -1), (2, -2)))
    unit = [(1,), (-1,), (2,), (-2,)]
    triples = [(1, 1, 1), (-1, -1, -1), (1, 2, 2), (-1, -2, -2)]
    cases = list(product(pairs + unit + triples, repeat=3)) + [pairs]
    trials = witnesses = 0
    for formula in cases:
        for k in range(1, 7):
            assert (capacities(formula, k) is not None) == propagated(formula, k)
            trials += 1
    for formula in (pairs, triples[:2], [(1,), (2, -1)], [(1,), (-1,)]):
        for k in range(1, 7):
            u = capacities(formula, k)
            if u is not None:
                repeated_witness(formula, k, u)
                witnesses += 1
    formula, _ = occurrence_cycles(triples[:2])
    for k in (2, 3):
        repeated_witness(formula, k, capacities(formula, k))
        witnesses += 1
    print(f"{trials} integer-capacity tests. {witnesses} full signed/binary inverses after repetition.")


def grouped_solution(coeffs, inputs):
    k = sum(a*b for a, b in zip(coeffs, inputs))
    assert k > 0
    groups, clauses, values = [], [], {}
    indices = iter(range(1, 1000000))

    def binary(value):
        x = next(indices)
        groups.append((x, -x))
        values[x], values[-x] = value, k-value
        return x

    def add(x, y):
        z = binary(values[x]+values[y])
        p, q, r = next(indices), next(indices), next(indices)
        groups.append((p, q, r))
        values[p], values[q], values[r] = values[x], values[y], k-values[z]
        clauses.extend([(x, y, -z), (-x, p), (-y, q), (z, r)])
        return z

    outputs = []
    for d, value in zip(coeffs, inputs):
        x = current = binary(value)
        for digit in bin(d)[3:]:
            current = add(current, current)
            if digit == "1":
                current = add(current, x)
        assert values[current] == d*value
        outputs.append(current)
    total = outputs[0]
    for nxt in outputs[1:]:
        total = add(total, nxt)
    clauses.append((total,))
    assert values[total] == k
    assert all(sum(values[s] for s in group) == k for group in groups)
    assert all(sum(values[s] for s in c) >= k for c in clauses)
    repeated_witness(clauses, k, values, groups)


def check_monoids():
    checked = 0
    for k in range(1, 10):
        ternary = [(p, q, k-p-q) for p in range(k+1) for q in range(k+1-p)]
        for x, y, z in product(range(k+1), repeat=3):
            success = any(x+y+k-z >= k and k-x+p >= k and k-y+q >= k and z+r >= k
                          for p, q, r in ternary)
            assert success == (x+y == z)
            checked += 1
    cases = [((2,), (1,)), ((3,), (1,)), ((2, 3), (1, 1)), ((2, 3), (0, 2)),
             ((4, 5), (1, 0)), ((4, 5), (0, 1))]
    for coeffs, inputs in cases:
        grouped_solution(coeffs, inputs)
    print(f"Grouped capacities: {checked} exhaustive gate tests, {len(cases)} full inverse pairs.")


def rank(vectors):
    reduced = {}
    for v in vectors:
        while v:
            bit = v.bit_length()
            if bit not in reduced:
                reduced[bit] = v
                break
            v ^= reduced[bit]
    return len(reduced)


def disk(rects):
    n = len(rects)
    grades = {(t, i): (0, 0) for i in range(n+1) for t in ("A", "E")}
    triangles = []
    for i, (x, y, u, v) in enumerate(rects):
        grades.update({("D", i): (u, v), ("B", i): (u, y),
                       ("V", i): (x, y), ("C", i): (x, v)})
        loop = [("A", i), ("E", i), ("B", i), ("V", i), ("C", i),
                ("E", i+1), ("A", i+1)]
        triangles.extend((a, b, ("D", i)) for a, b in zip(loop, loop[1:]+loop[:1]))
    return grades, triangles


def components(vertices, edges):
    labels = {v: i for i, v in enumerate(sorted(vertices))}
    for edge in edges:
        a, b = sorted(edge)
        x, y = sorted((labels[a], labels[b]))
        labels = {v: (x if j == y else j) for v, j in labels.items()}
    return labels


def check_pl():
    # Test two orderings of five rectangles, including simultaneous events.
    rects = [(1, 2, 5, 5), (2, 0, 3, 4), (0, 0, 2, 1),
             (3, 1, 4, 6), (1, 2, 5, 5)]
    grades, triangles = disk(rects)
    other, _ = disk(rects[::-1])
    assert max(dist(grades[v], other[v]) for v in grades) == max(
        dist(x, y) for x, y in zip(rects, rects[::-1]))
    edges = {frozenset(edge) for triangle in triangles for edge in combinations(triangle, 2)}
    assert len(grades) == 6*len(rects)+2 and len(triangles) == 7*len(rects)
    assert max(sum(v in e for e in edges) for v in grades) == 7
    for a, b in edges:
        assert min(delta(grades[a], grades[b]), delta(grades[b], grades[a])) <= 0
    samples = {}
    for p in product(range(-1, 8), repeat=2):
        active = {v for v, grade in grades.items() if delta(p, grade) <= 0}
        live = {i for i, (x, y, u, w) in enumerate(rects) if x <= p[0] < u and y <= p[1] < w}
        eidx = {e: 1 << j for j, e in enumerate(e for e in edges if e <= active)}
        tri = [t for t in triangles if set(t) <= active]
        labels = components(active, eidx)
        b0 = len(set(labels.values()))
        b2 = len(tri) - rank(sum(eidx[frozenset(e)] for e in combinations(t, 2)) for t in tri)
        b1 = b0 + b2 - len(active) + len(eidx) - len(tri)
        assert b2 == b1 == 0
        assert b0 == bool(active) + len(live)
        if active:
            base = labels["A", 0]
            assert {v for v in active if labels[v] != base} == {("V", i) for i in live}
        samples[p] = labels, live
    arrows = 0
    for p, (labels, live) in samples.items():
        for q, (target, final) in samples.items():
            if delta(q, p) > 0:
                continue
            if labels:
                for i in live:
                    assert (target["V", i] != target["A", 0]) == (i in final)
            arrows += 1
    # An affine edge with incomparable endpoints has a sloping birth boundary.
    edge_tests = 0
    for i, j in product(range(-1, 12), repeat=2):
        x, y = Fraction(i, 10), Fraction(j, 10)
        segment = max(0, 1-y) <= min(1, x)
        assert segment == (x >= 0 and y >= 0 and x+y >= 1)
        if x == y == Fraction(1, 2):
            assert segment and x < 1 and y < 1
        edge_tests += 1
    print(f"PL disk: {len(samples)} levels, {arrows} component maps. {edge_tests} slanted-edge tests.")


if __name__ == "__main__":
    check_small()
    check_boundaries()
    check_reference()
    check_repetitions()
    check_monoids()
    check_pl()
    count = 0
    for n in (1, 2, 4, 8):
        for perm in permutations(range(n)):
            assert routing(perm) == list(perm)
            count += 1
    print(f"Checked all {count} switch routings through eight wires.")
    check_layers()
    check_chords()

