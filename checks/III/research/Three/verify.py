"""Finite checks for Three.tex.  Run python -B verify.py with assertions enabled.

An independent replay of the short path lemma uses exact strict difference bounds.  Other checks
are regression tests, including all rectangular product entries on true inputs,
all allowed and forbidden comparisons on both true and false inputs, and the
small-rank witness at both endpoints of its affine range.
"""
from itertools import combinations, permutations, product
from collections import Counter

if not __debug__:
    raise SystemExit("Enable Python assertions")
AX = range(3)


def rot(point, group):
    return tuple(point[(i - group) % 3] for i in AX)


def delta(u, v):
    """Maximum increase on u -> v. It may be negative."""
    return max(b - a for a, b in zip(u, v))


def distance(u, v):
    return max(abs(b - a) for a, b in zip(u, v))


def surviving_word(length, end, letter, bad, far):
    """Weak or strict bounds, in units of one third.

    Encode a weak bound b by 2*b, a strict bound b by 2*b-1.
    Composition takes the sum and restores 1 when both are strict.
    A bound of INF means no known path.
    """
    n, inf = 6 + length, 100000
    arrows = [(i, (i + 1) % 6, i // 2) for i in range(6)]
    path = list(range(6, n)) + [2 * end + 1]
    arrows += list(zip(path, path[1:], letter))
    possible_far = set()
    for axis in AX:
        d = [[0 if i == j else inf for j in range(n)] for i in range(n)]
        for i, j, lab in arrows:
            d[i][j] = min(d[i][j], -11 if lab == axis else 6)
        d[1][6] = min(d[1][6], (6, 10, 10)[axis])
        if axis == bad:
            d[1][6] = min(d[1][6], 2)
        if axis == far:
            d[1][6] = min(d[1][6], -11)
        for k in range(n):
            for row in d:
                a = row[k]
                if a == inf:
                    continue
                for j, b in enumerate(d[k]):
                    if b != inf:
                        row[j] = min(row[j], a + b + (a & b & 1))
            if any(row[i] < 0 for i, row in enumerate(d)):
                return False
        for s in range(0, n, 2):
            for h in range(1, n, 2):
                if max(d[s][h], d[h][s]) > 10:
                    possible_far.add((s, h))
    return len(possible_far) == ((n + 1) // 2) * (n // 2)


def check_paths():
    count = 0
    keep = []
    for n in (1, 3, 5):
        for j, bad, far in product(AX, (1, 2), AX):
            for lab in product(AX, repeat=n):
                count += 1
                if surviving_word(n, j, lab, bad, far):
                    keep.append((n, j, "".join(map(str, lab)), bad, far))
    assert count == 4914
    assert keep == [(5, 0, "20011", 2, 2), (5, 0, "21100", 2, 2)]
    print("Short paths", count, "configurations, survivors", keep)
    words = []
    for w in product(AX, repeat=6):
        if any(w.count(i) != 2 for i in AX):
            continue
        if any(len({w[i], w[i-1], w[i-2]}) == 3 for i in range(6)):
            continue
        assert all(w[i] in (w[i-1], w[(i+1) % 6]) for i in range(6))
        words.append(w)
    assert len(words) == 12
    print("Six-cycle words", len(words))


def check_graphs():
    """All oriented graphs on five vertices, with no loops or two-cycles."""
    n = 5
    pairs = list(combinations(range(n), 2))
    bit = {(i, j): 1 << (n * i + j) for i in range(n) for j in range(n)}
    cycles = []
    for k in (3, 4, 5):
        for c in permutations(range(n), k):
            if c[0] != min(c):
                continue
            mask = sum(bit[c[i - 1], a] for i, a in enumerate(c))
            cycles.append((k, mask, c))
    edges = [(0, bit[i, j], bit[j, i]) for i, j in pairs]
    seen = kept = 0
    for choice in product(*edges):
        seen += 1
        mask = sum(choice)
        if any(k > 3 and m & mask == m for k, m, c in cycles):
            continue
        tri = [c for k, m, c in cycles if k == 3 and m & mask == m]
        if tri:
            kept += 1
            assert set.intersection(*map(set, tri))
    print("Oriented graphs", seen, "cyclic with only triangular cycles", kept)


def row_dot(u, v):
    return sum(a * v.get(i, 0) for i, a in u.items())


def check_six(a, b):
    """Scale the rank-six example by b, with t = a/b."""
    assert b <= a and 3 * a <= 5 * b
    d, p, q = ([key + str(i) for i in AX] for key in "DPQ")
    X, Y, A, B = {}, {}, {}, {}
    for i in AX:
        X[d[i]] = rot((2 * a - 2 * b, 0, 0), i)
        X[p[i]] = rot((a - b, 2 * a - 2 * b, b - a), i)
        Y[q[i]] = rot((2 * a - b, 2 * b - a, -b), i)
        A[q[i]] = {d[i]: 1, p[i-1]: 1}
        B[q[i]] = {d[i]: 1, d[(i+1) % 3]: -1, p[i]: 1}
    Y["K"] = (b,) * 3
    A["K"] = {u: 1 for u in d}
    B["K"] = {d[2]: 1, p[1]: -1}
    for i in (0, 1):
        y = "E" + str(i)
        Y[y] = (2 * b - a,) * 3
        A[y] = {d[i-1]: 1, p[i-2]: 1, p[i-1]: -1}
        B[y] = {d[i]: 1, p[i-1]: -1, d[2]: -1, p[1]: 1}
    for y, z in product(Y, repeat=2):
        assert row_dot(A[y], B[z]) == (y == z)
    for x, z in product(X, repeat=2):
        assert sum(B[y].get(x, 0) * A[y].get(z, 0) for y in Y) == (x == z)
    entry_max = {}
    for y in Y:
        u = max(delta(X[x], Y[y]) for x in A[y])
        v = max(delta(Y[y], X[x]) for x in B[y])
        assert max(u, v) <= b
        assert entry_max.setdefault(y[0], (u, v)) == (u, v)
    if (a, b) == (1, 1):
        assert entry_max == {"Q": (1, 1), "K": (1, -1), "E": (1, -1)}
    if (a, b) == (5, 3):
        assert entry_max == {"Q": (3, 3), "K": (3, 1), "E": (3, 3)}
    assert Y[q[0]][0] - max(u[0] for u in X.values()) == b
    assert max(distance(x, z) for x in X.values() for z in X.values()) == 3 * (a - b)
    assert max(distance(x, z) for x in Y.values() for z in Y.values()) == 2 * a
    assert min(max(distance(x, y) for x, y in zip(X.values(), perm))
               for perm in permutations(Y.values())) == a
    print("Rank six", (a, b), "entry maxima", entry_max, "720 assignments")


def ordered(cnf, n):
    flat = sum(cnf, ())
    if not all(i in flat and -i in flat and flat.count(i) + flat.count(-i) <= 3
               for i in range(1, n + 1)):
        return False
    for sign in (-1, 1):
        seq = [j for c in cnf for j in sorted((sign * k for k in c if sign * k > 0),
                                             reverse=True)]
        if seq != sorted(seq, reverse=True):
            return False
    return True


def inputs():
    for n in (1, 2):
        choices = product(*[(0, -i, i) for i in range(1, n + 1)])
        clauses = [tuple(v for v in a if v) for a in choices if any(a)]
        for count in range(2, 5):
            for cnf in product(clauses, repeat=count):
                if ordered(cnf, n):
                    yield cnf, n
    for cnf in (
        ((3, 2), (1, -3), (-2, -1)),
        ((3, 2, 1), (-3, -2, -1)),
        ((3,), (3, 2), (-3, 1), (-2, -1)),
        ((4, 3), (2, 1), (-4, -3), (-2, -1)),
        ((4, 3), (-4, 3), (-4, 2, 1), (-3, -2), (-1,)),
        ((5, 4, 3), (-5, 3), (2, 1, -5), (-4, -3), (-2, -1)),
    ):
        n = max(map(abs, sum(cnf, ())))
        assert ordered(cnf, n)
        yield cnf, n


def transform(cnf, n0):
    seq, clauses, occurrences = [], [], {}
    red = set(range(1, n0 + 1))
    for c in cnf:
        new = []
        for k in sorted(c, key=lambda x: (x < 0, -abs(x))):
            t = n0 + 1 + len(seq)
            seq.append(t)
            new.append(t)
            occurrences.setdefault(k, []).append(t)
            if k > 0:
                red.add(t)
        clauses.append(tuple(new))
    n = n0 + len(seq)
    for i in range(1, n0 + 1):
        for s in (i, -i):
            for t in reversed(occurrences[s]):
                clauses.append((-t, s))
                seq.append(-t)
            seq.append(s)
    assert set(seq) == {s for i in range(1, n + 1) for s in (i, -i)}
    assert len(seq) == 2 * n
    return clauses, seq, red, occurrences


def key_data(clauses, seq, red):
    n, m = len(seq) // 2, len(clauses)
    L = 4 * (m + n + 1)
    I, J = range(1, n + 1), range(1, m + 1)
    pos = {s: seq.index(s) + 1 for s in seq}
    endpoints = {s: [c for c in J if s in clauses[c-1]] for s in seq}
    left = {s: min(a) for s, a in endpoints.items()}
    right = {s: max(a) for s, a in endpoints.items()}
    depth = {}
    for i in I:
        a, b = sorted((pos[i], pos[-i]))
        depth[i] = 0
        for j in I:
            if (i in red) != (j in red):
                continue
            c, d = sorted((pos[j], pos[-j]))
            assert not (a < c < b < d)
            depth[i] += (c < a < b < d)
    X, Y = {}, {}
    lo = lambda value: (1, value)
    hi = lambda value: (-1, value)
    skip = (0, 0)
    for s in seq:
        assert endpoints[s] == list(range(left[s], right[s] + 1))
        assert all(right[s] <= right[t] for t in seq[pos[s]:])
        if abs(s) not in red:
            assert all(left[s] >= left[t] for t in seq[:pos[s]])
        u, v = (sum(a[s] == a[t] for t in seq[:pos[s]]) for a in (left, right))
        assert 1 <= min(u, v) <= max(u, v) <= 3
        x, y, z = -pos[s], 80 * L + 4 * (left[s]-1) + u, -80 * L + 4 * right[s] + v
        X["a", s] = x, y, z
        X["b", s] = ((x, depth[abs(s)], z) if abs(s) in red else
                      (x, y, -90 * L + depth[abs(s)]))
        Y["S", s] = tuple(map(hi, (x, y, z)))
    for i in I:
        Y["G", i] = tuple(hi(max(pair)) for pair in zip(X["b", i], X["b", -i]))
    for c in J:
        X["J", c] = 20 * L, -40 * L, -40 * L
        Y["K", c] = (lo(-40 * L),) * 3
        for j in range(1, c):
            if set(clauses[j-1]).intersection(clauses[c-1]):
                X["W", j, c] = 10 * L, 80 * L + 4 * c, -80 * L + 4 * j
        for g in AX:
            X["D", g, c] = rot((60 * L - c, -30 * L - c, -30 * L - c), g)
            if g:
                X["P", g, c] = rot((0, 75 * L, -65 * L), g)
            mid = (hi(80 * L + 4 * c), lo(-80 * L + 4 * c), skip)[g]
            Y["Q", g, c] = rot((lo(60 * L - c), mid, hi(-30 * L - c)), g)
    assert len(Y) == 4 * m + 3 * n
    assert 6 * m + 4 * n <= len(X) <= 9 * m + 4 * n
    for k in range(len(X) - len(Y)):
        Y["new", k] = (skip,) * 3
    return X, Y, left, right, L


def coordinate_lists(X, Y, L, R):
    N = len(X)
    numeric = {i: [] for i in X | Y}
    for a in AX:
        items = []
        for i, key in X.items():
            tag = 0
            if i[0] == "J" and a:
                tag = 2 * (i[1] if a == 1 else -i[1])
            items.append(((0, key[a], tag, i), i, 0))
        for i, tests in Y.items():
            sign, value = tests[a]
            tag = -sign
            if i[0] == "K" and a:
                tag = 2 * (i[1] if a == 1 else -i[1]) + 1
            items.append(((int(not sign), value, tag, i), i, sign))
        rank = -1
        oldid = None
        for key, i, sign in sorted(items):
            if i == ("D", 0, 1) and a == 0:
                assert oldid == ("Q", 0, 1) and key[1] == 60 * L - 1
            else:
                rank += 1
            val = R if R < 2 * N and key[0] else rank + sign * R
            numeric[i].append(val + R)
            oldid = i
        values = [p[a] for p in numeric.values()]
        if R >= 2 * N:
            assert len(set(values)) == 2 * N
        assert min(values) >= 0 and max(values) < 2 * R + 2 * N <= 4 * R
        inner = [numeric[i][a] for i in X]
        assert max(inner) - min(inner) < 2 * N
    return numeric


def expected(x, y, red, left, right):
    k, i = x[:2]
    if y[0] == "new":
        return True, True
    if y[0] == "S":
        return True, k in ("a", "b") and i == y[1]
    if y[0] == "G":
        return True, k == "b" and abs(i) == y[1]
    if y[0] == "K":
        return k == "D", True
    _, g, c = y
    if k == "D":
        return i == g and x[2] <= c, i in (g, (g + 1) % 3) and x[2] >= c
    if k == "P":
        return g == (i + 1) % 3, g == i
    if k == "J":
        return False, g in (0, 2)
    if k == "W":
        return g == 1 and c <= i, g == 0 and c >= x[2]
    if k == "a":
        return g == 1 and c <= right[i], g == 0 and c >= left[i]
    assert k == "b"
    return False, g == 0 and (abs(i) in red or c >= left[i])


def parity_check(val, keys, tests, clauses, R, totals):
    N = len(keys)
    assignments = [dict(), dict()]
    for y in tests:
        if y[0] == "Q":
            _, g, c = y
            assignments[1][y] = ("D", g, c)
            if g == 1:
                # Replaced clauses have only positive symbols. Link starts negative.
                assignments[0][y] = ("a", clauses[c-1][0])
            else:
                assignments[0][y] = ("D", g, c)
        elif y[0] == "K":
            assignments[0][y] = ("D", 1, y[1])
            assignments[1][y] = ("J", y[1])
        elif y[0] == "S":
            assignments[1][y] = ("a", y[1])
        elif y[0] == "G":
            assignments[1][y] = ("b", y[1])
    for i, f in enumerate(assignments):
        f.update(zip(tests.keys() - f.keys(), keys.keys() - set(f.values())))
        assert len(f) == len(set(f.values())) == N
        for y, x in f.items():
            assert (delta(val[y], val[x]) if i else delta(val[x], val[y])) <= R
    lists = [[val[i] for i in keys] + [[8 * R] * 3],
             [val[i] for i in tests] + [[9 * R] * 3]]
    replicas = [[], []]
    for beta in product((0, 1), repeat=3):
        for i in range(2):
            for p in lists[(i + sum(beta)) % 2]:
                replicas[i].append(tuple(x + 16 * R * y for x, y in zip(p, beta)))
    assert all(len(set(row)) == 8 * (N + 1) for row in replicas)
    for j in AX:
        hist = [Counter(p[:j] + p[j+1:] for p in row) for row in replicas]
        assert hist[0] == hist[1]
        totals["projection_pairs"] += 1
    assert sum(max(u) <= 8 * R for u in replicas[0]) == N + 1
    assert sum(max(u) < 9 * R for u in replicas[1]) == N
    totals["slice_tests"] += 1


def check_geometry(keys, tests, L, red, left, right, totals, clauses):
    N = len(keys)
    allowed = {y: [set(), set()] for y in tests}
    for y in tests:
        for x in keys:
            fw, rv = expected(x, y, red, left, right)
            if fw:
                allowed[y][0].add(x)
            if rv:
                allowed[y][1].add(x)
    for R in (N + 2, 2 * N, 1 << (3 * N).bit_length()):
        val = coordinate_lists(keys, tests, L, R)
        totals["comparisons"] += 2 * N * N
        for x, y in product(keys, tests):
            p, q = val[x], val[y]
            assert (delta(p, q) <= R) == (x in allowed[y][0]), (x, y, R, p, q)
            assert (delta(q, p) <= R) == (x in allowed[y][1]), (x, y, R, p, q)
        assert delta(val["D", 0, 1], val["Q", 0, 1]) == R
        restricted = [y for y in tests if y[0] in ("Q", "K")]
        neighbours = set().union(*(allowed[y][0] & allowed[y][1] for y in restricted))
        assert len(neighbours) < len(restricted)
        match = {}
        for y in tests:
            if y[0] == "Q":
                match[y] = ("D", *y[1:])
                assert allowed[y][0] & allowed[y][1] == {match[y]}
            if y[0] == "K":
                match[y] = ("J", y[1])
            if y[0] == "S":
                match[y] = ("a", y[1])
            if y[0] == "G":
                match[y] = ("b", y[1])
        match.update(zip(tests.keys() - match.keys(), keys.keys() - set(match.values())))
        assert len(match) == len(set(match.values())) == N
        assert max(distance(val[y], val[x]) for y, x in match.items()) == R + 1
        totals["matchings"] += 1
        if R == 2 * N:
            parity_check(val, keys, tests, clauses, R, totals)
    return allowed


def rectangular(truth, chosen):
    A, B = {}, {}
    for u in truth:
        for y, x in ((("S", u), ("b", u)), (("S", -u), ("a", -u)),
                     (("G", abs(u)), ("b", -u))):
            A[y], B[y] = {x: 1}, {x: 1}
    cols = range(1, len(chosen))
    for c in cols:
        for group in AX:
            y = ("Q", group, c)
            d = ("D", group, c)
            A[y], B[y] = {d: 1}, {d: 1}
        A["Q", 2, c]["P", 1, c] = 1
        A["Q", 0, c]["P", 2, c] = 1
        A["Q", 1, c]["a", chosen[c]] = 1
        B["Q", 0, c]["a", chosen[c]] = 1
        B["Q", 1, c]["D", 2, c] = -1
        B["Q", 1, c]["P", 1, c] = 1
        A["K", c] = {("D", 1, c): 1, ("D", 2, c): 1}
        B["K", c] = {("D", 2, c): 1, ("P", 1, c): -1}
    for c in cols:
        same = [j for j in cols if chosen[j] == chosen[c] and j >= c]
        for j in same:
            B["Q", 0, c]["D", 1, j] = -1
            A["K", j]["D", 0, c] = 1
            if j > c:
                A["Q", 1, c]["W", c, j] = 1
                B["Q", 0, j]["W", c, j] = -1
        for j, coeff in zip(same, (1, -1)):
            B["Q", 2, c]["D", 0, j] = -coeff
            B["Q", 2, c]["P", 2, j] = coeff
    return A, B


def check_square(X, A, B):
    """Complete over Z by unit row reduction and verify both square products."""
    rows = [dict(row) for row in A.values()]
    pivots = {}
    while rows:
        k, j = next((k, j) for k, r in enumerate(rows)
                    for j in r if abs(r[j]) == 1)
        pivot = rows.pop(k)
        pivot = {i: c * pivot[j] for i, c in pivot.items()}
        for r in rows + list(pivots.values()):
            f = r.get(j, 0)
            if not f:
                continue
            for key, z in pivot.items():
                r[key] = r.get(key, 0) - f * z
                if not r[key]:
                    del r[key]
        pivots[j] = pivot
    free = set(X) - pivots.keys()
    AA, BB = A.copy(), B.copy()
    for j in free:
        # Column j of a kernel basis with free-coordinate restriction I.
        col = {j: 1}
        for key, row in pivots.items():
            if j in row:
                col[key] = -row[j]
        BB["extra", j] = col
        # Row j of I - BA, dual on ker A and zero on im B.
        row = {j: 1}
        for i, u in A.items():
            for x, v in u.items():
                row[x] = row.get(x, 0) - B[i].get(j, 0) * v
        AA["extra", j] = {k: v for k, v in row.items() if v}
    assert len(BB) == len(AA) == len(X)
    for i, j in product(AA, repeat=2):
        assert row_dot(AA[i], BB[j]) == (i == j)
    rows_B = {x: {j: b[x] for j, b in BB.items() if x in b} for x in X}
    cols_A = {x: {j: a[x] for j, a in AA.items() if x in a} for x in X}
    for x, y in product(X, repeat=2):
        assert row_dot(rows_B[x], cols_A[y]) == (x == y)
    return len(free)


def verify_formula(cnf, n0, totals):
    clauses, seq, red, occurrence = transform(cnf, n0)
    X, Y, left, right, L = key_data(clauses, seq, red)
    allowed = check_geometry(X, Y, L, red, left, right, totals, clauses)
    totals["formulae"] += 1
    solved = False
    for base in product(*[(i, -i) for i in range(1, n0 + 1)]):
        pos = set(base)
        for s, fresh in occurrence.items():
            pos.update(t if s in pos else -t for t in fresh)
        selections = [set(c).intersection(pos) for c in clauses]
        assert all(selections) == all(set(c).intersection(base) for c in cnf)
        for choice in product(*selections):
            A, B = rectangular(pos, (None,) + choice)
            assert A.keys() == B.keys() == {y for y in Y if y[0] != "new"}
            for i in A:
                assert A[i].keys() <= allowed[i][0] and B[i].keys() <= allowed[i][1]
                for j in B:
                    assert row_dot(A[i], B[j]) == (i == j)
            if not solved:
                assert check_square(X, A, B) == len(X) - len(A)
                totals["square_inverse_pairs"] += 1
            solved = True
            totals["rectangular_products"] += 1
            totals["integer_equations"] += len(A) ** 2
    if not solved:
        totals["unsatisfiable"] += 1
    # On small inputs, independently enumerate every assignment of the link variables.
    n = len(seq) // 2
    if n <= 10:
        extended = any(all(any(((mask >> (abs(s)-1)) & 1) == (s > 0) for s in clause)
                           for clause in clauses) for mask in range(1 << n))
        assert extended == solved
        totals["truth_equivalences"] += 1



def check_levels():
    tests = 0
    for count in (1, 2, 3):
        for p in combinations(range(8), count):
            for radius in range(5):
                q = tuple(range(p[0] - radius, p[-1] + radius + 1))
                step = 1 if p[-1] - p[0] <= 2 * radius else 2
                newp = [step * i for i in range(count)]
                for y in q:
                    if not any(abs(y - x) <= radius for x in p):
                        continue
                    old = [(y <= x + radius, x <= y + radius) for x in p]
                    assert any(old == [(z <= x + 1, x <= z + 1) for x in newp]
                               for z in range(-1, max(newp) + 2))
                    tests += 1
    print("One-axis level comparisons", tests)
    count = 0
    for radius in range(2, 11):
        for eps in range(1, radius):
            for width in range(3 * eps):
                for p in range(width + 1):
                    pp = p // eps
                    for q in range(-radius, width + radius + 1):
                        if q < width - radius - eps:
                            qq = (q + radius) // eps - 1
                        elif q > radius + eps:
                            qq = (q - radius) // eps + 1
                        else:
                            qq = 1
                        assert 0 <= pp <= 2 and -1 <= qq <= 3
                        assert q > p + radius or qq <= pp + 1
                        assert p > q + radius or pp <= qq + 1
                        assert abs(q - p) <= radius + eps or abs(qq - pp) >= 2
                        count += 1
    print("Diameter rounding checks", count)


def check_erasure():
    """Test all local inequalities at nondecreasing entries.

    The upper bounds and nonnegative sum imply every difference is at least -2
    and at most 1 after negating the source version, so this grid suffices.
    """
    zero = (0, 0, 0)
    b = [rot((-2, 1, 1), i) for i in AX]
    for i in AX:
        for k in range(1, 4):
            d = rot((-k, 0, 0), i)
            possible = [u for u in product(range(-2, 2), repeat=3)
                        if sum(u) >= 0 and distance(u, zero) >= 2 and delta(d, u) <= 1]
            assert possible == [b[i]]
            for j, ell in product(AX, range(1, 4)):
                if i == j:
                    continue
                for a in product(range(-2, 2), repeat=3):
                    if sum(a) >= 0 and distance(a, zero) >= 2:
                        assert not all(a[t] + k * (t == i) + ell * (t == j) <= 1 for t in AX)
    count = survivors = 0
    for length in (6, 12, 18, 24, 30, 36):
        for first in AX:
            for start in (0, 1):
                # states store the last two labels, the second, and totals of 0 and 1
                states = Counter({((first,), None, int(first == 0), int(first == 1)): 1})
                def permitted(letters, a, k):
                    if len(set(letters + (a,))) == 3:
                        return False
                    return letters[-1] != a or (start + k) % 2 != (a == 2)
                for k in range(1, length):
                    nxt = Counter()
                    for (letters, second, n0, n1), mult in states.items():
                        for a in AX:
                            if not permitted(letters, a, k):
                                continue
                            c0, c1 = n0 + (a == 0), n1 + (a == 1)
                            if max(c0, c1, k + 1 - c0 - c1) > length // 3:
                                continue
                            key = ((letters[-1], a), a if k == 1 else second, c0, c1)
                            nxt[key] += mult
                    states = nxt
                for (letters, second, n0, n1), mult in states.items():
                    count += mult
                    if (permitted(letters, first, length)
                            and permitted((letters[-1], first), second, length + 1)):
                        survivors += mult
    assert survivors == 0
    print("Unmarked balanced linear words through length 36", count,
          "surviving cyclically", survivors)


def check_changes():
    """Use explicit integral inverse pairs on two copies of a six-cycle.

    The selected sets have combined size N here. They are deliberately tight.
    The check exercises the erasures and all products in the *original* bases.
    """
    q = [(4, 2, 0), (0, 4, 2), (2, 0, 4)]
    p = [(2, 3, 1), (1, 2, 3), (3, 1, 2)]
    S = q + [tuple(c + r for c, r in zip(v[::-1], (2, 1, -3))) for v in p]
    H = p + [tuple(c + r for c, r in zip(v[::-1], (2, 1, -3))) for v in q]
    m = len(S)
    assert all(distance(u, v) >= 2 for u in S for v in H)
    def mul(A, B):
        columns = list(zip(*B))
        return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in A]
    def plus(A, B, sign=1):
        return [[u + sign*v for u, v in zip(r, s)] for r, s in zip(A, B)]
    def eye(n):
        return [[int(i == j) for j in range(n)] for i in range(n)]
    def stack(C, D):
        return ([r + s for r, s in zip(C, eye(m))] +
                [r + [-x for x in s] for r, s in zip(plus(eye(m), mul(D, C), -1), D)])
    def mask(X, Y):
        return [[(i+j+1) * int(delta(x, y) <= 1) for j, x in enumerate(X)]
                for i, y in enumerate(Y)]
    tests = erased = 0
    n = 2*m
    for flip in (False, True):
        C, D = mask(H, S), mask(S, H)
        A, B = stack(C, D), stack(D, C)
        X = H + [tuple(x-1 for x in s) for s in S]
        Y = S + [tuple(y-1 for y in h) for h in H]
        if flip:
            A, B = [[*r] for r in zip(*B)], [[*r] for r in zip(*A)]
            X, Y = [[tuple(-x for x in p) for p in row] for row in (X, Y)]
        assert mul(A, B) == mul(B, A) == eye(n)
        for a, b in product(range(n), repeat=2):
            assert not A[b][a] or delta(X[a], Y[b]) <= 1
            assert not B[a][b] or delta(Y[b], X[a]) <= 1
        for labels in product((0, 1), repeat=3):
            if len(set(labels)) != 2:
                continue
            AA, BB = [list(r) for r in A], [list(r) for r in B]
            T = [[0] * n for _ in range(n)]
            W = [[0] * n for _ in range(n)]
            for i, j in product(range(m), repeat=2):
                T[i][j+m] = A[i][j]
                T[i+m][j] = B[i][j]
            for axis, middle in enumerate(labels):
                inc = rot((-2, 1, 1), axis)
                src, other, U, Z = (Y, X, AA, BB) if middle else (X, Y, BB, AA)
                for k, center in enumerate(other[:m]):
                    ii = [i for i, u in enumerate(src[:m])
                          if tuple(a-b for a, b in zip(u, center)) == inc]
                    jj = [j for j, v in enumerate(src[:m])
                          if tuple(a-b for a, b in zip(center, v)) == inc]
                    for i, j in product(ii, jj):
                        a, b, h = i + (1-middle)*m, j + (1-middle)*m, k + middle*m
                        W[a][b] += T[a][h] * T[h][b]
                        for d, point in enumerate(other[m:], m):
                            if delta(src[j], point) <= 1 and delta(point, src[i]) <= 1:
                                if point[axis] < center[axis]:
                                    erased += int(bool(Z[d][j]))
                                    Z[d][j] = 0
                                else:
                                    assert point[axis] > center[axis]
                                    erased += int(bool(U[i][d]))
                                    U[i][d] = 0
            # Rows and columns of H are converted back from Y into X coordinates.
            rows = AA[:m] + mul(BB[:m], A)
            cols = [r[:m] + s[:m] for r, s in zip(BB, mul(B, AA))]
            assert mul(rows, cols) == plus(plus(eye(n), T), W)
            tests += 1
    print("Two-basis evaluation matrices", tests, "nonzero erasures", erased)


def check_walk_inverse():
    """Exact signed walk expansion on a triangular lattice with many cycles."""
    b = [rot((-2, 1, 1), i) for i in AX]
    for side_rule in (0, 1, 2):
        # Distinct points on this lattice are separated in the sup norm by >= 2.
        pts = {}
        for x, y in product(range(-5, 6), repeat=2):
            p = tuple(x * b[0][k] + y * b[1][k] for k in AX)
            pts[p] = ((x * x + 2 * x * y + y * y + x + 3 * y) % 7 < 3,
                      (x + 2 * y) % 3 == 0, (x % 3 == 0) ^ (y % 3 == 0))[side_rule]
        nodes = list(pts)
        n = len(nodes)
        T, W = [dict() for _ in nodes], [dict() for _ in nodes]
        for j, p in enumerate(nodes):
            for k, v in enumerate(b):
                q = tuple(x + y for x, y in zip(p, v))
                if q in pts and pts[p] != pts[q]:
                    i = nodes.index(q)
                    T[i][j] = (-1 if (i + j) % 2 else 1) * (1 + (i + 2 * j) % 3)
        for i, r in enumerate(nodes):
            for k in T[i]:
                q = nodes[k]
                for j in T[k]:
                    p = nodes[j]
                    if all(x + z == 2 * y for x, y, z in zip(p, q, r)):
                        label = b.index(tuple(y - x for x, y in zip(p, q)))
                        if pts[q] == (label == 2):
                            W[i][j] = W[i].get(j, 0) + T[i][k] * T[k][j]
        def scaled_add(out, alpha, src):
            for j, a in src.items():
                out[j] = out.get(j, 0) + alpha * a
                if not out[j]:
                    del out[j]
        # Compute coefficients of (I+zT+z^2W)^(-1) directly.
        prev = [dict() for _ in nodes]
        cur = [{i: 1} for i in range(n)]
        total = [dict(row) for row in cur]
        for m in range(1, sum(map(len, T)) + 4):
            nxt = [dict() for _ in nodes]
            for i, row in enumerate(nxt):
                for k, a in T[i].items():
                    scaled_add(row, -a, cur[k])
                for k, a in W[i].items():
                    scaled_add(row, -a, prev[k])
                scaled_add(total[i], 1, row)
            prev, cur = cur, nxt
            if not any(cur) and not any(prev):
                break
        assert not any(cur) and not any(prev)
        for i, row in enumerate(total):
            out = row.copy()
            for k, a in T[i].items():
                scaled_add(out, a, total[k])
            for k, a in W[i].items():
                scaled_add(out, a, total[k])
            assert out == {i: 1}
        print("Walk inverse", n, "vertices", sum(map(len, T)), "arrows",
              sum(map(len, W)), "marked pairs, two zero coefficients by degree", m)


if __name__ == "__main__":
    check_erasure()
    check_walk_inverse()
    check_changes()
    check_levels()
    check_paths()
    check_graphs()
    for a, b in ((1, 1), (7, 6), (3, 2), (5, 3)):
        check_six(a, b)
    totals = Counter()
    for formula, old_n in inputs():
        verify_formula(formula, old_n, totals)
    print(dict(totals))
    print("All checks passed")

