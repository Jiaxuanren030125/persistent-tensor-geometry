"""Finite checks for the four-coordinate reduction in REPORT.md. Standard Python only."""
from itertools import permutations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def contiguous(cnf):
    # Each selected occurrence implies the original signed literal.
    k = max(abs(t) for clause in cnf for t in clause)
    old, links = [], []
    for c in cnf:
        row = []
        for t in c:
            k += 1
            row.append(k)
            links.append((-k, t))
        old.append(tuple(row))
    return old + sorted(links, key=lambda pair: pair[1])


def solve(cnf):
    n = max(abs(v) for c in cnf for v in c)
    return next((set(lits) for lits in product(*[(i, -i) for i in range(1, n+1)])
                 if all(set(c).intersection(lits) for c in cnf)), None)


def construct(cnf):
    n, m = max(abs(v) for c in cnf for v in c), len(cnf)
    N, P, H = 3*n+2*m+3, 3*n+2, m+5
    R, D = N+2, P+m+1
    C = range(1, m+1)
    slots = {"e": (1, D+1, H, 2), "f": (1, D+1, 0, 3), "d": (D, D, 2, 2)}
    bounds = {0: (1-2*R, 0, 2, 2), "*": (0, D+1, 0, 2-2*R)}
    # Expected masks are independent of the endpoint predicates.
    ma = {0: {"e", "d"}, "*": {"e", "f"}}
    mb = {0: {"e", "f"}, "*": {"e", "d"}}
    middle = {("b", i) for i in range(1, n+1)}
    for i in range(1, n+1):
        b = ("b", i)
        slots[b] = (3*i, P+1-3*i, 0, 0)
        mb["*"].add(b)
        for s, j in ((i, 3*i-1), (-i, 3*i+1)):
            hits = [c for c in C if s in cnf[c-1]]
            if hits:
                assert hits == list(range(min(hits), max(hits)+1))
                z, w = 3+min(hits), 3+m-max(hits)
            else:
                z = w = H-1
            slots[s] = (j, P+1-j, z, w)
            lo, hi = sorted((3*i, j))
            bounds[s] = (hi-2*R, P+1-lo-2*R, 0, 0)
            mb[s] = {s, b}
            ma[0].add(s)
    for i in C:
        xy = P+i, D-i
        slots["p", i] = (*xy, 0, 4+m-i)
        slots["s", i] = (*xy, 4+i, 0)
        mb["*"].add(("s", i))
        bounds["C", i] = (*xy, 3+i-2*R, 3+m-i-2*R)
        ma["C", i] = {"d", ("p", i), ("s", i)}
        mb["C", i] = {"d", "f", *middle, *cnf[i-1]}
        mb["C", i].update(("p" if i < j else "s", j) for j in C if i != j)
    for t in range(N-len(bounds)):
        bounds["new", t] = (0,)*4
    assert len(slots) == len(bounds) == N
    for y, bnd in bounds.items():
        q = tuple(u+R for u in bnd)
        assert -R <= min(q) and max(q) <= 2*R
        # Split the first two coordinates to recover the [0,2R]^6 restriction.
        qsix = tuple(c for a in bnd[:2] for c in (R+max(a, 0), min(2*R+a, R)))
        qsix += tuple(v+R-2 for v in q[2:])
        for x, p in slots.items():
            psix = tuple(c for a in p[:2] for c in (a, R+a))
            psix += tuple(v+R-2 for v in p[2:])
            assert 0 <= min(qsix+psix) and max(qsix+psix) <= 2*R
            for a, b in ((p, q), (psix, qsix)):
                assert (max(v-u for u, v in zip(a, b)) <= R) == (x in ma.get(y, slots))
                assert (max(u-v for u, v in zip(a, b)) <= R) == (x in mb.get(y, slots))
    return slots, list(mb), ma, mb


def check_witness(cnf, truth, data):
    slots, core, ma, mb = data
    A = {0: {"e": 1, "d": 1}, "*": {"e": 1, "f": 1}}
    B = {0: {"e": 1, "f": -1}, "*": {"e": 1, "d": -1}}
    for s in truth:
        A[0][s] = 1
        A[s] = B[s] = {("b", abs(s)): 1}
        A[-s] = B[-s] = {-s: 1}
    for i, clause in enumerate(cnf, 1):
        y = ("C", i)
        A[y] = {"d": 1, ("p", i): 1, ("s", i): 1}
        B[y] = {"d": 1, next(t for t in clause if t in truth): -1}
        B["*"]["s", i] = 1
        for j in range(1, len(cnf)+1):
            if i != j:
                B[y]["p" if i < j else "s", j] = -1
    for y in core:
        assert A[y].keys() <= set(ma.get(y, slots)) and B[y].keys() <= mb[y]
        for z in core:
            assert sum(v*B[z].get(x, 0) for x, v in A[y].items()) == (y == z)


def binary_feasible(data):
    # Independent F2 search. At each prefix ask if each row of A could still
    # give the requested prefix of its identity row. No Boolean gadgets assumed.
    slots, core, ma, mb = data
    core.sort(key=lambda y: (y not in (0, "*"), len(mb[y])))
    bits = {x: 1 << i for i, x in enumerate(slots)}
    rows = [sum(bits[x] for x in ma.get(y, slots)) for y in core]
    cols = [sum(bits[x] for x in mb[z]) for z in core]
    # Existence of a row solving A*B=I is equivalent to the absence of an odd
    # coefficient on this row's column in any masked dependency.
    def search(chosen):
        k = len(chosen)
        if k == len(core):
            return True
        b = cols[k]
        while b:
            extended = chosen + [b]
            if all(row_feasible(extended, rows[i], i) for i in range(k+1)):
                if search(extended):
                    return True
            b = (b-1) & cols[k]
        return False

    def row_feasible(chosen, mask, i):
        basis = {}
        for j, col in enumerate(chosen):
            val = ((col & mask) << 1) | int(i == j)
            while val > 1 and val.bit_length() in basis:
                val ^= basis[val.bit_length()]
            if val == 1:
                return False
            if val:
                basis[val.bit_length()] = val
        return True

    return search([])


def three_parameter_example():
    """Exact rank-six obstruction in the review. All products over Z."""
    def orbit(v):
        return [v[-i:] + v[:-i] for i in range(3)]

    X = orbit((7, 3, 3)) + orbit((5, 7, 1))
    Y = orbit((10, 4, 0)) + [(6, 6, 6), (4, 4, 4), (4, 4, 4)]
    A = [[0]*6 for _ in range(6)]
    B = [[0]*6 for _ in range(6)]
    d = lambda i: i % 3
    p = lambda i: 3 + i % 3
    for i in range(3):
        A[i][d(i)] = A[i][p(i-1)] = A[3][d(i)] = 1
        B[d(i)][i] = B[p(i)][i] = 1
        B[d(i+1)][i] = -1
    B[d(2)][3], B[p(1)][3] = 1, -1
    for i in (0, 1):
        A[4+i][d(i-1)] = A[4+i][p(i-2)] = 1
        A[4+i][p(i-1)] = -1
        B[d(i)][4+i] = B[p(1)][4+i] = 1
        B[p(i-1)][4+i] = B[d(2)][4+i] = -1
    dist = {}
    for i, j in product(range(6), repeat=2):
        for C, D in ((A, B), (B, A)):
            assert sum(C[i][k]*D[k][j] for k in range(6)) == (i == j)
        f = max(y-x for y, x in zip(Y[i], X[j]))
        b = max(x-y for y, x in zip(Y[i], X[j]))
        assert (not A[i][j] or f <= 3) and (not B[j][i] or b <= 3)
        dist[i, j] = max(f, b)
    assert max(x[0] for x in X) + 3 == Y[0][0]
    assert min(max(dist[i, j] for i, j in enumerate(s)) for s in permutations(range(6))) == 5
    # Every rotation of every candidate shortest six-cycle label word.
    words = [w for w in product(range(3), repeat=6)
             if all(w.count(a) <= 2 for a in range(3))
             and all(len({w[i], w[i-1], w[i-2]}) < 3 for i in range(6))]
    assert len(words) == 12
    assert all(any(all(w[j] == w[j+1] for j in range(k, 5, 2)) and
                       (k == 0 or w[0] == w[-1]) for k in (0, 1)) for w in words)
    print("Three-parameter inverse pair over Z, costs 3 and 5, and 12 cycle words passed.")


if __name__ == "__main__":
    three_parameter_example()
    # Complete F2 feasibility via masked elimination for every ordered list of
    # one or two nonempty, non-tautological clauses on up to two variables.
    clauses = [(1,), (-1,), (2,), (-2,), (1, 2), (-1, 2), (1, -2), (-1, -2)]
    count = neg = 0
    for m in (1, 2):
        for cnf in product(clauses, repeat=m):
            if all(abs(t) == 2 for c in cnf for t in c):
                cnf = [tuple(t//2 for t in c) for c in cnf]
            data = construct(cnf)
            truth = solve(cnf)
            assert binary_feasible(data) == (truth is not None)
            if truth:
                check_witness(cnf, truth, data)
            else:
                neg += 1
            count += 1
    print(f"F2 exhaustive mask search agrees on {count} ordered formulas, {neg} unsatisfiable.")
    triples = list(product((1, -1), (2, -2), (3, -3)))
    cases = list(product(triples, repeat=2))
    cases += [[(1, 1, 1), (-1, -1, -1)], triples, [(1, -2, 3), (-3, 2, 4), (-4, 1, -1)]]
    total = yes = 0
    for orig in cases:
        cnf = contiguous(orig)
        data = construct(cnf)
        total += 4 * len(data[0])**2
        truth = solve(orig)
        if truth:
            for t, lit in cnf[len(orig):]:
                truth.add(-t if lit in truth else t)
            check_witness(cnf, truth, data)
            yes += 1
    print(f"Checked {total} entries of four- and six-coordinate masks on {len(cases)} transformed formulas.")
    print(f"Integral rectangular inverse witnesses passed in all {yes} satisfiable cases.")
