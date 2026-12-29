"""Regression tests for the linked planar SAT construction in REPORT.md."""
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Enable assertions")


def ordered(cnf):
    # Edges of the same sign cannot alternate around the supplied linked cycle.
    for s in (1, -1):
        seq = [i for c in cnf for i in sorted([v*s for v in c if v*s > 0], reverse=True)]
        if seq != sorted(seq, reverse=True):
            return False
    return True


def build(cnf):
    assert ordered(cnf)
    v = max(abs(x) for c in cnf for x in c)
    signs = lambda n: [s for i in range(1, n+1) for s in (i, -i)]
    new, pi, old = [], [], {s: [] for s in signs(v)}
    page = {i: 0 for i in range(1, v+1)}
    for c in cnf:
        clause = []
        for s in sorted(c, key=lambda s: (s < 0, -abs(s))):
            i = v + len(pi) + 1
            old[s].append(i)
            page[i] = int(s < 0)
            pi.append(i)
            clause.append(i)
        new.append(clause)
    n = v + len(pi)
    for s in old:
        assert old[s]
        for t in reversed(old[s]):
            new.append([-t, s])
            pi.append(-t)
        pi.append(s)
    m = len(new)
    assert sorted(pi) == sorted(signs(n))
    L, ci = 4*(m+n+1), range(1, m+1)
    R = 100*L
    rank = {s: j for j, s in enumerate(pi, 1)}
    ends = {i: sorted((rank[i], rank[-i])) for i in page}
    for i, (a, b) in ends.items():
        assert not any(a < c < b < d and page[i] == page[j] for j, (c, d) in ends.items())
    dep = {i: sum(c < a < b < d and page[i] == page[j] for j, (c, d) in ends.items())
           for i, (a, b) in ends.items()}
    occ = {s: [j for j in ci if s in new[j-1]] for s in pi}
    X, Y, ma, mb = {}, {}, {}, {}
    def outer(y, q, rows=None, cols=None):
        Y[y], ma[y], mb[y] = q, rows, cols
    for s in pi:
        a, b = min(occ[s]), max(occ[s])
        assert occ[s] == list(range(a, b+1))
        l = sum(min(occ[t]) == a and rank[t] <= rank[s] for t in pi)
        r = sum(max(occ[t]) == b and rank[t] <= rank[s] for t in pi)
        x, y, z = -rank[s], 80*L+4*(a-1)+l, -80*L+4*b+r
        X[s] = x, y, z
        t = abs(s)
        X["b", s] = (x, dep[t], z) if not page[t] else (x, y, -90*L+dep[t])
        outer(s, tuple(k-R for k in X[s]), cols={s, ("b", s)})
    for i in page:
        q = tuple(max(a, b)-R for a, b in zip(X["b", i], X["b", -i]))
        outer(("g", i), q, cols={("b", i), ("b", -i)})
    corr = {("r", a, b) for a, b in combinations(ci, 2) if set(new[a-1]) & set(new[b-1])}
    for t, a, b in corr:
        X[t, a, b] = 10*L, 80*L+4*b, -80*L+4*a
    def rot(a, x, y, z):
        t = x, y, z
        return t[-a:] + t[:-a]
    for c in ci:
        for a in range(3):
            X["d", a, c] = rot(a, 60*L-c, -30*L-c, -30*L-c)
            if a:
                X["p", a, c] = rot(a, 0, 75*L, -65*L)
            q = rot(a, 160*L-c, (-20*L+4*c, 20*L+4*c, 0)[a], -130*L-c)
            rows = {("d", a, j) for j in ci if j <= c}
            cols = {("d", b, j) for b in (a, (a+1) % 3) for j in ci if j >= c}
            if a == 1:
                rows |= {s for s in pi if s in new[c-1] or max(occ[s]) > c}
                rows |= {h for h in corr if h[1] >= c}
            else:
                rows |= {("p", (a-1) % 3, j) for j in ci}
            if a == 0:
                cols |= {s for s in pi if min(occ[s]) <= c}
                cols |= {("b", s) for s in pi if not page[abs(s)] or min(occ[s]) <= c}
                cols |= {h for h in corr if h[2] <= c}
                cols.add("pad")
            else:
                cols |= {("p", a, j) for j in ci}
            outer(("q", a, c), q, rows, cols)
        outer(("k", c), (60*L,)*3, {("d", a, j) for a in range(3) for j in ci})
    X["pad"] = 20*L, 0, -90*L
    outer("extra", (0,)*3)
    assert len(Y) < len(X) < R-2
    assert all(-R <= min(p) and max(p) <= R for p in X.values())
    assert all(-2*R <= min(q) and max(q) <= 2*R for q in Y.values())
    for y, q in Y.items():
        if ma[y] is None:
            ma[y] = set(X)
        if mb[y] is None:
            mb[y] = set(X)
        for x, p in X.items():
            assert (max(i-j for i, j in zip(q, p)) <= R) == (x in ma[y]), (cnf, "A", y, x)
            assert (max(j-i for i, j in zip(q, p)) <= R) == (x in mb[y]), (cnf, "B", y, x)
    size = 2*len(X)*len(Y)
    solved = 0
    for truth in product(*[(i, -i) for i in range(1, v+1)]):
        if not all(set(c) & set(truth) for c in cnf):
            continue
        pos = set(truth)
        for s in old:
            pos.update(x if s in truth else -x for x in old[s])
        for t in product(*[list(pos.intersection(c)) for c in new]):
            witness(pos, [None, *t], ma, mb)
            solved += 1
    return size, solved


def witness(pos, t, ma, mb):
    ci = range(1, len(t))
    A, B = {}, {}
    for s in pos:
        A[s] = B[s] = {("b", s): 1}
        A[-s] = B[-s] = {-s: 1}
        A["g", abs(s)] = B["g", abs(s)] = {("b", -s): 1}
    for c in ci:
        A["q", 0, c] = {("d", 0, c): 1, ("p", 2, c): 1}
        A["q", 1, c] = {("d", 1, c): 1, t[c]: 1}
        A["q", 2, c] = {("d", 2, c): 1, ("p", 1, c): 1}
        A["k", c] = {("d", 1, c): 1, ("d", 2, c): 1}
        B["q", 0, c] = {("d", 0, c): 1, t[c]: 1}
        B["q", 1, c] = {("d", 1, c): 1, ("d", 2, c): -1, ("p", 1, c): 1}
        B["q", 2, c] = {("d", 2, c): 1}
        B["k", c] = {("d", 2, c): 1, ("p", 1, c): -1}
        for j in ci:
            if t[c] != t[j]:
                continue
            if c < j:
                A["q", 1, c]["r", c, j] = 1
            if c > j:
                B["q", 0, c]["r", j, c] = -1
            if c <= j:
                B["q", 0, c]["d", 1, j] = -1
            if j <= c:
                A["k", c]["d", 0, j] = 1
        # The inverse of the lower triangle of equal-label pairs is first difference.
        for j in [c] + [i for i in ci if i > c and t[i] == t[c]][:1]:
            val = 1 if j == c else -1
            B["q", 2, c]["d", 0, j] = -val
            B["q", 2, c]["p", 2, j] = val
    assert A.keys() == B.keys() == ma.keys()-{"extra"}
    for i in A:
        assert A[i].keys() <= ma[i] and B[i].keys() <= mb[i]
        for j in B:
            assert sum(v * B[j].get(x, 0) for x, v in A[i].items()) == (i == j)


if __name__ == "__main__":
    cases = []
    for n in (1, 2):
        clauses = [tuple(x for x in c if x) for c in product(*[(0, i, -i) for i in range(1, n+1)]) if any(c)]
        for m in range(2, 5):
            for cnf in product(clauses, repeat=m):
                if ordered(cnf) and all(any(s in c for c in cnf) for i in range(1, n+1) for s in (i, -i)):
                    cases.append(cnf)
    cases += [[(3, 2), (1, -3), (-2, -1)], [(3, 2, 1), (-3, -2, -1)],
              [(3,), (3, 2), (-3, 1), (-2, -1)], [(4, 3), (2, 1), (-4, -3), (-2, -1)]]
    scores = [build(cnf) for cnf in cases]
    print(f"{len(cases)} linked formulas, {sum(not n for _,n in scores)} unsatisfiable")
    print(f"{sum(s for s,_ in scores)} exact mask entries, {sum(n for _,n in scores)} integer AB=I witnesses")
