"""Finite checks for Margins.tex. No counter implementation or proof replay.

Run with Python 3.10+ in the paper directory. No input files are needed.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations, combinations_with_replacement, permutations, product
from math import comb


def compositions(total, d):
    if d == 1:
        yield (total,)
        return
    for k in range(total + 1):
        for rest in compositions(total - k, d - 1):
            yield (k,) + rest


def margins(x, m, n):
    return (tuple(sum(x[i*n:i*n+n]) for i in range(m)),
            tuple(sum(x[j::n]) for j in range(n)))


def prefixes(x, m, n):
    return tuple(sum(x[i*n+j] for i in range(a) for j in range(b))
                 for a in range(1, m) for b in range(1, n))


def check_fibre(r, c, xs):
    m, n, N = len(r), len(c), sum(r)
    keys = {prefixes(x, m, n) for x in xs}
    assert len(keys) == len(xs)
    assert 2**cost(tuple(sorted(r, reverse=True)), tuple(sorted(c, reverse=True))) <= len(xs)
    cuts = set()
    for k, (a, b) in enumerate(product(list(accumulate(r))[:-1],
                                        list(accumulate(c))[:-1])):
        lo, hi = max(0, a+b-N), min(a, b)
        assert hi-lo == min(a, b, N-a, N-b)
        assert {p[k] for p in keys} == set(range(lo, hi+1))
        cuts.update((k, t) for t in range(lo+1, hi+1))
    needed = {(k, p[k]+1) for p in keys for k in range(len(p))
              if p[:k]+(p[k]+1,)+p[k+1:] in keys}
    assert needed == cuts
    return len(cuts)


def prefix_checks():
    fibres = tables = witnesses = 0
    for m, n in product(range(1, 4), repeat=2):
        for N in range(1, 8):
            sets = defaultdict(list)
            for x in compositions(N, m*n):
                r, c = margins(x, m, n)
                if min(r+c) > 0:
                    sets[r, c].append(x)
            for (r, c), xs in sets.items():
                witnesses += check_fibre(r, c, xs)
                fibres += 1
                tables += len(xs)
    for n in range(2, 8):
        xs = [tuple(int(j == p[i]) for i, j in product(range(n), repeat=2))
              for p in permutations(range(n))]
        assert check_fibre((1,)*n, (1,)*n, xs) == (n**3-n)//6
    print(f"Ordinary ranks  {fibres} positive-margin fibres, {tables} tables,"
          f" {witnesses} forced cuts, permutations through n=7")


def gf2rank(cols):
    pivots = {}
    for v in cols:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def raw_rank_checks():
    # Explicit columns of maps to common outputs over the field of two elements.
    checks = 0
    for r, c, rho in [((2, 2), (2, 2), 3), ((1, 2), (1, 1, 1), 2)]:
        m, n = len(r), len(c)
        tables = [x for x in compositions(sum(r), m*n) if margins(x, m, n) == (r, c)]
        for v in product(range(1 << rho), repeat=m+n):
            H = [v[i:m] for i in range(m+1)]
            G = [v[m+j:] for j in range(n+1)]
            h = [[gf2rank(a)+gf2rank(b)-gf2rank(a+b) for b in G] for a in H]
            d = [[h[i][j]-h[i+1][j]-h[i][j+1]+h[i+1][j+1] for j in range(n)]
                 for i in range(m)]
            assert min(map(min, d)) >= 0 and sum(map(sum, d)) <= rho
            const = sum(a*gf2rank(b) for a, b in zip(r, H))
            const += sum(a*gf2rank(b) for a, b in zip(c, G))
            for x in tables:
                basis = [(i, j) for i, j in product(range(m), range(n))
                         for _ in range(x[n*i+j])]
                direct = gf2rank(u << (k*rho) for k, (i, j) in enumerate(basis)
                                 for u in H[i]+G[j])
                predicted = const-sum(d[i][j]*sum(a <= i and b <= j for a, b in basis)
                                      for i, j in product(range(m), range(n)))
                assert direct == predicted
                checks += 1
    print(f"Raw boundary ranks  {checks} direct finite-field comparisons")


def box_checks():
    # Row and column groups are nontrivial, and include lower and upper bounds.
    groups = ((0, 1), (4, 5), (0, 3), (4, 7))
    bounds = ((1, 3), (1, 2), (0, 2), (1, 3))
    fibres = defaultdict(list)
    for x in product(range(3), repeat=9):
        g = tuple(sum(x[i] for i in G) for G in groups)
        if all(a <= v <= b for v, (a, b) in zip(g, bounds)):
            fibres[margins(x, 3, 3)].append(x+g)
    tests = midpoint = 0
    for xs in fibres.values():
        # Check every cell and aggregate marginal, including one extra cut.
        for selected in (xs, [x for x in xs if x[0] <= 1],
                         [x for x in xs if x[11] >= 1]):
            for col in zip(*selected):
                a = Counter(col)
                assert len(a) == max(a)-min(a)+1
                assert all(a[v]**2 >= a[v-1]*a[v+1] for v in a)
                tests += 1
            count = Counter((x[0], x[4]) for x in selected)
            for a, b in combinations(count, 2):
                if all((u+v) % 2 == 0 for u, v in zip(a, b)):
                    mid = tuple((u+v)//2 for u, v in zip(a, b))
                    assert count[mid]**2 >= count[a]*count[b]
                    midpoint += 1
    print(f"Laminar constraints  {len(fibres)} fibres, {tests} marginals,"
          f" {midpoint} joint midpoint checks")


def roots(n):
    parent = list(range(n))

    def find(a):
        while a != parent[a]:
            a = parent[a]
        return a

    def join(a, b):
        a, b = find(a), find(b)
        parent[a] = b
        return a != b
    return find, join


def cycle_checks(edges):
    # Enumerate signed circulations. One fixed orientation per support.
    m = len(edges)
    n = max(max(e) for e in edges)+1

    def balance(x):
        b = [0]*n
        for (u, v), a in zip(edges, x):
            b[u] += a
            b[v] -= a
        return tuple(b)

    orient = {}
    families = defaultdict(list)
    for x in product(range(3), repeat=m):
        families[balance(x)].append(x)
        z = tuple(a-1 for a in x)
        if not any(balance(z)):
            orient.setdefault(frozenset(i for i in range(m) if z[i]), z)

    tests = pairs = 0
    for bits in product((False, True), repeat=m):
        node, join = roots(n)
        F = {i for i in range(m) if bits[i]}
        if not all(join(*edges[e]) for e in F):
            continue
        for family in families.values():
            if len(family) <= 1:
                continue
            C = {i for i, col in enumerate(zip(*family))
                 if i not in F and len(set(col)) > 1}
            incidences = defaultdict(list)
            _, merge = roots(n)
            d = 0
            for i in C:
                u, v = map(node, edges[i])
                incidences[u].append(i)
                incidences[v].append(i)
                if not merge(u, v):
                    d += 1
            cls, pair = roots(m)
            for ids in incidences.values():
                assert len(ids) >= 2
                if len(ids) == 2:
                    pair(*ids)
            assert 0 < len(set(map(cls, C))) <= 3*d
            # Projected even subgraphs lift uniquely because F is a forest.
            lifts = {S & C: z for S, z in orient.items() if S <= F | C}
            assert len(lifts) == 2**d
            image = set()
            for x in family:
                slack = all(x[i] == 1 for i in F)
                bad = frozenset(cls(i) for i in C if x[i] != 1)
                choices = 0
                for S, z in lifts.items():
                    if (S and not slack) or any(cls(i) in bad for i in S):
                        continue
                    choices += 1
                    y = tuple(a+b for a, b in zip(x, z))
                    assert y in family and (y, bad) not in image
                    assert S == {i for i in C if cls(i) not in bad and y[i] != 1}
                    image.add((y, bad))
                assert not slack or choices >= 2**max(0, d-len(bad))
            tests += 1
            pairs += len(image)
    return tests, pairs


def chord_checks():
    # In K_3,3 the unknown chords give four independent prefix columns.
    edges = [(i, j+3) for i in range(3) for j in range(3)]
    trees = 0
    for forest in combinations(range(9), 5):
        find, union = roots(6)
        if not all(union(*edges[e]) for e in forest):
            continue
        columns = []
        for e in set(range(9))-set(forest):
            # Modulo two the unique correction is the undirected forest path.
            cycle = []
            for bits in product((0, 1), repeat=5):
                x = [int(i == e) for i in range(9)]
                for f, z in zip(forest, bits):
                    x[f] = z
                r, c = margins(x, 3, 3)
                if all(a % 2 == 0 for a in r+c):
                    cycle.append(sum((a%2) << i for i, a in enumerate(prefixes(x, 3, 3))))
            assert len(cycle) == 1
            columns.extend(cycle)
        assert gf2rank(columns) == 4
        trees += 1
    assert trees == 81
    print(f"Raw coarse measurements  {trees} spanning forests with full prefix rank")


def selector_checks():
    tests = 0
    for k in range(1, 6):
        matchings = [p for p in permutations(range(k))
                     if all(p[i] in (i-1, i) for i in range(1, k))]
        for x in product((0, 1), repeat=k):
            answers = [p for p in matchings if x[p[0]] and not any(x[:p[0]])]
            assert len(answers) == int(any(x))
            tests += 1
    print(f"Two-cell clause selectors  {tests} truth vectors")


def order_checks():
    # Exact dyadic centres for unequal masses. The real algorithm estimates them.
    tests = 0
    for k in range(1, 7):
        for ns in product((1, 2, 3, 9), repeat=k):
            total = sum(ns)
            centres = [Fraction(2*sum(ns[:i])+ns[i], 2*total) for i in range(k)]
            for i, n in enumerate(ns):
                depth = 0
                while sum(int(z*(1 << depth)) == int(centres[i]*(1 << depth))
                          for z in centres) > 1:
                    depth += 1
                assert (1 << depth)*n <= 4*total
                tests += 1
    # Exercise large digits outside the radix box at a reduced test scale.
    seen = {}
    overflow = 0
    m, cutoff = 4, 2
    R = m*cutoff+1
    for xs in product(range(12), repeat=m):
        if sum(xs) >= m*cutoff:
            a = xs
            while len(a) > 1:
                p = len(a)//2
                a = a[:p] if sum(a[:p]) >= p*cutoff else a[p:]
            assert a[0] >= cutoff
            overflow += 1
        else:
            z = sum(x*R**i for i, x in enumerate(xs))
            assert max(xs) < R and z not in seen
            seen[z] = xs
    print(f"Ordered search  {tests} centre depths, {len(seen)} packed outcomes,"
          f" {overflow} large-digit branches")


def lies_checks():
    def volume(r, i):
        return sum(comb(r, a) for a in range(i+1))

    steps = 0
    for K, ell in product(range(2, 18), range(3)):
        q = 0
        while 2**q < 2*K*volume(q, ell):
            q += 1
        states = {(0,)*K}
        for r in range(q, 0, -1):
            new = set()
            for state in states:
                total = sum(volume(r, ell-i) for i in state)
                yes = sum(volume(r-1, ell-i-1) for i in state)
                cut = 0
                while cut < K:
                    delta = comb(r-1, ell-state[cut]) if state[cut] <= ell else 0
                    if 2*(yes+delta) > total:
                        break
                    yes += delta
                    cut += 1
                for bit in (False, True):
                    child = tuple(i+int((j < cut) != bit) for j, i in enumerate(state))
                    weight = sum(volume(r-1, ell-i) for i in child)
                    assert weight == (yes if bit else total-yes)
                    assert weight*2 <= total+2*r**ell
                    if weight:
                        new.add(child)
                    steps += 1
            states = new
        assert all(sum(i <= ell for i in x) <= 1+4**(ell+1)*2 for x in states)
    print(f"Lie search  {steps} transitions in exact-weight trees, K=2..17, lies=0..2")


def exact_count_checks():
    tests = 0
    for a in product(range(1, 5), repeat=4):
        P = len(a)+1
        H = Counter({0: 1})
        for value in a:
            G = Counter()
            for t, count in H.items():
                for y in range(P*value+1):
                    G[t+y] += count
            H = G
        for k in range(len(a)+1):
            true = Counter(map(sum, combinations(a, k)))
            for b in range(sum(a)+1):
                coeff = sum((-1)**i*comb(len(a), i)*H[P*b+k-i]
                            for i in range(len(a)+1))
                assert coeff == (-1)**k*true[b]
                tests += 1
    print(f"Two-row reduction  {tests} exact coefficient checks")


def crossing_count(clauses):
    """Count exact covers directly, using only incidence rows and two caps."""
    q = len(clauses)
    occurrences = defaultdict(list)
    cols = []
    for t, literal in enumerate(x for c in clauses for x in c):
        occurrences[abs(literal)].append(t)
    C, U, E = 3*q, 10*q, 13*q
    for group in occurrences.values():
        for i, t in enumerate(group):
            j, k = divmod(t, 3)
            A, B = C+7*j+k, C+7*j+(3, 5, 6)[k]
            p, r = (B, A) if clauses[j][k] > 0 else (A, B)
            cols.extend([(t, p, U+t, E+t), (t, r, U+group[i-1], E+t)])
    for j in range(q):
        o = C+7*j
        cols.extend([(o, o+1, o+2, o+4), (o+3, o+4, o+5, o+6)])
    assert all(a < b < c < d for a, b, c, d in cols)
    assert Counter(t for col in cols for t in col) == Counter({i: 2 for i in range(16*q)})
    choices = []
    for col in cols:
        choices.append([2**i + 2**j for i, j in combinations(col, 2)
                        if (i, j) not in (col[:2], col[1:3])])

    def dfs(k, mask):
        if k == len(cols):
            assert mask == (1 << (16*q))-1
            return 1
        return sum(dfs(k+1, mask | bits) for bits in choices[k] if not bits & mask)
    return dfs(0, 0)


def crossing_checks():
    for x, y in product((0, 1), repeat=2):
        gates = [(t, u, v, w) for t, u, v, w in product((0, 1), repeat=4)
                 if t+u == x and t+v == y and u+v+w == 1]
        assert len(gates) == 1 and gates[0][0] == x*y
    tests = 0
    for q, symbols in [(1, 3), (2, 2)]:
        choices = tuple(range(1, symbols+1))+tuple(range(-symbols, 0))
        for data in product(choices, repeat=3*q):
            clauses = [data[i:i+3] for i in range(0, 3*q, 3)]
            vars_ = sorted(set(map(abs, data)))
            n = 0
            for assignment in product((False, True), repeat=len(vars_)):
                x = dict(zip(vars_, assignment))
                n += all(sum(x[abs(i)] == (i > 0) for i in c) == 1 for c in clauses)
            assert crossing_count(clauses) == n, clauses
            tests += 1
    print(f"Crossing caps  {tests} signed exact-one systems counted by exact cover")


@lru_cache(None)
def cost(r, c):
    return min((a-1)*(b-1)+sum(r[a:])+sum(c[b:])
               for a in range(1, len(r)+1) for b in range(1, len(c)+1))


def partitions(total, cap=8):
    if total == 0:
        yield ()
    for k in range(min(total, cap), 0, -1):
        for v in partitions(total-k, k):
            yield (k,)+v


def induction_checks():
    tests = parity = 0
    for total in range(2, 16):
        margins = [r for r in partitions(total) if 2 <= len(r) <= 8]
        for r, c in combinations_with_replacement(margins, 2):
            tests += 1
            if r[-1] > c[-1]:
                r, c = c, r
            k, n = r[-1], len(c)
            if k >= n:
                assert r[0] >= n-1 and c[0] >= len(r)-1
                parity += 1
                continue
            weighted = 0
            for x in compositions(k, n):
                residual = tuple(sorted((a-b for a, b in zip(c, x)), reverse=True))
                drop = cost(r, c) - cost(r[:-1], residual)
                assert drop <= min(2*k, n-1+k-sum(i > 0 for i in x))
                weighted += 2**(2*k-drop)
            assert weighted >= 4**k
    print(f"Binary subtable bound  {tests} margin pairs, {parity} dense base cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    prefix_checks()
    raw_rank_checks()
    chord_checks()
    induction_checks()
    box_checks()
    graphs = [tuple(combinations(range(4), 2)),
              ((0, 1), (1, 0), (1, 2), (0, 2), (2, 3), (3, 0), (1, 1))]
    for G in graphs:
        t, p = cycle_checks(G)
        print(f"Cycle injection  {t} forest-fibre pairs, {p} images on {len(G)} arcs")
    order_checks()
    lies_checks()
    exact_count_checks()
    selector_checks()
    crossing_checks()
    print("All finite checks passed")
