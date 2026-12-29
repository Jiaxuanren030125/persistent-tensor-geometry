"""Small exact checks for Grouping.tex. Python 3.10+, standard library only.

Run with python verify.py. No randomized acceptance criterion is used.
A fixed seed only selects example integer matrices and test inputs.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random


def rank(a, p):
    """Column rank modulo a prime by row elimination."""
    mat = [list(row) for row in a]
    if not mat:
        return 0
    m, n, r = len(mat), len(mat[0]), 0
    for j in range(n):
        b = next((i for i in range(r, m) if mat[i][j] % p), None)
        if b is None:
            continue
        mat[r], mat[b] = mat[b], mat[r]
        c = pow(mat[r][j], -1, p)
        for i in range(r + 1, m):
            scale = mat[i][j] * c % p
            if scale:
                for k in range(j + 1, n):
                    mat[i][k] = (mat[i][k] - scale * mat[r][k]) % p
        r += 1
        if r == m:
            break
    return r


def positions(mask, m):
    return [i for i in range(m) if mask >> i & 1]


def patterns(m, k):
    u = 1 << k
    a, b = divmod(m, u)
    seq = list(range(u)) * a
    choices = list(range(u // 2))
    if a == 0:
        first = [min(1 << i, u-1-(1 << i)) for i in range(k)]
        choices = first + [x for x in choices if x not in first]
    if b % 2:
        choices.remove(0)
        seq.append(0)
    for val in choices[:b//2]:
        seq.extend((val, u-1-val))
    assert len(seq) == m
    assert set(Counter(seq).values()) <= {a, a + 1}
    return tuple(sum(1 << j for j, x in enumerate(seq) if x >> i & 1)
                 for i in range(k))


def test_patterns():
    tests = 0
    for k in range(2, 9):
        for m in range(4*k, max(4*k+18, 2*(1 << k)+6)):
            halves = patterns(m, k)
            full = (1 << m) - 1
            assert len({min(x, full ^ x) for x in halves}) == k
            for z in range(1, 1 << k):
                common = full
                for j in positions(z, k):
                    common &= halves[j]
                if z.bit_count() == 1:
                    assert common.bit_count() == m//2
                else:
                    assert common.bit_count() <= m//2-z.bit_count()
            tests += 1
    print("Balanced systems and all intersections", tests)


def coded_rows(m, k, p):
    h = m//2
    assert p > comb(m-1, h-1)
    rng = Random(1923 + m)
    full = (1 << m) - 1
    halves = patterns(m, k)
    subsets = [positions(a, m) for a in range(1 << m)]
    rows = []
    for z in range(1 << k):
        defects = {halves[i] for i in positions(z, k)}
        for _ in range(100):
            g = [[0 if i < k and z >> i & 1 and halves[i] >> j & 1
                  else rng.randrange(p) for j in range(m)] for i in range(h)]

            if m == 8 and z == 3:
                g = [[41, 0, 14, 0, 32, 0, 53, 0],
                     [82, 74, 0, 0, 98, 23, 0, 0],
                     [47, 56, 63, 88, 39, 49, 35, 8],
                     [58, 5, 14, 32, 34, 49, 95, 24]]

            def rho(a):
                return rank([[r[j] for j in subsets[a]] for r in g], p)

            if all(rho(a) == h - (a in defects)
                   for a in range(1 << m) if len(subsets[a]) == h):
                break
        else:
            raise AssertionError("No tested matrix realized these deficiencies")
        ranks = [rho(a) for a in range(1 << m)]
        exponents = []
        for a, rho_a in enumerate(ranks):
            assert rho_a == min(h, a.bit_count()) - (a in defects)
            v = rho_a + ranks[full ^ a] - h
            assert v == min(a.bit_count(), m - a.bit_count()) - (
                a in defects or full ^ a in defects)
            exponents.append(v)
        rows.append(tuple(exponents))
        if m == 8 and z == 3:
            print("Two-deficiency witness modulo", p, g)
    assert len(set(rows)) == 1 << k
    for mask in range(1, full):
        values = [Counter(row[mask] for z, row in enumerate(rows)
                          if z.bit_count() % 2 == parity) for parity in (0, 1)]
        assert values[0] == values[1]
    print("Column and cut ranks checked", m, k, p, (1 << m) * len(rows))
    return rows


def test_private_pairs():
    # A specialization below both sufficient field bounds. Symmetry of the
    # full pattern system transports the first t bits to any t requested bits.
    p, m, h = 4099, 16, 8
    assert all(p % i for i in range(2, 65)) and p < comb(m-1, h-1)
    params = [
        ([], [1]),
        ([1811], [2448, 1]),
        ([1128, 6], [2357, 1163, 1911]),
        ([3962, 2774, 3415], [318, 3100, 2921, 3311]),
    ]
    for t, (shifts, coeff) in enumerate(params):
        targets = [tuple(i for i in range(m) if i >> j & 1) for j in range(t)]
        nodes = [(j+1+(m*m+1)*sum((m+1)**i for i in range(t) if j >> i & 1)) % p
                 for j in range(m)]
        for i, y in enumerate(shifts):
            for j in (1 << i, 8+(1 << i)):
                nodes[j] = (nodes[j]+y) % p
        assert len(set(nodes)) == m
        g = [[pow(x, i, p) for x in nodes] for i in range(h-1)]
        g.append([sum(c*pow(x, h-1+i, p) for i, c in enumerate(coeff)) % p
                  for x in nodes])
        for cols in combinations(range(m), h):
            r = rank([[row[j] for j in cols] for row in g], p)
            assert r == h - (cols in targets)
    print("Private-pair matrices, direct minor checks mod 4099", len(params)*comb(m, h))


def partitions(m):
    if m == 0:
        yield ()
        return
    b = 1 << (m-1)
    for prev in partitions(m-1):
        yield prev + (b,)
        for j, a in enumerate(prev):
            yield prev[:j] + (a | b,) + prev[j+1:]


def grouped_cuts(part):
    # Unordered cuts represented by the side avoiding the first cell.
    masks = [0]
    for a in part[1:]:
        masks += [b | a for b in masks]
    return masks[1:]


def graph_row(m, z):
    edges = []
    for l in range(m//4):
        r = 4*l
        matching = ((0, 1), (2, 3)) if z >> l & 1 else ((0, 2), (1, 3))
        edges.extend(((r+i, r+j) for i, j in matching))
    return tuple(sum(((a >> i) ^ (a >> j)) & 1 for i, j in edges)
                 for a in range(1 << m))


def parity_difference(rows, cuts):
    return (Counter(tuple(row[a] for a in cuts)
                    for i, row in enumerate(rows) if i.bit_count() % 2 == 0)
            != Counter(tuple(row[a] for a in cuts)
                       for i, row in enumerate(rows) if i.bit_count() % 2))


def test_groupings(codes):
    m = 8
    graphs = [graph_row(m, z) for z in range(4)]
    levels = Counter()
    gdetect, cdetect = Counter(), Counter()
    for part in partitions(m):
        budget = m - max(x.bit_count() for x in part)
        cuts = grouped_cuts(part)
        levels[budget] += 1
        if parity_difference(graphs, cuts):
            gdetect[budget] += 1
        if parity_difference(codes, cuts):
            cdetect[budget] += 1
    assert sum(levels.values()) == 4140
    assert [levels[b] for b in range(m)] == [1, 8, 56, 280, 1015, 2016, 763, 1]
    assert [gdetect[b] for b in range(m)] == [0, 0, 0, 0, 232, 912, 512, 1]
    assert [cdetect[b] for b in range(m)] == [0, 0, 0, 0, 0, 0, 15, 1]
    print("All partitions of eight, totals, graph and code detections")
    print(*(dict(sorted(c.items())) for c in (levels, gdetect, cdetect)), sep="\n")


def test_line():
    # Check the constant-row-sum sign lemma for all ternary assignments on K5.
    edges = list(combinations(range(5), 2))
    inc = [[i for i, e in enumerate(edges) if j in e] for j in range(5)]
    dis = [(u, v) for u, v in combinations(range(len(edges)), 2)
           if not set(edges[u]) & set(edges[v])]
    known, checked = {}, 0
    for x in product([-1, 0, 1], repeat=len(edges)):
        if len({sum(x[i] for i in idx) for idx in inc}) != 1:
            continue
        signature = tuple(abs(a) for a in x) + tuple(x[u]*x[v] for u, v in dis)
        assert known.setdefault(signature, x) in (x, tuple(-a for a in x))
        checked += 1
    # Every strict line order for the three-colour matching counterexample.
    match = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    for order in permutations(range(4)):
        left, right = Counter(), Counter()
        for ds in permutations((1, 2, 3)):
            cut_values = []
            for j in range(1, 4):
                side = set(order[:j])
                r = 1
                for d, pairs in zip(ds, match):
                    for u, v in pairs:
                        if (u in side) != (v in side):
                            r *= d
                cut_values.append(r)
            inv = sum(a > b for a, b in combinations(ds, 2))
            (left if inv % 2 == 0 else right)[tuple(cut_values)] += 1
        assert left == right
    for k in range(2, 12):
        assert comb(2*k+1, 3) + factorial(2*k)//2 > comb(2*((1 << k)-1), 2)
    print("Regular sign assignments", checked, "and labelled line orders", 24)


def test_splits():
    # Affine cuts of an ordered moment curve are exactly sign sequences
    # with at most d transitions, represented up to global sign.
    ntests = 0
    for t in range(3, 10):
        for d in range(2, min(t, 7)):
            masks = range(1, 1 << (t-1))
            cuts = [x for x in masks if (x ^ (x >> 1)).bit_count() <= d]
            assert len(cuts) == sum(comb(t-1, i) for i in range(1, d+1))
            sizes = (d,) if d % 2 == 0 else (d+1,)
            for ref in range(t) if d % 2 else [0]:
                basis = [u for u in range(1, 1 << t) if u.bit_count() % 2 == 0
                         and (u.bit_count() <= d or
                              (u.bit_count() in sizes and u >> ref & 1))]
                a = [[int(0 < (c & u) < u) for c in cuts] for u in basis]
                assert len(a) == len(cuts) == rank(a, 1009)
                # The all-ones cut row needs at least one top width.
                lower = [r for r, u in zip(a, basis) if u.bit_count() < sizes[0]]
                assert rank(lower + [[1]*len(cuts)], 1009) > len(lower)
                ntests += 1
    print("Exact split-basis checks modulo 1009", ntests)


def test_radon_chambers():
    def determinant(mat):
        # Bareiss elimination with exact division.
        sign, prev = 1, 1
        a = [r[:] for r in mat]
        for j in range(len(a)-1):
            pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
            if pivot is None:
                return 0
            if pivot != j:
                a[pivot], a[j] = a[j], a[pivot]
                sign *= -1
            for r in range(j+1, len(a)):
                for c in range(j+1, len(a)):
                    num = a[r][c]*a[j][j] - a[r][j]*a[j][c]
                    assert num % prev == 0
                    a[r][c] = num // prev
            prev = a[j][j]
        return sign*a[-1][-1]

    rng = Random(359)
    t = 8
    tests = 0
    for d in range(2, 6):
        for trial in range(4):
            pieces = [[1]+[(1000 if (j >> i) & 1 else -1000)+rng.randrange(-250, 250)
                            for i in range(d)] for j in range(t)]
            vol = {s: determinant([pieces[i] for i in s])
                   for s in combinations(range(t), d+1)}
            assert all(vol.values())
            good = set(range(1, 1 << (t-1)))
            for support in combinations(range(t), d+2):
                pos = sum(1 << j for i, j in enumerate(support)
                          if (-1)**i * vol[support[:i]+support[i+1:]] > 0)
                mask = sum(1 << i for i in support)
                assert pos and pos != mask
                good = {x for x in good if (x & mask) not in (pos, mask ^ pos)}
            assert len(good) == sum(comb(t-1, i) for i in range(1, d+1))
            for i in range(min(3, d)):
                a = sum(1 << j for j in range(t) if (j >> i) & 1)
                assert min(a, a ^ ((1 << t)-1)) in good
            for ref in range(t) if d % 2 else [0]:
                basis = [u for u in range(1, 1 << t) if u.bit_count() % 2 == 0 and
                         (u.bit_count() <= d or (u.bit_count() == d+1 and u >> ref & 1))]
                matrix = [[int(0 < (c & u) < u) for c in good] for u in basis]
                assert len(matrix) == rank(matrix, 1009) == len(good)
                tests += 1
    print("Additional chamber bases, cuts from signed Radon circuits", tests)


def test_contraction():
    for p in (5, 7, 11, 13):
        dims = []
        for lam in range(2, p):
            words = [(x, y, (x+y) % p, (x+lam*y) % p)
                     for x in range(p) for y in range(p)]
            for a, b in combinations(range(4), 2):
                assert len({(w[a], w[b]) for w in words}) == p*p
            mat = []
            for j in range(4):
                for step, scalar in ((1, 1), (-1, lam)):
                    row = [0]*8
                    row[j], row[(j+step) % 4] = 1, -1
                    row[4+(j+2) % 4], row[4+(j+step) % 4] = scalar, -scalar
                    mat.append(row)
            dims.append(8-rank(mat, p))
        assert dims == [2]*(p-3)+[4]
        print("Contraction solution dimensions", p, dims)


def table_marginals(m, k, rows, cuts):
    """Run weighted prefix recovery using only star-normalized marginals."""
    s = (1 << k)-1
    assert len(rows) <= s
    l = (m+(1 << k)-1) >> k
    query_count = switches = 0

    def marginal(cols, ref):
        # This is the only access to original rows.
        tab = Counter()
        for mass, row in rows:
            tab[tuple(Fraction(row[c], row[ref]) for c in cols)] += mass*row[ref]
        return tab

    prior = {}
    for next_col in range(1, len(cuts)):
        if next_col == 1:
            prior = {(): None}
        remaining, expanded = set(prior), Counter()
        while remaining:
            group = remaining.copy()
            tested = []
            while len(group) > 1:
                # Singleton positions come first.
                for pos in range(next_col-1):
                    values = {x[pos] for x in group}
                    if len(values) > 1:
                        group = min(({x for x in group if x[pos] == v}
                                     for v in sorted(values)), key=len)
                        tested.append(pos+1)
                        break
                else:
                    raise AssertionError("A prefix did not separate")
            assert len(tested) < k
            old = next(iter(group))
            cols = tested + [next_col]
            forced = any(c < m for c in cols)
            exc = {0} if forced else set()
            if forced:
                exc.add(next(c for c in cols if c < m))
            cells = {}
            for v in range(m):
                if v not in exc:
                    signature = tuple((cuts[c] >> v) & 1 for c in cols)
                    cells.setdefault(signature, []).append(v)
            center = max(cells.values(), key=len)
            assert l <= len(center) < m
            ref = 0 if forced else max(set(range(m))-set(center))
            if ref != 0:
                assert len({r[:m-1] for r in remaining}) == 1
                switches += 1
            obs = marginal(cols, ref)
            query_count += 1
            for prefix, mass in expanded.items():
                norm = prefix[ref-1] if ref else Fraction(1)
                obs[tuple(prefix[c-1]/norm for c in cols)] -= mass*norm
            norm = old[ref-1] if ref else Fraction(1)
            for observed, mass in obs.items():
                assert mass >= 0
                if not mass:
                    continue
                original = tuple(r*norm for r in observed)
                if original[:-1] == tuple(old[c-1] for c in tested):
                    expanded[old+(original[-1],)] += mass/norm
            remaining.remove(old)
        prior = expanded
    assert query_count <= s*(len(cuts)-1)
    assert prior == marginal(list(range(1, len(cuts))), 0)
    return query_count, switches


def test_marginals():
    rng = Random(14)
    nqueries = remapped = 0
    for k, m in ((2, 9), (3, 13), (3, 17), (4, 19)):
        h = patterns(m, k)
        full = (1 << m)-1
        used = {min(c, full ^ c) for c in (*h, *(1 << j for j in range(m)))}
        rest = []
        while len(rest) < 20:
            a = rng.randrange(1, 1 << (m-1))
            if a not in used:
                used.add(a)
                rest.append(a)
        cuts = [1 << i for i in range(m)] + list(h) + rest
        for i in range(24):
            def make():
                common = [1+j%4 for j in range(m)]
                for j in range(rng.randrange(1, 1 << k)):
                    a = common[:]
                    if i % 3 == 0 or (i % 3 == 1 and j < 2):
                        a[rng.randrange(m)] += rng.randrange(1, 4)
                    b = [1+(j >> r & 1) for r in range(k)]
                    b += [rng.randrange(1, 4) for _ in rest]
                    scale = 1 + (j % 3)
                    yield rng.getrandbits(74)+1, [scale*d for d in a+b]
            rows = list(make())
            n, remap = table_marginals(m, k, rows, cuts)
            nqueries += n
            remapped += remap
    print("Weighted marginal requests", nqueries, "reference changes", remapped)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    test_patterns()
    codes = coded_rows(8, 2, 101)
    coded_rows(9, 2, 257)
    coded_rows(12, 3, 4099)
    test_private_pairs()
    test_groupings(codes)
    test_line()
    test_splits()
    test_radon_chambers()
    test_contraction()
    test_marginals()
    print("PASS")

