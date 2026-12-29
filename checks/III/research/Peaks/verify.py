"""Finite exact checks for Peaks.tex. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from collections import Counter
import json


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def transpose(a):
    return list(map(list, zip(*a)))


def mv(a, x):
    return [dot(row, x) for row in a]


def gram(rows):
    cols = transpose(rows)
    return [[dot(a, b) for b in cols] for a in cols]


def det(a):
    a = [[F(x) for x in row] for row in a]
    d = F(1)
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return F(0)
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        d *= a[j][j]
        for i in range(j+1, len(a)):
            f = a[i][j]/a[j][j]
            for h in range(j+1, len(a)):
                a[i][h] -= f*a[j][h]
    return d


def inverse(a):
    n = len(a)
    w = [[F(x) for x in row]+[F(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for i in range(n):
        p = w[i][i]
        assert p > 0
        w[i] = [x/p for x in w[i]]
        for j in range(n):
            if i != j:
                w[j] = [x-w[j][i]*y for x, y in zip(w[j], w[i])]
    return [r[n:] for r in w]


def pdet(g, rank):
    # The first nonzero elementary symmetric polynomial counted from the top.
    return sum(det([[g[i][j] for j in ids] for i in ids])
               for ids in combinations(range(len(g)), rank))


def check_rank_changes():
    # Unnormalized long coordinates make the shear ratio visible exactly.
    a = {x: [1, x] for x in range(8)}
    b = {y: [1, y, comb(y, 2)] for y in range(6)}
    live = {y: list(range(8)) for y in b}
    volume = F(1)
    drops = []
    ordinary = same_rank = 0

    def matrix():
        return gram([[u*v for u in b[y] for v in a[x]]
                    for y in live for x in live[y]])

    # Keep a short row close to the span of the others until the last drops.
    for y in (0, 1, 2, 3, 4, 5):
        g = matrix()
        if len(live) >= 3:
            row = [u*v for u in b[y] for v in a[0]]
            leverage = dot(row, mv(inverse(g), row))
            live[y].remove(0)
            assert det(matrix()) == (1-leverage)*det(g)
            ordinary += 1
        g = matrix()
        old_size = len(live)
        old = pdet(g, 2*min(3, old_size))
        if old_size <= 3:
            D = det(gram(transpose([b[i] for i in live])))
        removed = live.pop(y)
        new = pdet(matrix(), 2*min(3, len(live))) if live else F(1)
        if old_size > 3:
            assert old >= new > 0
            same_rank += 1
        else:
            D1 = det(gram(transpose([b[i] for i in live]))) if live else F(1)
            norm_sq = D/D1
            volume *= norm_sq
            drops.append(str(norm_sq))
            assert old/new == norm_sq**2*det(gram([a[x] for x in removed]))
    assert volume >= 1 and any(F(u) < 1 for u in drops)
    return dict(single=ordinary, same_rank_fibres=same_rank,
                squared_projections=drops, squared_volume=str(volume))


def check_dense(n, m):
    exps = list(product(*(range(s) for s in m)))
    rows = {x: [prod(comb(y, k) for y, k in zip(x, e)) for e in exps]
            for x in product(*(range(s) for s in n))}
    previous = None
    steps = 0
    while True:
        g = gram(list(rows.values()))
        if previous is not None:
            assert det(g) == previous
        inv = inverse(g)
        h = {x: dot(row, mv(inv, row)) for x, row in rows.items()}
        assert sum(h.values()) == len(exps)
        x = max(h, key=h.get)
        if h[x] <= F(1, 2):
            break
        previous = det(g)*(1-h[x])
        assert previous > 0
        del rows[x]
        steps += 1
    # (I-P)e_i/(1-lambda_i) gives the individual null vector.
    for i in (x, min(rows), max(rows)):
        v = mv(inv, rows[i])
        null = [(int(i == j)-dot(row, v))/(1-h[i]) for j, row in rows.items()]
        assert null[list(rows).index(i)] == 1
        assert dot(null, null) == 1/(1-h[i]) <= 2
        assert not any(mv(transpose(list(rows.values())), null))
    return dict(sides=n, budgets=m, deletions=steps, kept=len(rows),
                final_max=str(h[x]), kernel_checks=3)


def check_endpoint():
    # Expand the Rodrigues formula into monomial coefficients and integrate.
    for m in range(1, 19):
        c = [sum((2*j+1)*(-1)**h*comb(j, h)*comb(j+h, h)
                 for j in range(h, m+1)) for h in range(m+1)]
        assert c[0] == (m+1)**2
        integral = sum(F(a*b, i+j+1)
                       for i, a in enumerate(c) for j, b in enumerate(c))
        assert integral == (m+1)**2
    return 18


def weight(n, k, u, x):
    # Zero-based coordinates. Terms outside the range have binomial factor 0.
    return F(comb(x, u)*comb(n-1-x, k-1-u), comb(n, k))


def operator(n, k):
    return [[weight(n, k, u, x) for x in range(n)] for u in range(k)]


def check_spectrum():
    values = zero = 0
    for n in range(1, 13):
        polys = []
        for j in range(n):
            v = [F(x**j) for x in range(n)]
            for u in polys:
                f = dot(u, v)/dot(u, u)
                v = [x-f*y for x, y in zip(v, u)]
            polys.append(v)
        for k in range(1, n+1):
            a = operator(n, k)
            for j, v in enumerate(polys):
                sigma = prod(F((k-l)*(n+l), (n-l)*(k+l))
                             for l in range(1, j+1))
                actual = [x*F(n, k) for x in mv(transpose(a), mv(a, v))]
                assert actual == [sigma*x for x in v]
                values += bool(sigma)
                zero += not sigma
    return dict(positive=values, zero=zero)


def check_strict_example():
    a = operator(11, 4)
    witnesses = [[4, -4, -4, -1, 4, 2, 4, -1, -4, -4, 4],
                 [-1, 1, 2, -2, -1, 2, -1, -2, 2, 1, -1]]
    for v in witnesses:
        assert not any(mv(a, v))
    assert all(any(abs(v[i]) == max(map(abs, v)) for v in witnesses)
               for i in range(11))
    sums = {(F(0),)*4}
    for v in transpose(a):
        nxt = {tuple(x+y for x, y in zip(u, v)) for u in sums}
        assert len(nxt) == len(sums) and not sums & nxt
        sums.update(nxt)
    assert len(sums) == 2**11
    return dict(means=len(sums), blocked_positions=11)


def check_edges():
    # Probability of seeing a particular input matched cover at output rank u.
    counts = 0
    for n in range(2, 10):
        for k in range(2, n+1):
            direct = Counter((u, x) for s in combinations(range(n), k)
                             for u, x in enumerate(s[:-1]) if s[u+1] == x+1)
            for u, x in product(range(k-1), range(n-1)):
                assert F(direct[u, x], comb(n, k)) == F(k, n)*weight(n-1, k-1, u, x)
                counts += 1
    return counts


def check_gap_identity():
    # Directly compute both sides of the gap identity on arbitrary gapped-pair data.
    p, q = F(3, 5), F(2, 5)
    w1, w2, s = F(-3, 4), F(7, 5), F(-5, 7)
    n = 4
    masks = [m for size in range(n+1) for m in combinations(range(n), size)]
    lhs = Counter()
    for a, b in product(masks, repeat=2):
        mass = p**(len(a)+len(b))*q**(2*n-len(a)-len(b))
        for i, j in combinations(range(len(a)), 2):
            for u, y in enumerate(b):
                lhs[a[i], a[j], y] += mass*w1**i*w2**u*s**(j-i-1)
    rhs = {(i, j, y): p**3*(q+p*w1)**i*(q+p*w2)**y*(q+p*s)**(j-i-1)
           for i, j in combinations(range(n), 2) for y in range(n)}
    assert lhs == rhs
    return len(rhs)


def check_principal_blocks():
    # Two axes use disjoint runs of sizes 2m,m within one common index set.
    m, n = 3, 10
    total = 0
    for k in range(2, n+1):
        p = F(1, comb(n, k))
        direct = Counter()
        mixture = Counter()
        for mask in combinations(range(n), k):
            for u, x in enumerate(mask[:-1]):
                if x >= 2*m or x % 2 or mask[u+1] != x+1:
                    continue
                for v, y in enumerate(mask):
                    if 2*m <= y < 3*m:
                        direct[u, v, x//2, y-2*m] += p
        for a in range(2, 2*m+1):
            for b in range(1, m+1):
                c = k-a-b
                if not 0 <= c <= n-3*m:
                    continue
                mass = p*comb(2*m, a)*comb(m, b)*comb(n-3*m, c)
                for u, v, x, y in product(range(a-1), range(b), range(m), range(m)):
                    w = F(a, 2*m)*weight(2*m-1, a-1, u, 2*x)*weight(m, b, v, y)
                    mixture[u, a+v, x, y] += mass*w
        assert direct == mixture
        total += sum(bool(x) for x in direct.values())
    return total


def check_simulation():
    n, d, k = 7, 3, 2
    K = d*k
    target = F(1, comb(n, k)**d)
    patterns = Counter()
    for trip in product(combinations(range(n), k), repeat=d):
        union = sorted(set().union(*trip))
        pat = tuple(tuple(union.index(x) for x in a) for a in trip)
        patterns[pat] += target
    law = Counter()
    for shared in combinations(range(n), K):
        for pat, w in patterns.items():
            h = len(set().union(*pat))
            mass = w/comb(n, K)/comb(K, h)
            for subset in combinations(shared, h):
                trip = tuple(tuple(subset[i] for i in a) for a in pat)
                law[trip] += mass
    assert len(law) == comb(n, k)**d and all(x == target for x in law.values())
    return dict(patterns=len(patterns), ordered_masks=len(law))


def check_tuple_moments():
    """Test both adjoint actions on monomials in the tuple gaps."""
    def gaps(t, n):
        return tuple(y-x-1 for x, y in zip((-1,)+t, t+(n,)))

    def rising(a, b):
        return prod(range(a, a+b))

    def falling(a, b):
        return prod(range(a-b+1, a+1))

    identities = 0
    for n, k, r in ((6, 4, 2), (8, 6, 2), (7, 5, 3), (8, 6, 4)):
        raw = [gaps(x, n) for x in combinations(range(n), r)]
        outs = [gaps(x, k) for x in combinations(range(k), r)]
        rows = [[F(prod(comb(i, j) for i, j in zip(z, w)), comb(n, k))
                 for z in raw] for w in outs]
        assert all(sum(row) == 1 for row in rows)
        adj = [[x*F(len(raw), len(outs)) for x in col] for col in transpose(rows)]
        assert all(sum(row) == 1 for row in adj)
        for alpha in product(range(k-r+1), repeat=r):
            j = sum(alpha)
            if j > k-r:
                continue
            def up(x):
                return prod(rising(a+1, b) for a, b in zip(x, alpha))
            def down(x):
                return prod(falling(a, b) for a, b in zip(x, alpha))
            c = F(rising(n+1, j), rising(k+1, j))
            e = F(falling(k-r, j), falling(n-r, j))
            assert c*e >= F(1, 4**k)
            assert mv(rows, list(map(up, raw))) == [c*up(w) for w in outs]
            assert mv(adj, list(map(down, outs))) == [e*down(z) for z in raw]
            identities += len(raw)+len(outs)
    return identities


def check_gap_filter():
    """Expand the polynomial exactly and average its inverse binomial weights."""
    from math import isqrt
    tests = 0
    for n in (3, 7, 12, 16, 24, 32):
        L = isqrt(9*n-1)+1
        # T_m(1-2x) by recurrence. Then U_L=(1-T_L)/(2 L^2 x).
        t0, t1 = [1], [1, -2]
        for _ in range(2, L+1):
            a = [0]*(len(t1)+1)
            for i, v in enumerate(t1):
                a[i] += 2*v
                a[i+1] -= 4*v
            for i, v in enumerate(t0):
                a[i] -= v
            t0, t1 = t1, a
        assert t1[0] == 1
        u = [F(-x, 2*L*L) for x in t1[1:]]
        c = [F(0)]*(2*L-1)
        for i, v in enumerate(u):
            for j, w in enumerate(u):
                c[i+j] += v*w
        vals = [sum(v*F(l, n)**i for i, v in enumerate(c)) for l in range(n+1)]
        assert vals[0] == 1 and min(vals) >= 0 and sum(vals[1:]) < F(1, 32)
        for p in (F(1, 7), F(2, 5), F(1)):
            # Compute inverse weights independently using binomial inversion.
            q = 1-p
            weights = [sum(comb(b, j)*(-q)**(b-j)*vals[j]
                           for j in range(b+1))/p**b for b in range(n+1)]
            assert max(map(abs, weights)) <= (F(11)/p)**(2*L-2)
            for l, val in enumerate(vals):
                assert sum(comb(l, b)*p**b*q**(l-b)*weights[b]
                           for b in range(l+1)) == val
                tests += 1
            # For every x and admissible gap, evaluate every prefix position.
            if n <= 7:
                for x, y in combinations(range(n), 2):
                    direct = [F(0)]*n
                    for mask in product((0, 1), repeat=n):
                        if not mask[x] or not mask[y]:
                            continue
                        cnt = sum(mask)
                        direct[sum(mask[:x])] += (p**cnt*q**(n-cnt)
                                                   *weights[sum(mask[x+1:y])])
                    for i in range(n):
                        formula = (comb(x, i)*p**(i+2)*q**(x-i)*vals[y-x-1]
                                   if i <= x else 0)
                        assert direct[i] == formula
                        tests += 1
    return tests


def check_thin_prefixes():
    # Every line is ordered backwards. All later products must agree.
    tests = 0
    for n in range(2, 8):
        words = list(product((0, 1), repeat=n-1))
        for a, b in combinations(words, 2):
            h = max(i for i in range(n-1) if a[i] != b[i])
            assert all(prod(a[x:y]) == prod(b[x:y])
                       for x in range(h+1, n-1) for y in range(x+1, n))
            tests += 1
    return tests


def rank_mod(rows, p=3):
    a = [r[:] for r in rows]
    if not a:
        return 0
    pos = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(pos, len(a)) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[pos], a[pivot] = a[pivot], a[pos]
        step = pow(a[pos][j], -1, p)
        for i in range(pos+1, len(a)):
            factor = a[i][j]*step
            a[i] = [(x-factor*y) % p for x, y in zip(a[i], a[pos])]
        pos += 1
    return pos


def below(a, b):
    return all(x <= y for x, y in zip(a, b))


def groups(vertices, edges):
    parts = [{x} for x in vertices]
    for x, y in edges:
        i = next(i for i, s in enumerate(parts) if x in s)
        j = next(i for i, s in enumerate(parts) if y in s)
        if i != j:
            parts[i].update(parts[j])
            del parts[j]
    return parts


def check_hexagons():
    grid = list(product(range(3), repeat=3))
    e = [tuple(int(i == j) for j in range(3)) for i in range(3)]
    def plus(*vectors):
        return tuple(map(sum, zip(*vectors)))

    edge_sets = []
    for h in e[:2]:
        lower = [plus(h, z) for z in e]
        upper = [plus(h, a, b) for a, b in combinations(e, 2)]
        edge_sets.append({(x, y) for x in lower for y in upper if below(x, y)})
    chord = (plus(*e[:2]), plus(*e))
    assert edge_sets[0] & edge_sets[1] == {chord}
    cycle = edge_sets[0] ^ edge_sets[1]
    vertices = sorted(set().union(*cycle))
    all_edges = [(x, y) for x, y in product(vertices, repeat=2) if x != y and below(x, y)]
    assert len(vertices) == len(cycle) == 10
    assert len(groups(vertices, cycle)) == 1
    flip_edge = min(cycle)

    def sign(edge, flip):
        return flip if edge == flip_edge else int(edge in cycle)

    def rank_query(subset, edges, flip):
        # Compute the rank from the genuine limit kernel and colimit quotient.
        rels, dual = [], []
        for x, y in edges:
            i, j = subset.index(x), subset.index(y)
            value = sign((x, y), flip)
            v, w = [0]*len(subset), [0]*len(subset)
            v[i], v[j] = value, -1
            w[i], w[j] = 1, -value
            rels.append(v)
            dual.append(w)
        unit = [[1]+[0]*(len(subset)-1)]
        return int(all(rank_mod(r+unit) > rank_mod(r) for r in [rels, dual]))

    queries = 0
    for t in range(1, 11):
        for sub in combinations(vertices, t):
            edges = [(x, y) for x, y in all_edges if x in sub and y in sub]
            if len(groups(sub, edges)) == 1:
                assert rank_query(sub, edges, 1) == rank_query(sub, edges, -1)
                queries += 1
    assert rank_query(vertices, cycle, 1) == 1
    assert rank_query(vertices, cycle, -1) == 0
    assert rank_query(vertices, all_edges, 1) == 0

    arrows = 0
    for flip in (1, -1):
        graph, edges = [], []
        for x in sorted(grid, key=sum):
            if x in vertices:
                graph.extend([(x, 0), (x, 1)])
                for a, b in all_edges:
                    if b == x:
                        v = sign((a, b), flip)
                        for j in (0, 1):
                            to = (j if v == 1 else 1-j) if v else 0
                            edges.append(((a, j), (x, to)))
            elif sum(x) >= 3:
                edges.extend((u, (x, 0)) for u in graph if below(u[0], x))
                graph.append((x, 0))
        parts = {}
        for x in grid:
            v = {a for a in graph if below(a[0], x)}
            p = groups(v, [(a, b) for a, b in edges if a in v and b in v])
            assert max(0, len(p)-1) == int(x in vertices)
            parts[x] = p
        for a, b in all_edges:
            s = next(s for s in parts[b] if (b, 0) in s)
            value = int((a, 0) in s)-int((a, 1) in s)
            assert value == sign((a, b), flip)
            arrows += 1
    return dict(connected_induced_queries=queries, graph_signs=arrows,
                total_occupied=10, nonzero_cycle=10, comparisons=len(all_edges))


def check_matching_graphs():
    # Realize all 2x2 label arrays on the common 6x6 grade square.
    grades = list(product(range(6), repeat=2))
    pairs = [((x, y), (x+1, y)) for x in (0, 2) for y in (4, 5)]
    checks = 0
    for mask in product((0, 1), repeat=4):
        selected = {edge for edge, bit in zip(pairs, mask) if bit}
        used = set().union(*selected) if selected else set()
        boxes = [(x, x) for x in grades]+pairs
        # Every edge joins the hub or a private first vertex to an auxiliary.
        # Thus components outside the hub are exactly the isolated vertices.
        components = {}
        for x in grades:
            isolated = []
            for a, b in boxes:
                active = (a, b) in selected if a != b else a not in used
                birth = a if active else (6, 6)
                upper = (b[0]+1, b[1]+1) if active else (6, 6)
                aux = ((upper[0], birth[1]), (birth[0], upper[1]))
                if below(birth, x) and not any(below(t, x) for t in aux):
                    isolated.append((a, b))
            assert len(isolated) == 1
            components[x] = isolated[0]
        for x, y in product(grades, repeat=2):
            if below(x, y):
                assert (components[x] == components[y]) == (x == y or (x, y) in selected)
                checks += 1
    return checks


def check_pulses():
    """The gap-count penalty is checked with exact Chebyshev arithmetic."""
    from math import isqrt
    count = 0
    for h, m in [(2, 18), (4, 40), (7, 64), (12, 96)]:
        L = isqrt((16*m-1)//h)+1
        for z in range(-h, m+1):
            t = 1-2*F(z, m)
            prev, curr = F(1), t
            for _ in range(2, L+1):
                prev, curr = curr, 2*t*curr-prev
            U = (1-curr)/(L*L*(1-t)) if z else F(1)
            a = 4
            B = prod(1-F(z, i) for i in range(1, h+1))*U**(a*h)
            if z < 0:
                assert abs(B) <= 3**(12*a*h)
            elif z == 0:
                assert B == 1
            elif z <= h:
                assert B == 0
            else:
                assert abs(B)*comb(z+h, h) <= F(1, 2**(a*h))
            count += 1
    return count


def check_block_table():
    # Nonlinear pattern occurrence on a tuple table. One axis uses windows
    # of length two and requires three raw levels for the length-two block.
    n, k = 6, 4
    cards = list(combinations(range(n), k))
    picks = list(combinations(range(k), 3))
    cols = list(combinations(range(k), 2))
    raw1 = list(combinations(range(n), 3))
    raw2 = list(combinations(range(n), 2))

    def pattern(x, y):
        return tuple((3*a + b*b + (b-a)*j + 2*j) % 5 < 2
                     for a, b in zip(x, x[1:]) for j in y)

    def factor(x, u):
        xx = (-1,)+x+(n,)
        uu = (-1,)+u+(k,)
        return prod(comb(xx[j+1]-xx[j]-1, uu[j+1]-uu[j]-1)
                    for j in range(len(x)+1))

    terms = 0
    for u, v in product(picks, cols):
        direct = Counter(pattern(tuple(a[i] for i in u), tuple(b[j] for j in v))
                         for a, b in product(cards, repeat=2))
        expected = Counter()
        for x, y in product(raw1, raw2):
            expected[pattern(x, y)] += factor(x, u)*factor(y, v)
        assert direct == expected
        terms += sum(direct.values())
    return terms


def check_periods():
    # Pattern at a first discrepancy, oriented so the prefix agrees.
    count = 0
    for x, y in product(product((0, 1), repeat=5), repeat=2):
        if x[:2] == y[:2] and x[2] != y[2]:
            assert x[1:] != x[:-1] or y[1:] != y[:-1]
            count += 1
    for r in (2, 3):
        def key(z):
            return sum(x*5**i for i, x in enumerate(z))
        shifts = [a for a in product((-1, 0, 1), repeat=r) if key(a) < 0]
        for a, b in product(shifts, repeat=2):
            c = tuple(x+y for x, y in zip(a, b))
            assert key(c) < 0 and max(map(abs, c)) <= 2
            count += 1
    return count


def check_laws():
    # The scalar estimates used in the all-dimension determinant proof.
    k = 10**7
    assert F(28000*3, k) < F(1, 100)
    assert all(2*(3**m)*14000*m*m*100 < k**m for m in range(1, 32))
    assert 1+24*(1+3)+352*(1+36) <= 14000
    assert F(32, 32**2)/(1-F(9, 32)) < F(1, 8)
    assert 32*34 == 1088
    return True


if __name__ == "__main__":
    out = {
        "rank_changes": check_rank_changes(),
        "dense": [check_dense(n, m) for n, m in (
            ((8, 8), (3, 3)), ((8, 12), (3, 4)))],
        "endpoint_orthogonality": check_endpoint(),
        "subsampling_eigenvectors": check_spectrum(),
        "binary_injectivity_without_cubic_peaks": check_strict_example(),
        "adjacent_weights": check_edges(),
        "gap_coefficients": check_gap_identity(),
        "common_mask_block_weights": check_principal_blocks(),
        "principal_simulation": check_simulation(),
        "tuple_moment_coefficients": check_tuple_moments(),
        "binomial_inverse_and_collapse": check_gap_filter(),
        "thin_unresolved_cover_orders": check_thin_prefixes(),
        "two_hexagons": check_hexagons(),
        "matching_graph_arrow_checks": check_matching_graphs(),
        "gap_count_penalties": check_pulses(),
        "nonlinear_window_pattern_masks": check_block_table(),
        "period_orientations": check_periods(),
        "scalar_checks": check_laws()
    }
    print(json.dumps(out, indent=2))
