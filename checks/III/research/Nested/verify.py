"""Finite rational checks for Nested.tex. Standard Python 3.10+ only."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil, comb, floor, isqrt
from random import Random

rng = Random(170431)


def draw_step(a, t, z, eps, bits):
    return t + eps * a, tuple(
        (x + eps * a) % (2 * a) + 2 * a * u for x, u in zip(z, bits)
    )


def box_label(box, a, t, z):
    ends = tuple((ceil((l + t - x) / (2 * a)), ceil((r - t - x) / (2 * a)))
                 for (l, r), x in zip(box, z))
    return ends if all(l < r for l, r in ends) else ()


def check_steps():
    tested = 0
    for d in (1, 2, 3):
        seen = Counter()
        boxes = [((Q(-5), Q(8)),) * d, ((Q(1, 3), Q(4)),) * d,
                 tuple((Q(-i - 1), Q(9 - i)) for i in range(d))]
        for ti, zi, eps, bits in product(range(2, 4), product(range(4), repeat=d),
                                          (1, 2), product(range(2), repeat=d)):
            t, z = Q(ti, 2), tuple(Q(i, 2) for i in zi)
            tp, zp = draw_step(1, t, z, eps, bits)
            seen[tp, zp] += 1
            assert 2 <= tp < 4 and all(0 <= k < 4 for k in zp)
            offsets = [((x - y - eps) / 2, (x - y + eps) / 2)
                       for x, y in zip(zp, z)]
            assert all(i.denominator == 1 for pair in offsets for i in pair)
            for box in boxes:
                fine = box_label(box, 1, t, z)
                via_arrows = tuple((ceil((l - u) / 2), ceil((r - v) / 2))
                                   for (l, r), (u, v) in zip(fine, offsets))
                if any(l >= r for l, r in via_arrows):
                    via_arrows = ()
                assert via_arrows == box_label(box, 2, tp, zp)
                tested += 1
        assert len(seen) == 4 * 8**d and set(seen.values()) == {1}
    return tested


def label(bars, a, t, z):
    """Exact sampled barcode on integer indices, including multiplicity."""
    return tuple(sorted((i, j) for l, r in bars
                        if (i := ceil((l + t - z) / (2 * a)))
                        < (j := ceil((r - t - z) / (2 * a)))))


def moment(power, offset, s, t, c, d):
    """Integral from s to t of (2x + offset)^power (c + dx)."""
    def term(n):
        return (t**n - s**n) / n
    return sum(comb(power, k) * 2**k * offset**(power - k) *
               (c * term(k + 1) + d * term(k + 2)) for k in range(power + 1))


def chambers(library, a):
    """All full-dimensional (time,phase) chambers, split further at wall crossings."""
    b = 2 * a
    walls = {(Q(0), 0), (b, 0)}
    for bars in library:
        for l, r in bars:
            for x, sign in [(l, 1), (r, -1)]:
                for k in range(floor(x / b) - 3, floor(x / b) + 4):
                    c = x - k * b
                    if max(c + sign*a, c + sign*b) >= 0 and min(c + sign*a, c + sign*b) <= b:
                        walls.add((c, sign))
    times = {a, b}
    for (c, d), (e, f) in product(walls, repeat=2):
        if d != f and a < (w := (e - c) / (d - f)) < b:
            times.add(w)
    times = sorted(times)
    mass = Q(0)
    for s, t in zip(times, times[1:]):
        u = (s + t) / 2
        rows = sorted((c + d * u, c, d) for c, d in walls if 0 <= c + d*u <= b)
        for (z1, c1, d1), (z2, c2, d2) in zip(rows, rows[1:]):
            args = (s, t, c2-c1, d2-d1)
            area = moment(0, 0, *args)
            assert area > 0
            mass += area
            yield [label(m, a, u, (z1 + z2) / 2) for m in library], args, area, u
    assert mass == a * b


def hist_tv(labels):
    n = len(labels) // 2
    l, r = Counter(labels[:n]), Counter(labels[n:])
    return (Q(sum(abs(l[i] - r[i]) for i in l.keys() | r.keys()), 2*n),
            Q(sum((l[i] - r[i])**2 for i in l.keys() | r.keys()), 2*n*n))


def check_exact():
    h = Q(1, 2)
    library = []
    for x, y in [(0, 0), (1, 1), (1, 0), (0, 1)]:
        library.append([(12*(2*r+k)+(2*k+r)*h+bit*h, 12*(2*r+k)+(2*k+r)*h+6)
                        for r, bit in enumerate((x, y)) for k in range(2)])
    cells = 0
    for p in (1, 2, 3):
        start = Q(1, 4)
        total = 2 * start**p / (2**p-1)
        exact_c = Q(0)
        cross = [Q(0)] * 4
        for j in range(-2, 3):
            a = Q(2)**j
            for labs, args, area, _ in chambers(library, a):
                cells += 1
                tv, mmd = hist_tv(labs)
                assert tv == (a < h) and tv == 2*mmd
                total += a**(p-2) * area * tv
                wt = ((moment(p, 6*a, *args) + moment(p, 8*a, *args))/2
                      - moment(p, 2*a, *args))
                exact_c += wt * tv / (2*a*a)
                for i, (x, y) in enumerate(product(labs[:2], labs[2:])):
                    cross[i] += a**(p-2) * area * (x != y)
        # For a<h the exact weighted sum telescopes to the mean diameter cap at h.
        base = (6**(p+1)-4**(p+1)) * Q(1, 2*(p+1))
        exact_c += base * start**p
        assert total == 2*h**p/(2**p - 1)
        assert exact_c == base * h**p and min(cross) >= 1
    for shift in (0, 2*h):
        population = []
        for flip in range(2):
            for s in product((0, 1), repeat=4):
                bars = []
                for i, bit in enumerate(s):
                    x = 24*i + i*h
                    y = x + 12 + shift
                    bars += [(x + bit*h, x + 4), (y, y + 4 - (bit ^ flip)*h)]
                population.append(bars)
        for a in (Q(1, 4), h, Q(1), Q(2)):
            prob = Q(0)
            for labs, args, area, time in chambers(population, a):
                cells += 1
                tv, _ = hist_tv(labs)
                assert tv in {0, 1}
                if tv and a >= h:
                    assert (2*a-time < h if not shift else time-a < h)
                prob += area * tv / (2*a*a)
            assert prob == (1 if a < h else 0 if a > 1 else h/(2*a))
    return cells


def partition(seq):
    by_label = defaultdict(list)
    for i, x in enumerate(seq):
        by_label[x].append(i)
    return tuple(sorted(tuple(v) for v in by_label.values()))


def projection(block, m):
    v = {i: max(Q(0), x) for i, x in block.items()}
    s = sum(v.values())
    if s <= m:
        v[min(v)] += m - s
        return v
    return {i: a*m/s for i, a in v.items()}


def tv(x, y):
    return sum(abs(x[i]-y[i]) for i in x) / 2


def correct(path, raw):
    out = [{path[-1][0]: Q(1)}]
    for nodes in reversed(path[:-1]):
        q = {}
        for parent, mass in out[-1].items():
            block = {child: raw[nodes][child] for child in nodes if child[0] in parent}
            assert all(set(child) <= set(parent) for child in block)
            q.update(projection(block, mass))
        assert sum(q.values()) == 1 and min(q.values()) >= 0
        out.append(q)
    return out[::-1]


def race_loss(x, y):
    if min(sum(x.values()), sum(y.values())) == 0:
        return Q(0)
    agree = sum(1 / sum(max(x[k]/x[i], y[k]/y[i]) for k in x)
                for i in x if x[i]*y[i])
    mismatch = 1 - agree
    assert mismatch * sum(max(x[i], y[i]) for i in x) <= 2*tv(x, y)
    return mismatch


def check_flow():
    """Compress a finite exact quadrature for a hierarchy of six single-bar modules."""
    bars = [[], [(0, 16)], [(6, 16)], [(0, 12)], [(6, 12)], [(-4, 12)]]
    edges, caps = Counter(), Counter()
    weights = Counter()
    for j in range(3):
        a = 2**j
        prob = Q(1, 32*a*a)
        for it, iz, e, u in product(range(2*a, 4*a), range(4*a), (1, 2), (0, 1)):
            t, z = Q(it, 2), Q(iz, 2)
            tp, (zp,) = draw_step(a, t, (z,), e, (u,))
            child = partition([label(x, a, t, z) for x in bars])
            parent = partition([label(x, 2*a, tp, zp) for x in bars])
            edge = j, child, parent
            edges[edge] += prob
            caps[edge] += prob * (2*tp + 4*a)
            weights[child] += prob * ((2*tp + 4*a)-(2*t+2*a))
    assert all(sum(v for (i, _, _), v in edges.items() if i == j) == 1 for j in range(3))
    root = (tuple(range(len(bars))),)
    leaves = tuple((i,) for i in range(len(bars)))
    paths = []
    flow = edges.copy()
    while flow.total():
        path, es = [leaves], []
        for j in range(3):
            e = next(k for k, v in flow.items() if v and k[:2] == (j, path[-1]))
            path.append(e[2])
            es.append(e)
        assert path[-1] == root
        mass = min(flow[e] for e in es)
        for e in es:
            flow[e] -= mass
        paths.append((mass, path, [caps[e]/edges[e] for e in es]))
    assert sum(m for m, _, _ in paths) == 1
    for s in range(80):
        raw = [{blocks: {b: Q(rng.randrange(-4, 8), 5) for b in blocks}
                for blocks in weights} for _ in range(2)]
        if s % 2 == 0:
            for r in raw:
                values = [Q(rng.randrange(1, 10)) for _ in bars]
                for blocks in r:
                    r[blocks] = {b: sum(values[i] for i in b)/sum(values) for b in blocks}
        cost, race = Q(0), Q(0)
        for m, path, radii in paths:
            x, y = [correct(path, r) for r in raw]
            for j, d in enumerate(radii):
                u, v = tv(x[j], y[j]), tv(x[j+1], y[j+1])
                assert 0 <= u-v <= 2*tv(*(r[path[j]] for r in raw))
                cost += m * d * (u-v)
                if s % 2 == 0:
                    assert x[j] == raw[0][path[j]] and y[j] == raw[1][path[j]]
                    loss = Q(0)
                    for parent in path[j+1]:
                        block = lambda r: {k: val for k, val in r.items() if k[0] in parent}
                        loss += min(x[j+1][parent], y[j+1][parent])*race_loss(block(x[j]), block(y[j]))
                    assert loss <= 2*u
                    race += m * d * loss
        norm = sum(w*tv(*(r[node] for r in raw)) for node, w in weights.items())
        assert cost <= Q(22, 5)*norm and race <= Q(22, 5)*norm
    return len(paths), len(edges)


def check_rank_two():
    """Anchor and overlap tests for the two-dimensional family over F_2."""
    # An invertible linear map of F_2^2 sends the two basis vectors to
    # distinct nonzero vectors. Encode nonzero vectors by 1,2,3.
    gl2 = [(u, v) for u, v in product((1, 2, 3), repeat=2) if u != v]
    assert len(gl2) == 6
    tests = 0
    for m in (2, 4, 8, 16):
        R, L = 4, 32
        anchors = [(32*i + Q(2*i, m), -L*i) for i in range(m+1)]
        corners = [(anchors[i][0], anchors[i-1][1]) for i in range(1, m+1)]

        def below(u, v):
            return u[0] <= v[0] and u[1] <= v[1]

        def shift(u, h):
            return u[0]+h, u[1]+h

        def active(p):
            if p[0] >= anchors[-1][0]+L or p[1] >= L:
                return ()
            if any(p[0] >= x+R and p[1] >= y for x, y in corners):
                return ()
            return tuple(i for i, v in enumerate(anchors) if below(v, p))

        for h in (Q(0), Q(1, 3), R-Q(1, 7)):
            assert all(active(shift(v, 2*h)) == (i,) for i, v in enumerate(anchors))
            assert all(active(shift(v, h)) == (i, i+1) for i, v in enumerate(corners))
        assert not any(active(shift(v, R)) for v in corners)

        # Critical shell a=1. The smallest shifted lower lattice points
        # above adjacent anchors have join equal to the rounded overlap.
        # The phase probability is linear down to zero on [1,1+1/m].
        t = 1 + Q(1, 2*m)
        b, disagreements = 2, 0
        for q in range(2*m):
            z = Q(2*q+1, 2*m), Q(1, 5)

            def rounded(v):
                return tuple(y-t+b*ceil((x+t-y)/b) for x, y in zip(v, z))

            assert all(active(shift(rounded(v), 2*t)) == (i,)
                       for i, v in enumerate(anchors))
            prescribed_maps = {(u, v) for u, v in gl2 if u == 1}
            for i, v in enumerate(corners):
                assert rounded(v) == tuple(map(max, zip(rounded(anchors[i]),
                                                         rounded(anchors[i+1]))))
                overlap = bool(active(shift(rounded(v), 2*t)))
                assert overlap == ((z[0]-t-v[0]) % b < R-2*t)
                if not overlap:
                    prescribed_maps = set(gl2)
            disagreements += not any(u == 2 for u, v in prescribed_maps)
            tests += 1
        assert disagreements == m
        critical = Q(disagreements, 2*m*m)
        assert critical == Q(1, 2*m)
        for p in (1, 2, 3, 4):
            cost = 4/(Q(2)**p - 1) + 4*critical
            best_ratio = Q(4, 4**p*(2**p - 1))
            assert cost/R**p - best_ratio == Q(2, m*R**p)
    return tests


def check_restrictions():
    """Exhaustive natural isomorphism tests on induced F2 zigzags."""
    gl2 = {(u, v) for u, v in product((1, 2, 3), repeat=2) if u != v}
    cases = 0
    for m in range(2, 6):
        # A missing vertex cuts the zigzag. At a surviving endpoint,
        # the first coordinate is the image of the generator of its line.
        choices = [{(1, 0)}] + [gl2]*(2*m-1) + [{(2, 0)}]
        for mask in product((0, 1), repeat=2*m+1):
            prev = None
            compatible = True
            for i, present in enumerate(mask):
                if not present:
                    prev = None
                    continue
                current = choices[i]
                if prev is not None:
                    current = {a for a in current if any(
                        a[0] == b[0] and (a[1] == b[1] or not a[1]*b[1])
                        for b in prev)}
                if not current:
                    compatible = False
                    break
                prev = current
            assert compatible == (not all(mask))
            cases += 1
    return cases


def check_binomial():
    count = 0
    for n in range(2, 25):
        score = [isqrt(min(k, n-k) - 1) + 1 if 0 < k < n else 0 for k in range(n+1)]
        assert max(abs(a-b) for a, b in zip(score, score[1:])) == 1
        for j in range(25):
            u = Q(j, 24)
            pr = [comb(n, k)*u**k*(1-u)**(n-k) for k in range(n+1)]
            z = sum(p*abs(k-n*u) for k, p in enumerate(pr))
            v = sum(p*f for p, f in zip(pr, score))
            assert z <= 5*v and v <= 8*z
            count += 1
    return count


def check_reference_solver():
    """Optional cross-check against the separate barcode command-line tool."""
    from barcode import solve
    import random
    r=random.Random(12716)
    for case in range(16):
        p=case%4+1
        n=case%3+1
        def one():
            points=sorted(r.sample(range(-8,11),4))
            return [(Q(points[i],2),Q(points[i+1],2)) for i in range(0, r.choice([0,2,4]),2)]
        lib=[one() for _ in range(2*n)]
        if case==5: lib[1]=lib[-1]
        if case==0: lib=[[],[]]
        A=[{'weight':Q(1,n),'bars':bars} for bars in lib]
        out=solve(dict(mu=A[:n],nu=A[n:],p=p))
        a0=Q(1,32)
        T,U,M=Q(0),Q(0),Q(0)
        t0,s0=hist_tv([tuple(x) for x in lib])
        T+=2*a0**p*t0/(2**p-1)
        M+=2*a0**p*s0/(2**p-1)
        U+=Q(6**(p+1)-4**(p+1),2*p+2)*a0**p*t0
        for j in range(-5,4):
            a=Q(2)**j
            for labels,args,area,time in chambers(lib,a):
                tv,sq=hist_tv(labels)
                T+=tv*area*a**(p-2)
                M+=sq*area*a**(p-2)
                U+=tv*((moment(p,6*a,*args)+moment(p,8*a,*args))/2-moment(p,2*a,*args))/(2*a*a)
        assert (Q(out['T_p']),Q(out['C_p']),Q(out['affine_mmd_squared'])) == (T,U,M), (case,out,T,U,M)
    print('Matched independent time-phase integration on 16 deterministic cases for p=1,2,3,4.')
    for p in [1,2,3,4]:
        s={'weight':'0','bars':[[2**48,2**48+1]]}
        x={'mu':[{'weight':'1','bars':[[0,1],[3,4]]},s], 'nu':[{'weight':'1','bars':[[0,'3/2']]}],'p':p}
        y=solve(x)
        assert Q(y['plan_p_cost_upper_bound'])<=Q(y['box_p_cost_upper_bound'])
    print('Additional four cases with a zero-weight row near 2^48 passed.')
    for p in [1, 2, 3, 4]:
        def translated(offset):
            template = dict(mu=[dict(weight=1, bars=[[offset, offset+1]])],
                            nu=[dict(weight=1, bars=[[offset+Q(1, 16), offset+1]])], p=p)
            output = solve(template)
            return tuple(output[key] for key in ('T_p', 'C_p', 'affine_mmd_squared'))
        assert translated(Q(0)) == translated(2**48+Q(1, 3))
    print('Four exact metric comparisons passed under translation by 2^48+1/3.')


if __name__ == "__main__":
    import sys
    if "--solver" in sys.argv:
        check_reference_solver()
    print("Uniform transitions and box image tests:", check_steps())
    print("Exact one-parameter chamber tests:", check_exact())
    print("Compressed paths and positive edges:", check_flow())
    print("Rank-two anchor and overlap tests:", check_rank_two())
    print("Induced F2 zigzag isomorphism tests:", check_restrictions())
    print("Binomial checks:", check_binomial())
    print("All finite checks passed. These checks do not verify the general theorems.")

