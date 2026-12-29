"""Finite checks for Orders. Run with Python 3.10 or later without -O.

Each lookup concerns a rank count, never individual summand labels.  Thresholds
in the decoder are indexed from 1 to k, so label h passes precisely cuts <= h.
All calculations after the simulated oracle are exact.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product, permutations
from math import comb, factorial
from random import Random


def order(n, d):
    assert 1 <= d <= n
    return d.bit_length() - int((d & (d - 1)) == 0 and n % d != 0)


def rows(*shape):
    return tuple(product(*(range(t) for t in shape)))


def below(a, b):
    return all(x <= y for x, y in zip(a, b))


def le(p, a, b):
    return a[1] <= b[1] and below(p[a[0]], p[b[0]])


def compress(p, q):
    return tuple(sorted(a for a in set(q) if not any(
        a != b and le(p, a, b) for b in q)))


@lru_cache(None)
def queries(p, k):
    probes = tuple(product(range(len(p)), range(1, k+1)))
    return tuple(q for j in range(1, min(k*len(p), len(p))+1)
                 for q in combinations(probes, j) if compress(p, q) == q)


def universe(p, k):
    return tuple(x for x in product(range(k+1), repeat=len(p))
                 if all(x[i] >= x[j] for i in range(len(p)) for j in range(len(p))
                        if below(p[i], p[j])))


def rank(x, q, shift=0):
    return sum(all(t[i] >= j+shift for i, j in q) for t in x)


def metric(t, u):
    return max(abs(a-b) for a, b in zip(t, u))


def match(x, y):
    @lru_cache(None)
    def cost(i, remaining):
        if i == len(x):
            return 0
        return min(max(metric(x[i], y[j]), cost(i+1, remaining[:a]+remaining[a+1:]))
                   for a, j in enumerate(remaining))
    return cost(0, tuple(range(len(y))))


@lru_cache(None)
def basis(p, pref, deg):
    """Independent monomial evaluations spanning all degree <= deg."""
    pivots, out = {}, []

    def add(q):
        u = [F(all(t[i] >= j for i, j in q)) for t in pref]
        v = tuple(u)
        for j, row in sorted(pivots.items()):
            if u[j]:
                u = [a - u[j]*b for a, b in zip(u, row)]
        if any(u):
            j = next(j for j, a in enumerate(u) if a)
            pivots[j] = tuple(a/u[j] for a in u)
            out.append((q, v))

    add(())
    probes = {(i, c) for t in pref for i, c in enumerate(t) if c}
    for _ in range(deg):
        if len(pivots) == len(pref):
            break
        for q, _ in tuple(out):
            for b in sorted(probes):
                add(compress(p, q+(b,)))
                if len(pivots) == len(pref):
                    break
            if len(pivots) == len(pref):
                break
    return tuple(out)


def solve(matrix, labels, limits):
    # Independent equations, at most one free variable. In the latter case
    # each prefix stands for exactly one distinct profile.
    a = [list(r) + [F(v)] for r, v in zip(matrix, labels)]
    n = len(limits)
    piv = []
    for i in range(n):
        j = next((j for j in range(len(piv), len(a)) if a[j][i]), None)
        if j is None:
            continue
        t = len(piv)
        a[t], a[j] = a[j], a[t]
        a[t] = [x/a[t][i] for x in a[t]]
        for u in range(len(a)):
            if u != t and a[u][i]:
                a[u] = [x-a[u][i]*y for x, y in zip(a[u], a[t])]
        piv.append(i)
    assert len(piv) == len(a) >= n-1
    missing = list(set(range(n))-set(piv))
    candidates = []
    for z in ([0, limits[missing[0]]] if missing else [0]):
        x = [F(0)]*n
        if missing:
            x[missing[0]] = F(z)
        for row, i in zip(a, piv):
            x[i] = row[-1] - sum(row[j]*x[j] for j in missing)
        if all(v.denominator == 1 and 0 <= v <= c and
               (not missing or v in (0, c)) for v, c in zip(x, limits)):
            candidates.append(tuple(map(int, x)))
    assert len(candidates) == 1
    return candidates[0], bool(missing)


def decode(p, k, n, d, oracle):
    """Decode solely from oracle(q), using known n, support cap d and cut set."""
    prefix = {(): n}
    singular = 0
    for i in range(len(p)):
        nxt = {}
        stack = [(0, k, prefix, {t:0 for t in prefix})]
        while stack:
            l, h, counts, higher = stack.pop()
            if not counts:
                continue
            if l == h:
                for t, c in counts.items():
                    nxt[t+(l,)] = c
                continue
            cut = (l+h+1)//2
            ids = tuple(counts)
            matrix, data = [], []
            for q, v in basis(p, ids, order(n, d)-1):
                matrix.append(v)
                data.append(oracle(compress(p, q+((i, cut),)))
                            - sum(z for t, z in higher.items()
                                  if all(t[j] >= b for j, b in q)))
            y, s = solve(matrix, data, tuple(counts.values()))
            singular += s
            right = {t: z for t, z in zip(ids, y) if z}
            left = {t: counts[t]-z for t, z in zip(ids, y) if z < counts[t]}
            above = {t: higher[t]+right.get(t, 0) for t in prefix}
            stack.extend([(l, cut-1, left, above), (cut, h, right, higher)])
        prefix = nxt
    return Counter(prefix), singular


def parity(p, k, a, n, d):
    # Ideal with atom switches only along a.  Zero is the empty ideal.
    per = [[], []]
    probes = list(product(range(len(p)), range(1, k+1)))
    for bits in product((0, 1), repeat=len(a)):
        t = [0]*len(p)
        for x in probes:
            if any(le(p, x, y) and (x != y or bit) for y, bit in zip(a, bits)):
                t[x[0]] = max(t[x[0]], x[1])
        per[sum(bits) % 2].append(tuple(t))
    size = len(per[0])
    if size == d:
        assert n % size == 0
        return tuple(tuple(part*(n//size)) for part in per)
    assert size < d
    return tuple(tuple(part + [(0,)*len(p)]*(n-size)) for part in per)


def finite_tests():
    decoded = singular = parity_cases = 0
    for shape, k, max_n in [((3,), 2, 5), ((2,2), 1, 5), ((2,2), 2, 3)]:
        p = rows(*shape)
        q = queries(p, k)
        width = max(map(len, q))
        if len(shape) == 1:
            assert len(q) == sum(comb(len(p), i)*comb(k, i)
                                 for i in range(1, width+1))
        for n in range(1, max_n+1):
            for d in range(1, n+1):
                req = min(width, order(n, d))
                for a in q:
                    if len(a) > req:
                        continue
                    x, y = parity(p, k, a, n, d)
                    assert max(len(set(x)), len(set(y))) <= d
                    assert [b for b in q if rank(x, b) != rank(y, b)] == [a]
                    assert match(x, y) == 1
                    assert any(min(metric(t, u) for u in y) >= 1 for t in x) or \
                           any(min(metric(u, t) for t in x) >= 1 for u in y)
                    parity_cases += 1
                seen = set()
                for x in combinations_with_replacement(universe(p, k), n):
                    if len(set(x)) > d:
                        continue
                    data = tuple(rank(x, b) for b in q if len(b) <= req)
                    assert data not in seen
                    seen.add(data)
                    calls = []

                    def oracle(b):
                        assert 1 <= len(b) <= req
                        calls.append(b)
                        noise = F(49, 100) * (-1)**len(calls)
                        count = rank(x, b)
                        if d == 1:
                            return round(F(count, n)+noise)*n
                        return round(count+noise)

                    result, s = decode(p, k, n, d, oracle)
                    assert result == Counter(x)
                    assert len(calls) <= len(p)*d*k.bit_length()
                    singular += s
                    decoded += 1
    # The exceptional d=4 case can require a rank-three system on four prefixes.
    p = rows(3)
    x = ((3,2,1),(3,2,1),(3,1,0),(2,2,0),(2,1,1))
    z, s = decode(p, 3, 5, 4, lambda q:rank(x, q))
    assert z == Counter(x) and s >= 1
    print("decoded grid multisets including support caps", decoded,
          "| singular systems", singular, "+", s, "| parity tests", parity_cases)


def check_cuts():
    cases = 0
    for k in range(2, 10):
        for mask in range(1 << (k-1)):
            cuts = [0]+[i for i in range(1, k) if (mask >> (i-1)) & 1]+[k]
            raw = max(b-a for a, b in zip(cuts, cuts[1:]))
            for s in range(1, len(cuts)):
                optimum = min(max(b-a for a, b in zip(c, c[1:]))
                              for v in combinations(cuts[1:-1], s-1)
                              for c in [(0,)+v+(k,)])
                if optimum == raw:
                    continue
                i = 0
                for _ in range(s):
                    j = next(j for j in range(i+1, len(cuts)) if cuts[j]-cuts[i] >= optimum)
                    assert i+1 < j
                    i = j-1
                cases += 1
    print("nontrivial finite-cut packings", cases)


def check_erosion():
    tests = 0
    for shape, k, n in [((3,), 3, 2), ((2,2), 2, 2), ((2,), 2, 3)]:
        p = rows(*shape)
        q = queries(p, k)
        width = max(map(len, q))
        allx = tuple(combinations_with_replacement(universe(p, k), n))
        for r in range(1, max(order(n, d) for d in range(1, n+1))+1):
            obs = [b for b in q if len(b) <= r]
            ranks = {x: [[rank(x, b, a) for b in obs] for a in range(k+1)] for x in allx}
            for x, y in combinations(allx, 2):
                d = max(len(set(x)), len(set(y)))
                m = match(x, y)
                e = next(a for a in range(k+1) if all(
                    u <= v for z, w in ((x,y),(y,x))
                    for u, v in zip(ranks[z][a], ranks[w][0])))
                assert e <= m
                if r >= min(order(n, d), len(p)):
                    assert m <= (2*d-1)*e
                if r >= min(order(n, d), width) and e == 0:
                    raise AssertionError("finite nonuniqueness")
                tests += 1
    for d in range(2, 8):
        w = [1]*(d-1)
        w[-1] += 1
        h = 2*d-1
        x = [(h,0)] + [(h+2*i,h) for i in range(1,d) for _ in range(w[i-1])]
        y = [(2*h,0)] + [(h+2*i-1,h) for i in range(1,d) for _ in range(w[i-1])]
        assert match(x,y) == h
        for q in queries(rows(2), 2*h):
            assert rank(x,q,1) <= rank(y,q) and rank(y,q,1) <= rank(x,q)
    print("erosion comparisons", tests, "| sharp examples", 6)


def check_mixing():
    u, v, w, z = (tuple(3*(3-j)+(j-i)%4 for j in range(4)) for i in range(4))

    def mid(x, y):
        return tuple((i+j)//2 for i, j in zip(x,y))

    x, y = (mid(u,w),v,z), (mid(v,z),u,w)
    a = ((1,1,1),(1,1,0),(1,0,1))
    b = ((-1,1,1),(1,0,-1),(1,-1,0))
    for l, r, f, g in ((x,y,a,b),(y,x,b,a)):
        for i, j in product(range(3), repeat=2):
            assert sum(f[i][k]*g[k][j] for k in range(3)) == (i == j)
            assert f[j][i] == 0 or max(v-u for u,v in zip(l[i],r[j])) <= 1
    assert min(metric(t,u) for t in x for u in y) == 1
    assert match(x,y) == 3
    print("mixing certificate over Z before scaling", 1, 3)



@lru_cache(None)
def bottleneck2(x, y):
    """Twice the bottleneck distance, using partial matches."""
    if not x:
        return max((d-b for b,d in y), default=0)
    i = x[0]
    ans = max(i[1]-i[0], bottleneck2(x[1:], y))
    for j, u in enumerate(y):
        ans = min(ans, max(2*metric(i,u), bottleneck2(x[1:], y[:j]+y[j+1:])))
    return ans


def tents2(x, k, n):
    # All vertices of the sorted piecewise linear functions have integral or
    # half-integral abscissas because slopes are 0 and +/-1.
    out = []
    for i in range(2*k+1):
        values = sorted((max(0, min(i-2*b, 2*d-i)) for b,d in x), reverse=True)
        out.extend(values + [0]*(n-len(x)))
    return tuple(out)


def check_landscapes():
    tests = 0
    for k, n in [(6,2), (4,3)]:
        bars = tuple(combinations(range(k+1), 2))
        diagrams = [x for t in range(n+1) for x in combinations_with_replacement(bars, t)]
        landscapes = {x:tents2(x,k,n) for x in diagrams}
        depth = {x:max(sum(b<=j<d for b,d in x) for j in range(k)) for x in diagrams}
        for x, y in combinations(diagrams, 2):
            b = bottleneck2(x,y)
            dist = metric(landscapes[x], landscapes[y])
            assert dist <= b <= (2*max(len(x),len(y))-1)*dist
            assert b <= (2*max(depth[x],depth[y])-1)*dist
            tests += 1
        bottleneck2.cache_clear()
    for n in range(1, 9):
        h = 2*n-1
        x = ((h,3*h),) + tuple((0,3*h+2*i) for i in range(1,n))
        y = ((h,4*h),) + tuple((0,3*h+2*i-1) for i in range(1,n))
        assert bottleneck2(x,y) == 2*h
        assert metric(tents2(x,4*h,n), tents2(y,4*h,n)) == 2
        bottleneck2.cache_clear()
    print("landscape comparisons", tests, "| sharp examples", 8)


def local_gaps(x):
    births = {a for a, b in x}
    deaths = {b for a, b in x}
    def gap(values):
        return min((abs(a-b) for a,b in combinations(values, 2)), default=10**9)
    return gap(births | deaths), min(gap(births), gap(deaths), min(b-a for a,b in x))


def check_local():
    examples = [
        (((1,11),),((2,11),(0,4)),2),
        (((0,24),(20,44)),((0,23),(21,44),(19,25)),3),
        (((5,15),(0,17),(0,19)),((5,20),(0,16),(0,18)),5),
    ]
    for x, y, expected in examples:
        assert bottleneck2(x,y) == 2*expected
        assert metric(tents2(x,44,4),tents2(y,44,4)) == 2
    rng = Random(127)
    tests = equal = local = 0
    for _ in range(2500):
        x = tuple(sorted(tuple(sorted(rng.sample(range(0,75,6),2)))
                         for _ in range(rng.randint(1,4))))
        y = tuple((b+rng.randint(-1,1),d+rng.randint(-1,1)) for b,d in x)
        if rng.randrange(2):
            endpoint = rng.choice(rng.choice(x))
            left = endpoint+rng.randrange(-3,2)
            y += ((left, left+rng.randrange(1,7)),)
        x = tuple((a+5,b+5) for a,b in x)
        y = tuple((a+5,b+5) for a,b in y)
        a,s = local_gaps(x)
        l2 = metric(tents2(x,90,5), tents2(y,90,5))
        b2 = bottleneck2(x,y)
        if l2 < s:
            assert b2 <= 3*l2
            assert all(sum(2*metric(t,u) <= l2 for u in y) >= x.count(t) for t in x)
            tests += 1
            if len(x) == len(y):
                assert b2 == l2
                equal += 1
        if 2*l2 < a:
            assert b2 <= 2*l2
            local += 1
    bottleneck2.cache_clear()
    print("local examples", len(examples), "| first radius", tests,
          "| equal size", equal, "| second radius", local)


def sweep(x, y):
    """Run the constructive depth proof at generic rational tolerance.

    Birth and death coordinates here are integers. Multiply all by a common
    denominator, so the rounded-up departure from the landscape distance is
    small enough to recover the exact inequality on this lattice.
    """
    length = max(len(x), len(y))
    end = max((v for u, v in x+y), default=0)
    depth = max((sum(u <= t < v for u, v in z)
                 for z in (x, y) for t in range(end)), default=0)
    if depth < 2:
        return Counter()
    k = 2*depth-1
    den = 4*(k+1)
    dl2 = metric(tents2(x, end, length), tents2(y, end, length))
    delta = (den//2)*dl2 + 1
    # A bar is (u,v,side,index), keeping even identical occurrences distinct.
    bars = [(den*u,den*v,s,i) for s,z in enumerate((x,y)) for i,(u,v) in enumerate(z)]
    def long(bar):
        return bar[1]-bar[0] > 2*k*delta
    def active(t):
        out = [a for a in bars if a[0] < t < a[1]]
        assert len(out) <= k+1 and all(t not in a[:2] for a in bars)
        return out
    def clusters(points, coordinate):
        out = []
        for bar in sorted(points, key=lambda b:b[coordinate]):
            if not out or bar[coordinate] > out[-1][-1][coordinate]+delta:
                out.append([])
            out[-1].append(bar)
        return out
    def birth(a, s):
        cs = clusters(a, 0)
        return cs, next(u for u in cs if any(i[0] == s for i in u))
    cut = -den
    paired = set()
    cases = Counter()
    while (pending := [b for b in bars if b[0] > cut and long(b)]):
        s = min(b[0] for b in pending)
        t = s+(k+1)*delta
        a = active(t)
        cs, c = birth(a, s)
        earlier = cs[0] != c
        if earlier:
            t -= delta
            a = active(t)
            cs, c = birth(a, s)
        new_cut = c[-1][0]
        assert cut < c[0][0] and new_cut+delta <= t
        assert all(b in c for b in pending if b[0] <= new_cut)
        relevant = [b for b in a if b[0] <= new_cut]
        for f in clusters(relevant, 1):
            z = [b for b in f if b in c]
            parts = [sorted((b for b in z if b[2] == side), key=lambda b:not long(b))
                     for side in (0, 1)]
            if f[0][1] >= t+delta:
                cases["balanced"] += 1
                assert len(parts[0]) == len(parts[1])
            elif earlier and any(long(b) for b in z):
                cases["saturated"] += 1
                assert len(f) == len(a) == k+1
                assert sum(long(b) for b in z) == 1
                assert all(parts)
            elif not earlier:
                cases["initial"] += 1
            for g, h in zip(*parts):
                assert not {g,h} & paired
                assert 2*metric(g[:2], h[:2]) <= den*k*dl2
                paired.update((g,h))
        assert all(b in paired for b in pending if b[0] <= new_cut)
        cut = new_cut
    assert all(b in paired or 2*(b[1]-b[0]) <= 2*den*k*dl2 for b in bars)
    return cases


def check_sweep():
    # Exercise the two search times, duplicate bars, and saturation.
    rng = Random(42)
    events = sweep(((4,17),(0,13)), ((4,15),(0,11)))
    assert events['saturated'] == 1
    for _ in range(2000):
        x, y = [], []
        for block in range(rng.randint(1, 4)):
            for _ in range(rng.randint(1, 5)):
                u = 10 + block*20 + rng.randrange(6)
                v = u + rng.randint(1, 35)
                x.append((u, v))
                u += rng.randint(-2, 2)
                v += rng.randint(-2, 2)
                if u < v:
                    y.append((u,v))
        events += sweep(tuple(x),tuple(y))
    print("landscape sweeps", 2001, "| branch counts", dict(events))


def face_densities(path_lengths):
    """Enumerate five uniform site marks on three parallel paths.

    Row j adds path j. Its threshold is the running minimum of the path
    completion times. Average over site orders and use the ordered-simplex
    volume for the unobserved ranks.
    """
    n = sum(path_lengths)
    marks = (F(3,4), F(1,2), F(1,4))
    out = Counter()
    for perm in permutations(range(1,n+1)):
        hits, off = [], 0
        for length in path_lengths:
            completion = max(perm[off:off+length])
            hits.append(min(hits[-1] if hits else n+1, completion))
            off += length
        breaks = tuple(i for i in range(1,len(hits)) if hits[i] != hits[i-1])
        distinct = sorted(set(hits))
        ranks = [0,*distinct,n+1]
        values = [F(0), *reversed(marks[:len(distinct)]), F(1)]
        factor = F(1)
        for a,b,c,d in zip(values,values[1:],ranks,ranks[1:]):
            factor *= (b-a)**(d-c-1)/factorial(d-c-1)
        out[breaks] += factor
    return out


def box_probability(paths, breaks, width):
    # Independently compute the joint-box probability by inclusion and
    # exclusion on independent path maxima in the graph above.
    levels = [F(3 - sum(c <= i for c in breaks),4) for i in range(len(paths))]
    ans = F(0)
    for bits in product((0,1), repeat=len(paths)):
        thresholds = [a+bit*width for a,bit in zip(levels,bits)]
        term = (-1)**sum(bits)
        for i, length in enumerate(paths):
            term *= 1-max(thresholds[i:])**length
        ans += term
    return ans


def coefficient(values, degree):
    # Lagrange interpolation at widths j/100, exact over Q.
    nodes = [F(j,100) for j in range(len(values))]
    ans = F(0)
    for i, v in enumerate(values):
        terms = [v]
        for j, node in enumerate(nodes):
            if i != j:
                terms = [(a-node*b)/(nodes[i]-node)
                         for a,b in zip([0]+terms, terms+[0])]
        ans += terms[degree]
    return ans


def check_faces():
    models = [(2,2,1), (1,2,2)]
    fs = [face_densities(model) for model in models]
    assert len(fs[0]) == 4 and fs[0].keys() == fs[1].keys()
    nonzero = 0
    for b in fs[0]:
        degree = 1+len(b)
        vals = [[box_probability(model,b,F(j,100)) for j in range(11)]
                for model in models]
        assert all(coefficient(v,degree) == f[b] > 0 for f,v in zip(fs,vals))
        v2 = [(s*s+t*t)/2 for s,t in zip(*vals)]
        second = coefficient(v2,2*degree)
        mean = (fs[0][b]+fs[1][b])/2
        assert second == (fs[0][b]**2 + fs[1][b]**2)/2
        nonzero += int(second > mean*mean)
    assert nonzero
    print("graph face densities", 8, "| two-replica coefficients", 4,
          "| nonzero variances", nonzero)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    finite_tests()
    check_cuts()
    check_erosion()
    check_mixing()
    check_landscapes()
    check_sweep()
    check_local()
    check_faces()
    print("All finite checks passed.")

