"""Small exact checks for Pinned.tex. Run with python verify.py, no packages."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


# Hundredths of the directions credited in the paper, rescaled by 100.
ROWS = (
    (-12,-19,-21,95), (84,-3,35,-41), (-64,-36,11,-67), (37,-76,-38,38),
    (-49,-69,40,35), (-95,15,26,1), (-52,39,-60,-47), (12,10,-95,28),
    (49,65,58,5), (22,-85,25,-41), (26,-30,-63,-66),
)
SIGNS = [((-1)**sum(a > b for a, b in combinations(p, 2)), *p)
         for p in permutations(range(4))]


def det(rows):
    return sum(s*rows[0][i]*rows[1][j]*rows[2][k]*rows[3][l]
               for s, i, j, k, l in SIGNS)


def cover():
    assert det(ROWS[:4])
    norms = []
    for rows in combinations(ROWS, 4):
        d = det(rows)
        if not d:
            continue
        cols = list(zip(*rows))
        for signs in product((-1, 1), repeat=3):
            y = [det(cols[:i] + [(1, *signs)] + cols[i+1:]) for i in range(4)]
            if all(abs(dot(x, y)) <= abs(d) for x in ROWS):
                norms.append(Q(dot(y, y), d*d))
    m = max(norms)
    a = max(dot(x, x) for x in ROWS)
    assert (len(norms), m, a) == (42, Q(98267665,548681817624), 10053)
    assert 1/(m*a) > Q(111,200)
    assert Q(128,255)**2*(1-Q(11,100)**2) < Q(499,1000)**2
    print(f"projectors: {len(norms)} feasible choices, M={m}, A={a}")


def rank(vectors):
    """Binary Gaussian elimination using integers as bit vectors."""
    pivots = {}
    for x in vectors:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def mixed(f, h, generators):
    # f[time][index] is the active capacity, or None if absent.
    for t, c, v in generators:
        assert all(x is not None and x >= c for i, x in enumerate(f[t]) if v >> i & 1)
    for t, row in enumerate(f):
        for i, x in enumerate(row):
            if x is None:
                continue
            avail = [v for r, c, v in generators if r <= t and c >= x-h]
            assert rank(avail) == rank(avail + [1 << i])
    count = 0
    for profile in zip(*f):
        last = None
        for x in profile:
            if x is not None and (last is None or x > last + h):
                count += 1
                last = x
    return count


def mixing():
    for m in range(2, 12):
        f = [[None if t < i-1 else i-1 if t == i-1 else i if t < m else i+m
              for i in range(1, m+1)] for t in range(m+1)]
        g = [(0, 0, 1), (m, 2*m, 1 << (m-1))]
        g += [(j, j, 3 << (j-1)) for j in range(1, m)]
        assert mixed(f, m, g) == 2*m
    points = [0, 1, 2, 3, 4, 6, 7]
    f = [[sum(0 < abs(x-y) <= r for y in points) for x in [1, 4]] for r in range(8)]
    g = [(0,0,1), (0,0,2), (1,2,1), (2,3,3), (3,5,2), (5,5,1)]
    assert mixed(f, 1, g) == 7
    print("mixed generators: ten path examples and strict saving 7 to 6 on two pins")


def components(vertices, edges):
    labels = {v: v for v in vertices}
    for x, y in edges:
        if labels[x] != labels[y]:
            a, b = sorted((labels[x], labels[y]))
            labels = {z: a if c == b else c for z, c in labels.items()}
    return labels


def graph(d, b, L):
    """Run the inclusion graph algorithm on an integer metric, comparing all cells."""
    n = len(d)
    I = range(n)
    def rounded(z):
        if b == 1:
            return z
        x = 1
        while x < z:
            x *= b
        return x
    radii = sorted({rounded(d[i][j]) for i, j in combinations(I, 2)})
    # Each generated vertex carries a fixed original point.  At every sample,
    # this label will induce the component bijection, simultaneously for all maps.
    reps, caps = list(I), [0]*n
    graph_edges = []
    cells, previous = {x: [x] for x in I}, {x: x for x in I}
    cross = {}
    effective = [0]*n
    R = 1
    pruned = samples = 0
    for r in radii:
        while 2*R <= r:
            R *= 2
            parents = {}
            for z, group in cells.items():
                y = next((w for w in parents if 16*d[z][w] <= R), z)
                parents.setdefault(y, []).extend(group)
            cells = parents
        degree = [sum(y <= r for y in row)-1 for row in d]
        for x in I:
            size = max(sum(8*z <= R for z in d[y]) for y in I if 2*d[x][y] <= 5*R)
            outside = sum(z <= 6*R for z in d[x])-size
            u = degree[x] if degree[x] >= size-1 else min(degree[x], outside-1)
            effective[x] = max(effective[x], u)
            pruned += int(effective[x] < degree[x])
        now, members = {}, {}
        for z, group in cells.items():
            old = [previous[y] for y in group if y in previous]
            members[z] = [y for y in group if y in previous]
            best = max(group, key=lambda x: effective[x])
            h = effective[best] // L
            w = max(old, key=caps.__getitem__)
            assert h >= caps[w]
            if h > caps[w]:
                w = len(reps)
                reps.append(best)
                caps.append(h)
            now[z] = w
            graph_edges += [(v, w, caps[v]) for v in old if v != w]
        newcross = {}
        for x, y in combinations(cells, 2):
            c = max((min(effective[i], effective[j]) // L
                     for i in cells[x] for j in cells[y] if d[i][j] <= r), default=-1)
            old = max(cross.get(tuple(sorted((u,v))), -1)
                      for u in members[x] for v in members[y])
            assert old <= c
            if old < c:
                graph_edges.append((now[x], now[y], c))
            newcross[tuple(sorted((x,y)))] = c
        previous, cross = now, newcross
        for k in range(0, n, L):
            A = [i for i in I if degree[i] >= k]
            B = [i for i, c in enumerate(caps) if L*c >= k]
            a = components(A, [(i,j) for i,j in combinations(A, 2) if d[i][j] <= r])
            z = components(B, [(i,j) for i,j,c in graph_edges if L*c >= k])
            pairs = {(z[i], a[reps[i]]) for i in B}
            assert len(pairs) == len(set(z.values())) == len(set(a.values()))
            samples += 1
    return samples, pruned


def line(points):
    return [[abs(x-y) for x in points] for y in points]


def cantor_tests():
    """Count generator quotients using the two incoming images independently."""
    for q in (3,4,5,6):
        n = 1 << q
        X = [sum((i >> j & 1)*4**j for j in range(q)) for i in range(n)]
        f = [sorted(row) for row in line(X)]
        assert all(len(set(row)) == n for row in f)
        counts = [0,0]
        for k in range(n):
            births = 0
            for r in sorted({row[k] for row in f}):
                components_now, horizontal, vertical = set(), set(), set()
                previous = -1
                component = -1
                for i, row in enumerate(f):
                    if row[k] > r:
                        continue
                    if previous < 0 or X[i] - X[previous] > r:
                        component += 1
                    previous = i
                    components_now.add(component)
                    if row[k] < r:
                        horizontal.add(component)
                    if k+1 < n and row[k+1] <= r:
                        vertical.add(component)
                births += len(components_now - (horizontal | vertical))
                for p in (1,2):
                    counts[p-1] += (len(components_now)**p - len(horizontal)**p
                                    - len(vertical)**p + len(horizontal & vertical)**p)
            assert births == n//(1 << k.bit_length())
        assert counts == [n + q*n//2, (3*n*n-n)//2]
        print(f"Cantor n={n}: H0={counts[0]}, H0 tensor square={counts[1]}, C0={n*n}, C0 tensor square={n**3}")


def graph_tests():
    rng = Random(20261229)
    metrics = [line([0,1,2,3,4,5,6,105,106,210,211,212]),
               line([sum((i >> j & 1)*4**j for j in range(4)) for i in range(16)])]
    for _ in range(12):
        p = rng.sample(list(product(range(12), range(12))), 10)
        for dist in (sum, max):
            metrics.append([[dist(abs(a-b) for a,b in zip(x,y)) for y in p] for x in p])
    s = pcount = 0
    for d, b, L in product(metrics, (1, Q(3,2), 2), (1,2,4,8)):
        tests, pruned = graph(d, b, L)
        s += tests
        pcount += pruned
    assert pcount > 0
    print(f"H0: {len(metrics)*12} graph runs, {s} comparison grades, {pcount} suppressed events")

def hit_count(profiles, h, b2):
    spans = set((x[max(0,k-h)], b2*y) for x in profiles for k,y in enumerate(x))
    hits = []
    for a, b in sorted(spans, key=lambda p:p[1]):
        if not hits or hits[-1] < a:
            hits.append(b)
    return len(hits)


def scale_tests():
    tests = 0
    for points in combinations(range(7),4):
        n = len(points)
        f = [sorted(row) for row in line(points)]
        for h, b2 in product(range(n), (1,4)):
            # Enumerate all candidate subsets of right endpoints.
            spans = [(x[max(0,k-h)],b2*y) for x in f for k,y in enumerate(x)]
            radii = sorted({b for _,b in spans})
            brute = next(j for j in range(1,len(radii)+1)
                         if any(all(any(a <= z <= b for z in sel) for a,b in spans)
                                for sel in combinations(radii,j)))
            for p in (1,2,3):
                profiles = [tuple(map(max,zip(*u))) for u in product(f,repeat=p)]
                assert hit_count(profiles,h,b2) == brute
                if b2 == 1 and all(len(set(row)) == n for row in f):
                    assert all(len(set(row)) == n for row in profiles)
            tests += 1
    for n in range(2,13):
        f = [sorted(row) for row in line([2**i for i in range(n)])]
        for L in range(1,n+2):
            assert 1 + sum(i//L for i in range(n)) <= hit_count(f,L-1,1)
            assert hit_count(f,L-1,1) <= 1 + n*(n-1)//(2*L)
    print(f"generator scales: {tests} brute-force cases for each of powers 1, 2, 3")


def multiscale_line():
    # Test finite copies of the relative-error construction, using
    # positions spread over levels and both offset indices.
    U = 1 << 20
    b2 = (1+Q(1,U))**2
    for m,L in ((3,1),(5,2),(8,4)):
        blocks = [[i+Q(j,100*U*L) for j in range(L)] for i in range(m)]
        levels = []
        R = 16*m
        while R <= U//256:
            positions = [(R+2*m*u)+Q(64*R*w,U)
                         for w in range(min(2,U//(128*R)))
                         for u in range(min(m*L,R//(4*m)))]
            levels.append(positions)
            R *= 4
        chosen = [level[i] for i in range(m*L) for level in levels if i < len(level)][:m*L]
        assert len(chosen) == m*L
        points = sum(blocks,[]) + chosen
        spans = []
        for x in chosen:
            for group in blocks:
                a, c = x-max(group), x-min(group)
                assert sum(a <= abs(x-y) <= c for y in points) >= L
                spans.append((a,b2*c))
        spans.sort()
        assert all(c < d for (_,c),(d,_) in zip(spans,spans[1:]))
        assert hit_count([sorted(row) for row in line(points)],L-1,b2) >= 1 + m*m*L
    print("relative scale examples: 3 separated line constructions")


def tensor_profiles(points, p):
    f = [sorted(row) for row in line(points)]
    for x in product(range(len(points)),repeat=p):
        yield x, tuple(map(max,zip(*(f[i] for i in x))))


def exact_mixed_binary():
    """Exhaust all mixed binary generators on the four-point tradeoff block."""
    profiles = [sorted(row)[1:] for row in line((-9,0,10,17))]
    scales = sorted({r for row in profiles for r in row})
    def enlarge(V,x):
        if (V >> x)&1:
            return V
        return V | sum(1 << (v^x) for v in range(16) if (V >> v)&1)
    def cost(times):
        # A flag records the three subspaces for positive degrees as
        # 16-bit masks of binary vectors. Scale zero costs four separately.
        dp = {(1,1,1): 0}
        for t,after in zip(times, list(times[1:])+[1000]):
            for x in range(1,16):
                capacity = min(sum(y <= t for y in row)
                               for i,row in enumerate(profiles) if x >> i & 1)
                if not capacity:
                    continue
                for flag,w in list(dp.items()):
                    f = tuple(enlarge(V,x) if k < capacity else V
                              for k,V in enumerate(flag))
                    dp[f] = min(dp.get(f,1000), w+1)
            needs = [sum(1 << (1 << i) for i,row in enumerate(profiles)
                         if 2*row[k] < after) for k in range(3)]
            dp = {f:w for f,w in dp.items()
                  if all((V&need)==need for V,need in zip(f,needs))}
        return 4 + min(dp.values(), default=1000)
    # Before the first scale, all requests with earlier deadline must be absent.
    feasible = [t for t in combinations(scales,2) if t[0] <= 2*min(scales)]
    assert cost(scales)==11
    assert min(map(cost,feasible))==12
    print("exhaustive F2 optimization: 11 generators unrestricted, 12 at three scales")


def joint_tests():
    """Test the constructive bounds and the separation windows independently."""
    P = [0]
    for d in range(1,5):
        s = 1000**d
        P.extend((-9*s//10, s, 17*s//10))
        n = 3*d+1
        for p in (1,2,3):
            profiles = list(tensor_profiles(P,p))
            assert hit_count([q for _,q in profiles],0,2) == 2*d+1
            for x,q in profiles:
                for j in range(1,d+1):
                    if max(x) > 3*j:
                        continue
                    u = 1000**j
                    old = max(x) <= 3*j-3
                    first = 3*j-2 if old else 1
                    assert 700*u <= q[first]*1000 <= 902*u
                    assert (1698 if old else 1900)*u <= q[3*j]*1000 <= 2600*u
            for t in range(d+1):
                scales = [0]
                for j in range(1,d+1):
                    u = 1000**j
                    scales.extend((14*u//10,26*u//10))
                    if j > d-t:
                        scales.append(175*u//100)
                # Restricted greedy separately per label, using the exact
                # choices of scales from the upper-bound construction.
                used = 0
                for _,q in profiles:
                    last = -1
                    for r in q:
                        if r > last:
                            last = max(z for z in scales if z <= 2*r)
                            assert last >= r
                            used += 1
                count = n**p + 2*sum((3*j+1)**p for j in range(1,d+1))
                count -= sum((3*j-2)**p for j in range(d-t+1,d+1))
                assert used == count
    # The reversed optimization uses a small core here. The activation
    # identities hold for every core size, independently of the asymptotics.
    m, d = 6, 3
    core = [Q(4)**(i-m) for i in range(1,m+1)]
    X = core + [c*1000**j for j in range(1,d+1) for c in (-1,-2)]
    windows = set()
    for x,q in tensor_profiles(X,2):
        if max(x) < m:
            for j in range(1,d+1):
                k,s,u = m+2*j-2,1000**j,core[max(x)]
                assert (q[k],q[k+1]) == (s+u,2*s+u)
                windows.add((q[k+1],2*q[k]))
    spans = sorted(windows)
    assert len(spans) == d*m
    assert all(c < z for (_,c),(z,_) in zip(spans,spans[1:]))
    print("joint costs: 42 budgets with explicit generators, 18 disjoint reverse windows")


def loop_tests(t, d):
    """Verify the rational coordinates, edge delays and binary homology witnesses."""
    U = list(product(range(1,t+1),repeat=d-1))
    m = len(U)
    lam = Q(1,10**5*d*d*m*t*t)
    b = 1+lam/10
    R = 1+2*m*lam
    a = []
    for u in U:
        z = tuple(Q(x,50*d*t) for x in u)
        s = dot(z,z)
        a.append(tuple(x/(1+s) for x in (1-s, *(2*y for y in z))))
    B = [tuple(2*z for z in x) for x in a]
    C = [(-lam*j,)+(0,)*(d-1) for j in range(1,m+1)]
    D = [(Q(5,2),Q(j,100*m))+(0,)*(d-2) for j in range(1,m+1)]
    pts = a + B + C + D
    dist2 = [[sum((u-v)**2 for u,v in zip(x,y)) for y in pts] for x in pts]
    edges = {(i,j): 1 << z for z,(i,j) in enumerate(combinations(range(4*m),2))
             if dist2[i][j] <= R*R}
    assert {(i,j) for i,j in edges if i//m%2 != j//m%2} == {(i,i+m) for i in range(m)}
    assert all(dist2[i][j] <= 1 for group in [list(range(m)), list(range(m,2*m))+list(range(3*m,4*m))]
               for i,j in combinations(group,2))
    # Build the triangle-boundary subspace once in the largest complex.
    tri = [edges[i,j]^edges[i,k]^edges[j,k] for i,j,k in combinations(range(4*m),3)
           if (i,j) in edges and (j,k) in edges and (i,k) in edges]
    base = m-1
    cycles = [edges[i,base]^edges[base,base+m]^edges[i+m,base+m]^edges[i,i+m]
              for i in range(m-1)]
    assert rank(tri+cycles) - rank(tri) == m-1
    for i in range(m):
        radii = [Q(1)] + dist2[i][2*m:3*m]
        base_radii = [Q(1)] + dist2[base][2*m:3*m]
        for j in range(m):
            assert base_radii[j] <= radii[j]
            assert radii[j]*b**4 < radii[j+1] <= R*R
            for r2 in (radii[j], radii[j]*b**4):
                assert sum(x <= r2 for x in dist2[i]) == m+j+1
                assert sum(x <= r2 for x in dist2[i+m]) >= 2*m+1
    print(f"H1: d={d}, n={4*m}, {m} rows, {m-1} cycles modulo triangle boundaries")


if __name__ == "__main__":
    cover()
    mixing()
    graph_tests()
    cantor_tests()
    scale_tests()
    multiscale_line()
    joint_tests()
    exact_mixed_binary()
    for t, d in [(3,2),(7,2),(3,3),(2,4)]:
        loop_tests(t,d)
    print("PASS")
