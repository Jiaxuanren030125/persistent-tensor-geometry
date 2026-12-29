"""Regression checks for Words.tex. Python 3.10+, standard library, no network.

These finite tests concern the stated combinatorial reductions. In particular
they do not instantiate the very large truncation used in the proof, do not
verify the cited number theory and are not a formalization.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
import json, random

rng = random.Random(29122026)


def points(tuples, coeffs, p):
    m = Counter()
    for x, c in zip(tuples, coeffs):
        m[x] = (m[x] + c) % p
    return {x: c for x, c in m.items() if c}


def restrict(x, ix):
    return tuple(x[i] for i in ix)


def project(m, ix, p):
    return points((restrict(x, ix) for x in m), m.values(), p)


def moments(m, p, k, order):
    def rec(x, exp):
        a = 1
        for y, b in zip(x, exp):
            a = (a * pow(y, b, p)) % p
        return a
    return tuple(sum(c * rec(x, a) for x, c in m.items()) % p
                 for a in product(range(order + 1), repeat=k) if sum(a) <= order)


def test_sparse():
    counts = {}
    for p, k, d in ((2, 3, 3), (3, 2, 2), (5, 2, 2), (7, 1, 3)):
        pts = list(product(range(p), repeat=k))
        seen = set()
        for size in range(d + 1):
            for t in combinations(pts, size):
                for co in product(range(1, p), repeat=size):
                    m = dict(zip(t, co))
                    v = moments(m, p, k, 2*d-1)
                    assert v not in seen
                    seen.add(v)
        assert len(seen) == sum(comb(len(pts), n)*(p-1)**n for n in range(d+1))
        counts[f'F{p}^{k},d{d}'] = len(seen)
    return counts


def test_gluing():
    cases = 0
    for p in [2, 3, 5]:
        for d in [2, 3, 4, 5, 6, 7]:
            h = 2*d + 3
            n = h + 4
            for _ in range(90):
                t = [tuple(rng.randrange(p) for _ in range(n)) for j in range(d)]
                co = [rng.randrange(1, p) for _ in t]
                full = points(t, co, p)
                if not full:
                    continue
                ell = len(full)
                ids = []
                while len({restrict(x, ids) for x in full}) < ell:
                    old_size = len({restrict(x, ids) for x in full})
                    j = next(i for i in range(n) if
                             len({restrict(x, ids+[i]) for x in full}) > old_size)
                    ids.append(j)
                assert len(ids) <= ell-1
                pivots = project(full, ids, p)
                assert len(pivots) == ell
                rep = {}
                for i in range(n):
                    sub = project(full, ids+[i], p)
                    assert len(sub) == ell
                    for y, c in sub.items():
                        assert pivots[y[:-1]] == c
                        rep.setdefault(y[:-1], []).append(y[-1])
                got = {tuple(vals): pivots[z] for z, vals in rep.items()}
                assert got == full
                for _ in range(8):
                    variables = set(ids) | set(rng.sample(range(n), d+1))
                    assert len(variables) <= h
                    assert len(project(got, sorted(variables), p)) == ell
                cases += 1
        # A test on the original coordinates alone could lose a violating atom.
        bad = points([(0,0), (1,0), (1,1)], [1,1,-1], p)
        assert project(bad, [0], p) == {(0,): 1}
        assert any(x[0] != 0 for x in bad)
    return cases


def compositions(n, k):
    if k == 1:
        if n:
            yield (n,)
    else:
        for i in range(1, n - k + 2):
            for t in compositions(n-i, k-1):
                yield (i,)+t


def test_walks():
    tested = 0
    max_visits = 0
    for d in (1, 2, 3, 4):
        m, D = 4*d, 4*d*d
        for runs in range(1,d+1):
            for size in range(2, D+1, 2):
                for lengths in compositions(size, runs):
                    disp = sum(a*((-1)**i) for i, a in enumerate(lengths))
                    if abs(disp) not in (0, m):
                        continue
                    for initial in (1,-1):
                        end = disp * initial
                        if end not in (0, m):
                            continue
                        w = tuple(initial*((-1)**i) for i,s in enumerate(lengths)
                                  for _ in range(s))
                        x = [0]
                        for e in w:
                            x.append(x[-1]+e)
                        v = runs-1
                        turns = {x[i] for i in range(1,len(w)) if w[i-1] != w[i]}
                        good = set(range(1,m))-turns
                        assert len(good) > 2*(d-1-v)
                        for j in good:
                            visits = [w[i] for i in range(1,len(w)) if x[i] == j]
                            assert len(visits) <= d
                            assert sum(visits) == int(end != 0)
                            max_visits = max(max_visits, len(visits))
                        tested += 1
    return dict(walks=tested, max_visits=max_visits)


def mul_first(a,b,p,s):
    """Group algebra plus a square-zero ideal: coordinates are (before, after)."""
    t0, tx = a
    u0, ux = b
    out = Counter()
    for (i,j),c in tx.items():
        out[(i,(j+u0)%s)] += c
    for (i,j),c in ux.items():
        out[((i+t0)%s,j)] += c
    return (t0+u0)%s,{w:c%p for w,c in out.items() if c%p}


def test_readout():
    trials = 0
    for d in range(1,9):
        m,D = 4*d,4*d*d
        s = 4*D+1
        for p in (2,3,5,7,11):
            for x,y in product(range(p),repeat=2):
                def positive(a):
                    z = (1,{})
                    for _ in range(m-1):
                        z = mul_first(z,(0,{(0,0):a}),p,s)
                        z = mul_first(z,(1,{}),p,s)
                    return z
                def negative(a):
                    z = (s-1,{})
                    for _ in range(m-1):
                        z = mul_first(z,(0,{(0,0):-a}),p,s)
                        z = mul_first(z,(s-1,{}),p,s)
                    return z
                z = positive(y)
                assert z[0] == m
                assert all(z[1].get((j,m-j),0)==y for j in range(1,m))
                z = mul_first(z,negative(x),p,s)
                assert z[0] == 0
                assert all(z[1].get((j,s-j),0)==(y-x)%p for j in range(1,m))
                assert len(z[1]) == (0 if x==y else m-1)
                trials += 1
    return trials


def test_geometry():
    n = 0
    for w in [2,3,5,10,40,200]:
        # Simultaneous horizontal and vertical channels need disjoint detour interiors.
        points0 = [(0,0),(3,0),(3,1),(7,1),(7,0),(10,0)]
        def expand(way):
            out = [way[0]]
            for (x,y),(a,b) in zip(way,way[1:]):
                h = abs(a-x)+abs(b-y)
                out += [(x+j*(a-x)//h,y+j*(b-y)//h) for j in range(1,h+1)]
            return out
        path = expand(points0)
        owners = {}
        runs = {}
        for x,y in product(range(3),repeat=2):
            for sign in (0,1):
                if (x,y)[sign] == 2:
                    continue
                pts = [(10*x+(a,b)[sign],10*y+(b,a)[sign]) for a,b in path]
                for a in pts[1:-1]:
                    assert a not in owners
                    owners[a] = (x,y,sign)
                for u,v in zip(pts,pts[1:]):
                    j = int(u[1]!=v[1])
                    runs.setdefault((j,u[1-j]),set()).add(min(u[j],v[j]))
        assert max(sum(1 for z in range(i,i+7) if z in row)
                   for row in runs.values() for i in row) <= 6
        # Adjacent layers incomparable, each nonadjacent layer greater in both axes.
        def corner(i):
            a=i//2
            return (4*a+5,4*a) if i%2 else (4*a,4*a+3)
        for i in range(1,w+8):
            for j in range(i+1,w+12):
                x,y = corner(i)
                a,b = corner(j)
                if j == i+1:
                    assert (a-x)*(b-y)<0
                else:
                    assert a>x and b>y
                n += 1
    return n


def test_descent():
    """All admissible source/target selection pairs on random interval sums.

    Each interval is an order interval in the two-copy comparison poset.
    The projections of a source to its centre and the surviving coordinates
    at a target describe the reduced maps.  This covers return-edge parities,
    skipped vertices and overlap at the two staggered middle layers.
    """
    skips, cases, overlaps = 0, 0, 0
    for r in range(1,9):
        for one in (False,True):
            m=2*r+1 if one else 2*r-1
            for _ in range(90):
                dims = []
                for i in range(r):
                    a = rng.randrange(-2,m+2)
                    b = rng.randrange(a,2*m+3)
                    u,v = rng.randrange(2),rng.randrange(2)
                    if a==b:
                        v=u
                    dims.append((a,u,b,v))
                if one:
                    dims.extend((rng.randrange(2*m+2),1,0,1) for _ in range(r))
                    dims = [(a,u,max(a,b),v) for a,u,b,v in dims]
                def at(t,z):
                    return frozenset(j for j,(a,u,b,v) in enumerate(dims) if
                                     a+int(u!=z) <= t <= b-int(v!=z))
                for start in (0,1):
                    c = (r+(r%2!=start)) if one else r
                    middle = {z:at(i,z) for i,z in [(c,start^(c%2))]}
                    mid=next(iter(middle.values()))
                    src=[]
                    def vet(t,z):
                        return at(t,start^(t%2)) & mid
                    for i in range(c-r,c):
                        if vet(i,0)==vet(i+1,0):
                            src.append(({start^(j%2):at(j,start^(j%2)) for j in (i,i+1)},vet(i,0),i))
                    if not src:
                        assert not at(0,start)&mid
                        src=[({start:at(0,start),1-start:set()},set(),None)]
                        skips+=1
                    for orient,t in [(start,0),(start,1),(start,2),(start,m),(1-start,m)]:
                        b=(r+(r%2!=orient)) if one else r-1
                        tar=[]
                        def here(j):
                            return at(t+j,orient^(j%2))
                        mid2=here(b)
                        for j in range(b,b+r):
                            if mid2 & here(j) == mid2 & here(j+1):
                                tar.append(({orient^(h%2):here(h) for h in (j,j+1)},mid2&here(j),j))
                        if not tar:
                            assert not mid2 & here(m)
                            tar=[({orient:set(),1-orient:here(m)},set(),None)]
                            skips+=1
                        for (s,u,i),(e,v,j) in product(src,tar):
                            # A matrix entry survives on each side exactly if
                            # it occurs in the common compressed representation.
                            assert (s[0]&e[0]) == (s[1]&e[1]) == (u&v)
                            if (i,j)==(r-1,r-1) and not one and t==0:
                                overlaps+=1
                            cases+=1
    assert overlaps and skips
    return dict(comparisons=cases, skipped=skips, overlaps=overlaps)


def test_circles():
    def mul(x,y):
        a,b=x;c,d=y
        return (a*c-b*d,a*d+b*c)
    data = {}
    for m in range(3,24,2):
        n=2*m-3
        ts=[(Fraction(1-j*j,1+j*j),Fraction(2*j,1+j*j)) for j in range(1,n+1)]
        assert all(a*a+b*b==1 for a,b in ts)
        assert len({mul(t,t) for t in ts})==n
        assert min(j for j in range(1,n+2,2) if 2*j>=n)==m
        data[m]=n
    return data


if __name__=='__main__':
    print(json.dumps(dict(sparse=test_sparse(), gluing=test_gluing(),
           walks=test_walks(), first_order=test_readout(),
           layer_pairs=test_geometry(), descent=test_descent(),
           circle_sizes=test_circles()),indent=2,sort_keys=True))
