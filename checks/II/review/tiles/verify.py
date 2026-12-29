"""Finite checks for REPORT.md. Standard Python 3.9+, no third-party packages."""
from itertools import product
from collections import Counter
import json


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(A, B, p):
    return [[sum(a*b for a, b in zip(row, col)) % p
             for col in zip(*B)] for row in A]


def mv(A, x, p):
    return [sum(a*b for a, b in zip(row, x)) % p for row in A]


def inverse(A, p):
    n = len(A)
    rows = [a+e for a, e in zip(A, eye(n))]
    for i in range(n):
        j = next((j for j in range(i, n) if rows[j][i] % p), None)
        if j is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        s = pow(rows[i][i], -1, p)
        rows[i] = [s*a % p for a in rows[i]]
        for k in range(n):
            if i != k:
                t = rows[k][i]
                rows[k] = [(a-t*b) % p for a, b in zip(rows[k], rows[i])]
    return [a[n:] for a in rows]


def gate(A, u, v, p):
    # u,v are sparse vectors encoded as signed indices 1,...,n.
    vec = [0]*len(A)
    for j in u:
        vec[abs(j)-1] += 1 if j > 0 else -1
    out = mv(A, vec, p)
    return sum((1 if j > 0 else -1)*out[abs(j)-1] for j in v) % p


def ten(p):
    cases = 0
    for x, y, z, d in product(range(p), repeat=4):
        A = [[1, x, 0, 0, 1, 0], [y, x*y+1, 0, 0, 0, -d],
             [0, 0, 1, z, 0, 0], [0, 0, 0, 1, 0, 0],
             [0, 0, 0, 0, 1, x], [0, 0, 0, 0, y-z, x*(y-z)+1]]
        inv = inverse(A, p)
        assert inv and mm(A, inv, p) == eye(6)
        assert inv[1][5] == (d-x*y) % p
        assert gate(A, [5, 3], [1, -3], p) == 0
        assert gate(A, [6, 2], [5, -1], p) == 0
        assert gate(A, [5, 1, 4], [6, -2, 3], p) == 0
        assert gate(A, [2, 4], [5, 1, -3], p) == (x-z) % p
        assert gate(A, [1, 4], [5, 2, -3], p) == (y-z) % p
        assert gate(A, [2, 5, 3], [4, 1, 6, -3], p) == (x+y-z) % p
        assert gate(A, [6, 4], [1, 2, 3], p) == (z-d) % p
        assert gate(A, [2, 5, 3], [4], p) == 0
        assert gate(A, [6, 4], [1], p) == 0
        cases += 1
    return cases


def four(p):
    all_triples = 0
    forced = set()
    for X, Y, R in product(range(p), repeat=3):
        U = [[1, X], [Y, R]]
        inv = inverse(U, p)
        if inv is not None and inv[1][1] == 1:
            forced.add((X, Y, (R-1) % p))
    assert forced == {(x, y, x*y % p) for x, y in product(range(p), repeat=2)}
    roots = {x for x, y, z in forced if x == y and z == (-1) % p}
    expected = {x for x in range(p) if (x*x+1) % p == 0}
    assert roots == expected
    for x, y, z in product(range(p), repeat=3):
        def inner(x0, y0, z0):
            return ((z0*x0+1)*(z0*y0+1)-z0*z0*(x0*y0+1)-1) % p == 0
        assert (inner(x, y, z) and inner(x+1, y, z+1)) == ((x+y-z) % p == 0)
        all_triples += 1
    return dict(addition=all_triples, products=len(forced), roots=sorted(roots))


def three(p):
    count = 0
    for a, x, y, h in product(range(1, p), repeat=4):
        z = x*y % p
        w = (z+h) % p
        if not w:
            continue
        U = [[a, a*x], [a*y, a*w]]
        inv = inverse(U, p)
        assert inv and inv[1][1] == pow(a*h, -1, p)
        assert (a*U[1][1] - U[0][1]*U[1][0]) % p == a*a*h % p
        count += 1
    if p >= 7:
        # For one prime, enumerate *all* matching equalities of three-term sums.
        sums = {}
        for x, y, z in product(range(1, p), repeat=3):
            s = (x+y+z) % p
            forbidden = {0, -x % p, -(x+y) % p, -s % p}
            sums.setdefault(s, []).append(forbidden)
        for arr in sums.values():
            for A, B in product(arr, repeat=2):
                assert len(A | B) <= 6 and len(A | B) < p
    return count


def le(p, q):
    return all(a <= b for a, b in zip(p, q))


def sup(p, q):
    return tuple(max(a, b) for a, b in zip(p, q))


def shift(p, i):
    return tuple(a+i for a in p)


def geom(w):
    # The formulas are homogeneous. These spacings test the support geometry.
    # Use the explicit bound of Section 6.4 for both lists of anchors.
    b = 1000
    d = 10*b
    t = 10*d
    c = 100*(w+1)*t
    T = c*c-d*d
    assert (c-d)*t > c*d+2*(c+d)*b
    assert (c-d)*w*t+c*d+2*(c+d)*b < T
    assert c-d > w*t+2*b
    assert (d+2*b)*(c+d) > c*d+2*(c+d)*b
    poses = [(l*t, -l*t) for l in range(w+1)]
    low = [shift(q, -b) for q in poses]
    high = [shift(q, b) for q in poses]
    top = [sup(u, v) for u, v in zip(high, high[1:])]
    def inside(q):
        return any(le(l, q) for l in low) and any(le(q, u) for u in top)
    for i, q in enumerate(poses):
        for s in (-b, -b+1, 0, 1, 3, 6, b):
            assert inside(shift(q, s))
            assert {k for k, l in enumerate(low) if le(l, shift(q, s))} == {i}
    for u, v in zip(poses, poses[1:]):
        for s in range(7):
            assert inside(shift(sup(u, v), s))
    coords = []
    for k in range(2):
        # All cells in the arrangement of lower and upper support boundaries.
        ax = sorted({u[k]+s for u in low+top for s in (-1, 0, 1)})
        coords.append(ax)
    observed = Counter()
    for q in product(*coords):
        if not inside(q):
            continue
        mask = tuple(i for i, l in enumerate(low) if le(l, q))
        assert len(mask) == 1 or (len(mask) == 2 and mask[1] == mask[0]+1)
        assert not inside(shift(q, t+4*b+1))
        observed[mask] += 1
    assert len(observed) == 2*w+1
    assert all(observed[i,] for i in range(w+1))
    return dict(crossing_width=w, cells=sum(observed.values()), active_sets=len(observed))


def finite_tile_test():
    # Exact bit equation checks for all pairs on a 2x2 torus, including char 2.
    # A small family with at least one solution but no constant solution.
    tiles = [(0, 1, 1, 0), (1, 0, 0, 1)]  # W,E,N,S
    results = {}
    for n in (1, 2, 3):
        legal = 0
        for labels in product(range(2), repeat=n*n):
            def at(i, j):return tiles[labels[i % n+n*(j % n)]]
            ordinary = all(at(i, j)[1] == at(i+1, j)[0] and
                           at(i, j)[2] == at(i, j+1)[3]
                           for i in range(n) for j in range(n))
            for p in (2, 3, 5):
                def polynomial(i, j):
                    me = labels[i % n+n*(j % n)]
                    west = labels[(i-1) % n+n*(j % n)]
                    south = labels[i % n+n*((j-1) % n)]
                    return all(int(me == t)*int(west == s) % p == 0
                               for t, s in product(range(2), repeat=2)
                               if tiles[t][0] != tiles[s][1]) and all(
                               int(me == t)*int(south == s) % p == 0
                               for t, s in product(range(2), repeat=2)
                               if tiles[t][3] != tiles[s][2])
                assert ordinary == all(polynomial(i,j) for i in range(n) for j in range(n))
            legal += ordinary
        results[n] = legal
    assert results == {1:0,2:2,3:0}
    return results


def majority3():
    count = 0
    for x,y,z in product((1,-1),repeat=3):
        legal = [w for w in (1,-1) if (x*w-y*z) % 3]
        assert legal == [-x*y*z]
        assert (-sum((x,y,z,legal[0]))) % 3 == (1 if x+y+z>0 else -1) % 3
        count += 1
    return count


def dimensions():
    b = 1000
    d = 10*b
    t0 = 10*d
    result = {}
    for r,m in ((3,5),(4,7)):
        static = 7+2*m
        assert (static-1)*20 <= b//2
        assert (m-1)*20 <= b//2
        result[r] = dict(m=m,dimension=r+2*r*(m+2),lifetime=t0+4*b+1)
    return result


if __name__ == '__main__':
    out = {'majority':majority3(), 'uniform dimensions':dimensions(), 'ten-dimensional':{p:ten(p) for p in (2,3,5,7)},
           'four-dimensional':{p:four(p) for p in (2,3,5,7,11,13)},
           'three-dimensional':{p:three(p) for p in (2,3,5,7,11)},
           'support-arrangement':[geom(w) for w in (1,2,3,5,8,13,21)],
           'torus':finite_tile_test()}
    print(json.dumps(out, indent=2))
