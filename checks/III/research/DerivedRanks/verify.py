"""Independent small checks for DerivedRanks.tex. Python 3.10+, standard library.

The finite routines use elimination, not the affine radical circuit in the paper.
They test a free model, an erosion sweep, and both families of large gaps.
"""
from fractions import Fraction
from itertools import product
from functools import lru_cache


def rank(vectors):
    """F_2 column rank in packed coordinates."""
    basis = {}
    for v in vectors:
        while v:
            bit = v.bit_length()
            if bit in basis:
                v ^= basis[bit]
            else:
                basis[bit] = v
                break
    return len(basis)


def le(a, b, shift=0):
    return all(x <= y + shift for x, y in zip(a, b))


def staircase(last, disk=False):
    """Free replacement of C_(1,last) for T=L=2 over F_2, h=2.

    (birth, homological degree, tuple of boundary indices). Loop copies
    are identified by the final 2-cell. Tensor with the interval resolution.
    """
    generators = [
        ((0, 0, 0), 0, ()),                        # reduced vertex
        ((0, 4, 0), 1, (0,)), ((2, 2, 0), 1, (0,)), ((4, 0, 0), 1, (0,)),
        ((2, 4, 0), 1, ()), ((4, 2, 0), 1, ()),  # loop copies
        ((2, 4, 0), 2, (1, 2, 4)),
        ((4, 2, 0), 2, (2, 3, 5) if last else (2, 3)),
        ((4, 4, 0), 2, (4, 5)),
    ]
    n = len(generators)
    cone = [((x, y, 2), d+1, (i,) + tuple(j+n for j in bd))
            for i, ((x, y, _), d, bd) in enumerate(generators)]
    generators += cone
    if disk:
        generators += [((1, 1, 0), 0, ()), ((1, 1, 0), 1, (2*n,))]
    for a, d, bd in generators:
        assert all(le(generators[i][0], a) and generators[i][1] == d-1 for i in bd)
        square = 0
        for i in bd:
            for j in generators[i][2]:
                square ^= 1 << j
        assert square == 0
    return generators


def homology(C, p):
    active = [(d, sum(1 << j for j in bd)) for a, d, bd in C if le(a, p)]
    def boundary(d):
        return rank(x for i, x in active if i == d)
    return tuple(sum(i == d for i, _ in active) - boundary(d) - boundary(d+1)
                 for d in range(4))


def chain_maps(C, D, t):
    """Compute both cycle dimension and derived Hom dimension."""
    def entries(k):
        return [(i, j) for i, (a, d, _) in enumerate(C)
                for j, (b, e, _) in enumerate(D) if e == d+k and le(b, a, t)]
    def boundary(k):
        slots = {ij: m for m, ij in enumerate(entries(k-1))}
        for i, j in entries(k):
            c = 0
            for l in D[j][2]:
                c ^= 1 << slots[i, l]
            for h, (_, _, bd) in enumerate(C):
                if i in bd:
                    c ^= 1 << slots[h, j]
            yield c
    cycles = len(entries(0)) - rank(boundary(0))
    return cycles, cycles - rank(boundary(1))


def check_staircase():
    objects = [staircase(0), staircase(1), staircase(0, True)]
    for p in product(range(6), range(6), range(4)):
        x, y, z = p
        A = not (x >= 4 or y >= 4 or (x >= 2 and y >= 2))
        B = (x >= 2 and y >= 4) or (x >= 4 and y >= 2)
        for C in objects:
            assert homology(C, p) == (int(A and z < 2), int(B and z < 2), 0, 0)
    delays = [Fraction(j, 2) for j in range(7)]
    for i, j, t in product(range(3), range(3), delays):
        assert chain_maps(objects[i], objects[j], t)[1] == int(t < 2 and i % 2 == j % 2)
    assert chain_maps(objects[2], objects[2], 0)[0] > chain_maps(objects[0], objects[0], 0)[0]
    print("Staircase free model, 144 grades, 63 Hom complexes and a contractible summand passed")


def exact_sweeps(N=4):
    """Erosion of finite interval sums by their composition supports.

    The endpoint sweep includes half-open faces. Each target interval produces
    a directed bipartite graph of unit entries, one label per edge. Within a
    connected component an endomorphism is scalar since all individual matrix
    units are marked. Distinct component supports cannot be isomorphic.
    """
    def H(P, Q, a):
        return Q[0] <= P[0]+a < Q[1] <= P[1]+a

    def below(A,B):
        return A[0] <= B[0] and A[1] <= B[1] and (A[:2] != B[:2] or A[2] == B[2])

    @lru_cache(20000)
    def both(U, Z, a,b,l):
        src = dest = 0
        components = []
        for R in Z:
            labels = {(i,j) for i,P in enumerate(U) for j,Q in enumerate(U)
                      if H(P,Q,l) and H(Q,R,a) and H(P,R,b)}
            src += len({j for _,j in labels})
            dest += len({i for i,_ in labels})
            while labels:
                c = {labels.pop()}
                while True:
                    S = {(i,j) for i,j in labels if any(i==x or j==y for x,y in c)}
                    if not S:
                        break
                    c |= S
                    labels -= S
                components.append(tuple(sorted(c)))
        return src,dest,sorted(components)

    # Compute twice each upper endpoint by relative cell inequalities.
    infinity = 10**7
    def right(x):
        return x+1 if x < N else infinity
    def upper(l, a, b, x, y):
        if a+l >= right(b):
            return None
        lo = max(2*(a-right(x)), 2*(y-right(b)))
        hi = min(2*(right(a)-x), 2*(right(y)-b), 2*(right(y)-a-l),
                 2*(right(b)-x-l), right(y)-x-l)
        return hi if hi > max(lo, 0) else None

    cells = [(l, a, b, x, y, hi)
             for l, a, b, x, y in product(range(N+1), repeat=5)
             if (hi := upper(l, a, b, x, y)) is not None]

    def beta(X,Y):
        U = X + Y
        return max([0] + [hi for l,a,b,x,y,hi in cells for Z,W in ((X,Y),(Y,X))
                          if not below(both(U,Z,x,y,l), both(U,W,a,b,l))])
    if N == 5:
        A, B, C = ((0,2),), ((0,1),(1,4)), ((0,5),)
        distances = [beta(X,Y) for X,Y in [(A,B),(B,C),(A,C)]]
        assert distances == [2,2,5]
        print("Adaptive triangle doubled distances", distances)
        return

    intervals = [(i, j) for i in range(N) for j in range(i+1, N+1)]
    positive = 0
    for U in product(intervals, repeat=2):
        X, Y = U
        e = beta((X,), (Y,))
        d = min(max(X[1]-X[0], Y[1]-Y[0]), 2*max(abs(x-y) for x,y in zip(X,Y)))
        r = min(max(sum(H(P, Z, t) for P in U) for t in range(N+1)) for Z in U)
        assert e <= d and 2*d <= (2+3*max(0, 2*r-1))*e
        positive += e > 0
    print("Exact interval sweeps passed for", len(intervals)**2, "pairs and", len(cells),
          "feasible cell choices per pair,", positive, "positive distances")


@lru_cache(None)
def words(i):
    return tuple((a, b) for a in range(i+1) for b in range(i+1-a))


def times(u, v):
    a, b = u
    c, d = v
    s = min(b, c)
    return a+c-s, b+d-s


def toeplitz_hom(T, j, odd):
    """All unknown component matrices on current spaces F_i -> F_{i+j}.

    Projection onto the previous slot forces its restriction by naturality.
    Impose both right multiplications and the parity projection explicitly.
    """
    ids = {}
    for i in range(T-j):
        for u in words(i):
            for v in words(i+j):
                ids[i, u, v] = len(ids)

    def equations():
        for (i, u, v), id_ in ids.items():
            if (sum(u)+sum(v)) % 2 != odd:
                yield 1 << id_
            if sum(u) < i:
                w = ids.get((i-1, u, v))
                yield (1 << id_) ^ (0 if w is None else (1 << w))
                for z in ((1,0), (0,1)):
                    lhs = 1 << ids[i, times(u,z), v]
                    for q in words(i+j-1):
                        if times(q,z) == v:
                            lhs ^= 1 << ids[i-1,u,q]
                    yield lhs
    return len(ids)-rank(equations())


def word_product(A, B):
    support = set()
    for u, v in product(A, B):
        support.symmetric_difference_update([times(u,v)])
    return support


def check_toeplitz():
    def candidates(j):
        W = [w for w in words(j) if sum(w) % 2 == 1]
        return [tuple(w for i,w in enumerate(W) if b & (1 << i)) for b in range(1 << len(W))]
    for g in (2, 3, 4):
        T = 2*g
        dims = []
        for j in range(T):
            d = [toeplitz_hom(T,j,o) for o in (0,1)]
            assert d == [sum(sum(w)%2 == o for w in words(j)) for o in (0,1)]
            dims.append(sum(d))
        assert max(dims) == g*(2*g+1)
        C = candidates(g-1)
        left = [(f,v) for f,v in product(C,repeat=2) if word_product(v,f) == {(0,0)}]
        assert left and all(word_product(f,v) != {(0,0)} for f,v in left)
        print("Shift algebra g =", g, "Hom profile", dims, "one-sided pairs", len(left),
              "two-sided pairs 0 out of", len(C)**2)


# Encode a+b*alpha as a+2*b with alpha^2=alpha+1 over F_2.
def ff(a,b):
    x,y = a & 1, a >> 1
    u,v = b & 1, b >> 1
    return (x*u ^ y*v) + 2*(x*v ^ y*u ^ y*v)


def convolution(A, B):
    N = len(A)
    v = [0]*N
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B):
                if b:
                    v[(i+j) % N] ^= ff(a,b)
    return tuple(v)


def mod_two(A):
    out = [0,0]
    for i,v in enumerate(A):
        out[i % 2] ^= v
    return tuple(out)


def check_cyclic():
    assert all(ff(x,ff(x,x)) == 1 for x in range(1,4))
    for g in (2,3):
        N = 4*g-2
        unit = (1,)+(0,)*(N-1)
        z = (0,1)+(0,)*(N-2)
        inv_z = (0,)*(N-1)+(1,)
        def member(p,j,o):
            if j == 0:
                return not any(p) or (o == 0 and p == unit)
            if j >= g:
                return True
            if any(p[j+1:N-j]):
                return False
            pr = mod_two(p)
            return tuple(ff(x,x) for x in pr) == (pr[::-1] if o else pr)
        def W(j,o):
            res = []
            for coeff in product(range(4), repeat=2*j+1):
                p = [0]*N
                for i,a in enumerate(coeff, -j):
                    p[i] = a
                if member(p,j,o):
                    res.append(tuple(p))
            return res
        spaces = {(i,o):W(i,o) for i in range(g) for o in range(2)}
        for i,j in product(range(g),repeat=2):
            if i+j < g:
                for a,b in product(range(2), repeat=2):
                    for x,y in product(spaces[i,a],spaces[j,b]):
                        assert member(convolution(x,y),i+j,a^b)
        K = spaces[g-1,1]
        assert not any(convolution(x,y) == unit for x,y in product(K,repeat=2))
        for p,q in [(unit,z),(unit,inv_z)]:
            assert (mod_two(q),mod_two(p)) == (mod_two(p)[::-1],mod_two(q)[::-1])
        assert convolution(z,inv_z) == unit
        print("Cyclic g =", g, "base inverse pairs 0 out of", len(K)**2,
              "and split lag-one witnesses passed")


def check_graphs():
    c, m = 3, 9
    def first(n, edges):
        for j in range(1,c+1,2):
            steps = {a % m for a in range(-j,j+1,2)}
            if any(all((f[v]-f[u])%m in steps for u,v in edges)
                   for f in product(range(m), repeat=n)):
                return j
        return c+1
    cases = [
        (2,[(0,1)],1),
        (3,[(0,1),(1,2),(2,0)],3),
        (5,[(i,(i+1)%5) for i in range(5)],3),
        (4,[(i,j) for i in range(4) for j in range(i)],4),
    ]
    for n,edges,expected in cases:
        assert first(n,edges) == expected
    print("Four finite graph masks passed")


if __name__ == "__main__":
    check_staircase()
    exact_sweeps()
    exact_sweeps(5)
    check_toeplitz()
    check_cyclic()
    check_graphs()
    print("All checks passed")
