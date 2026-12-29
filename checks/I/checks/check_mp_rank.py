"""Exact independent checks for the star tests and sharp erosion examples in MP-rank.md.
Python 3.10+ standard library only. Run from any working directory.
These checks verify selected witnesses. They do not establish the general quantifiers.
"""
from __future__ import annotations
from itertools import combinations, product
import json


def echelon(A, p):
    A = [[x % p for x in row] for row in A]
    pivot = []
    for j in range(len(A[0])):
        r = len(pivot)
        u = next((t for t in range(r, len(A)) if A[t][j]), None)
        if u is None:
            continue
        A[u], A[r] = A[r], A[u]
        unit = pow(A[r][j], -1, p)
        A[r] = [(unit*x) % p for x in A[r]]
        for t in range(len(A)):
            if t == r or not A[t][j]:
                continue
            c = A[t][j]
            A[t] = [(x-c*y) % p for x, y in zip(A[t], A[r])]
        pivot.append(j)
    return A, pivot


def rank(A, p):
    return len(echelon(A, p)[1])


def relations(A, p):
    red, pivot = echelon(A, p)
    out = []
    for col in range(len(A[0])):
        if col in pivot:
            continue
        x = [0] * len(A[0])
        x[col] = 1
        for t, j in enumerate(pivot):
            x[j] = -red[t][col] % p
        assert all(sum(a*b for a, b in zip(row, x)) % p == 0 for row in A)
        out.append(x)
    return out


def graph(m, i, t):
    return [[int(a == b) for b in range(m)] for a in range(m)] + [
        [i*int(a == b) + t*int(a == i and b == (i+1) % m) for b in range(m)]
        for a in range(m)
    ]


def horizontal(blocks):
    return [sum(map(list, rows), []) for rows in zip(*blocks)]


def kron(A, B):
    return [[a*b for a in row for b in col] for row in A for col in B]


def cycle(m, p):
    assert 5 <= m <= p
    t = [1]*m
    s = [2] + [1]*(m-1)
    U = [graph(m, i, e) for i, e in enumerate(t)]
    V = [graph(m, i, e) for i, e in enumerate(s)]
    for cfg in U, V:
        for i, j in combinations(range(m), 2):
            assert rank(horizontal([cfg[i], cfg[j]]), p) == 2*m
    for skip in range(m):
        c = [0]*m
        c[(skip+1) % m] = 1
        for j in range(1, m):
            i = (skip + j) % m
            c[(i+1) % m] = c[i]*t[i]*pow(s[i], -1, p) % p
        assert all(c)
        for i in range(m):
            if i == skip:
                continue
            assert all((c[a % m]*U[i][a][b]-V[i][a][b]*c[b]) % p == 0
                       for a, b in product(range(2*m), range(m)))
    kernel = relations(horizontal(U), p)
    assert len(kernel) == m*(m-2)
    coeff = [[r[i*m:(i+1)*m] for r in kernel] for i in range(m)]
    def test(X):
        blocks = [kron(x, c) for x, c in zip(X, coeff)]
        return rank(horizontal(blocks), p)
    observed = [test(U), test(V)]
    assert observed == [m**3-1, m**3]
    return dict(m=m, p=p, ranks=observed, deleted_indices=m,
                pairs_checked=2*len(list(combinations(range(m), 2))))


def shifted(X, D):
    return {(i+1) % D for i in X}


def sharp_cycle(h):
    D, cap = 2*h-2, 2*h-1
    W = set(range(D))
    def flag(i, t):
        if t < 0:
            return set()
        if t >= 2*h-2:
            return W
        return {(i+j) % D for j in range(t//2+1)}
    for i, t in product(range(D), range(-2, cap+2)):
        assert shifted(flag(i, t), D) <= flag(i, t+2)
        assert flag(i, t) <= flag(i, t+1)
    for e in range(cap+1):
        allowed_A = [flag(i, e-1) for i in range(D)]
        allowed_B = [shifted(flag(i, e-1), D) for i in range(D)]
        count = sum(any(i in allowed_B[j] for j in allowed_A[i]) for i in range(D))
        assert count == (D if e == cap else 0)
        if e == cap:
            assert all(allowed_A[i] == allowed_B[i] == W for i in range(D))
    return dict(h=h, D=D, first_possible_diagonal=cap)


def sharp_specialization(h):
    e = (-1, -1)
    W = {e} | set(product([0, 1], range(1, h)))
    def U(i, r):
        return W if r >= h else {e} | {(i,j) for j in range(1,r)}
    def V(i, r):
        return W if r >= h else {(i,j) for j in range(1,r+1)}
    for r in range(1, h):
        assert all(V(i, r) <= U(i, r+1) for i in range(2))
        assert V(0, r).isdisjoint(V(1, r))
        assert U(0, r) & U(1, r) == {e}
    columns = [e] + sorted(W - {e})
    for p in [2, 3, 5]:
        def g(i, j, z):
            if (i, j) == e: return {e: 1}
            if j == 1: return {e: 1, (i, h-1): z}
            return {(i,j-1): 1}
        for z in [0, 1]:
            G = [[g(i, j, z).get(row, 0) for (i, j) in columns] for row in columns]
            assert rank(G, p) == (2*h-1 if z else 2*h-3)
            for i, r in product(range(2), range(1, h)):
                sub = [[g(a,b,z).get(row, 0) for a,b in V(i,r)] for row in columns]
                assert rank(sub, p) == r
                if not z:
                    assert {row for row, v in zip(columns, sub) if any(v)} == U(i,r)
    return dict(h=h, D=len(W), fields=[2,3,5])


def mixed_schedule(L, eps, eta):
    sigma = eps + eta
    delta = (2*L-1)*eps + (2*L+1)*eta
    def S(i):
        return (i*sigma - (i % 2)*eps, i*sigma - (1-i % 2)*eps)
    def T(j):
        return (delta-j*sigma+(1-j % 2)*eps, delta-j*sigma+(j % 2)*eps)
    for i in range(2*L+1):
        assert all(s + eta == t for s, t in zip(S(i), T(2*L-i)))
        assert S(i)[0] >= 0 and S(i)[1] <= delta
        assert T(i)[0] >= 0 and T(i)[1] <= delta
        if i:
            assert all(s + 3*eta == delta+t for s, t in zip(S(i), T(4*L-1-i)[::-1]))
        if i < 2*L:
            assert all(s < t for s, t in zip(S(i), S(i+1)))
            assert all(s > t for s, t in zip(T(i), T(i+1)))
        if not i:
            continue
        failure = [(r % 2, (r-2)*sigma, r*sigma) for r in range(i)]
        failure += [(1-j % 2, delta-j*sigma, delta-j*sigma+2*eps)
                    for j in range(2*L-i, -1, -1)]
        for b in [0,1]:
            times = [(x,y) for t,x,y in failure if t == b]
            assert len(times) == L + int(b == 1-i % 2)
            assert all(a[1] <= b[0] for a,b in zip(times, times[1:]))
            if len(times) > L:
                assert times[-1][1]-times[0][0] <= (2*L+2)*sigma
    assert 2*delta - 2*(2*L-1)*sigma == 4*eta
    assert 2*delta - (2*L-1)*sigma + 2*eps + sigma == (2*L+2)*eps+(2*L+4)*eta


def shear(p):
    def mm(A, B):
        return [[sum(a*b for a,b in zip(row,col)) % p for col in zip(*B)] for row in A]
    for z in range(1, p):
        t = pow(z,-1,p)
        A = [[z,0,0],[0,z,0],[0,0,1]]
        B = [[t,1,0],[0,t,0],[0,0,1]]
        assert mm(A,B) == mm(B,A) == [[1,z,0],[0,1,0],[0,0,1]]
        assert mm(B,[[0],[1],[1]]) == [[1],[t],[1]]
    # Only the algebraic identities are checked over finite fields.
    # The infinite-domain representation argument is not implied by this test.
    return p


def inseparable_identity():
    minors = [(0,1,0,1),(0,1,2,3),(0,2,0,2),(0,2,1,3),(1,2,0,3),(1,2,1,2)]
    assert all(i^j^k^l == 0 for i,j,k,l in minors)
    def Q(X):
        return sum(X[i][k]*X[j][l] + X[j][k]*X[i][l] for i,j,k,l in minors) % 2
    values = []
    for v in range(4):
        P = [[int(i^j == v) for j in range(4)] for i in range(4)]
        values.append(Q(P))
        assert Q(P) == 1
        if v:
            for i,j in product(range(4), repeat=2):
                X = [row[:] for row in P]
                X[i][j] ^= 1
                assert Q(X) == Q(P)
    for a,b in product(product([0,1],repeat=4),repeat=2):
        assert not Q([[x*y for y in b] for x in a])
    return dict(Q_at_XOR_permutations=values, polar_entries_checked=48, rank_one_GF2_checked=256)


if __name__ == '__main__':
    tested = [(L,e,t) for L in range(1, 65) for e,t in [(1,1),(10,3),(1000,1),(1,19)]]
    for L,e,t in tested:
        mixed_schedule(L,e,t)
    result = dict(
        cycle=[cycle(m, p) for m, p in [(5, 5), (5, 7), (6, 7), (7, 7), (8, 11)]],
        sharp_cycle=[sharp_cycle(h) for h in range(2, 13)],
        sharp_specialization=[sharp_specialization(h) for h in range(2, 13)],
        mixed_schedule_cases=len(tested), inseparable_identity=inseparable_identity(), shear_identity_fields=[shear(p) for p in (2,3,5,7,11,13)])
    print(json.dumps(result, indent=2))
