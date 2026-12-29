"""Exact F2 checks for ETG.md Sections 4.11-4.15.

Python 3.10+ with no external packages. By default enumerates the 52 labelled
orbits and checks their 48-class property via 4.12. Pass --full to also run
52*6*5 Koszul matrix rank calculations over F2 (roughly 30 seconds).
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import argparse
import json


def require(ok, what):
    if not ok:
        raise AssertionError(what)


def echelon(vectors):
    basis = {}
    for u in vectors:
        while u:
            i = u.bit_length()-1
            if i not in basis:
                basis[i] = u
                break
            u ^= basis[i]
    return basis


def kernel(rows, width):
    eq = echelon(rows)
    for i in range(width):
        if i not in eq:
            u = 1 << i
            for j in sorted(eq):
                if (u & eq[j]).bit_count() % 2:
                    u ^= 1 << j
            require(not any((u & v).bit_count() % 2 for v in eq.values()), "nullspace")
            yield u


def centroid(terms, n):
    # Linear equations (F_0 acting on T)=(F_1 acting on T)=(F_2 acting on T).
    rows = Counter()
    for t in terms:
        for i in range(3):
            for j in range(n):
                idx = t[:i] + (j,) + t[i+1:]
                vector = 1 << (i*n*n+j*n+t[i])
                if i != 2:
                    rows[1, idx] ^= vector
                if i != 1:
                    rows[2, idx] ^= vector
    return list(kernel(rows.values(), 3*n*n))


def idempotents(basis, n):
    result = 0
    for bits in product((0, 1), repeat=len(basis)):
        x = 0
        for b, v in zip(bits, basis):
            if b:
                x ^= v
        ok = True
        for j in range(3):
            a = [(x >> (j*n*n+i*n)) & ((1 << n)-1) for i in range(n)]
            for row in a:
                image = 0
                for k, y in enumerate(a):
                    if (row >> k) & 1:
                        image ^= y
                if image != row:
                    ok = False
        result += int(ok)
    return result


def support(n, extras, symmetric_square):
    terms = list(extras)
    pairs = {(i, j): k for k, (i, j) in
             enumerate((a, b) for a in range(n) for b in range(a, n))}
    for i, j in product(range(n), repeat=2):
        h = pairs[min(i, j), max(i, j)] if symmetric_square else i+j
        z = (n+h, i, j)
        terms += [z[k:]+z[:k] for k in range(3)]
    return tuple(terms)


def alt(sparse):
    return [x for s in sparse for x in permutations(s)]


def f4_mul(a, b):
    # 2 denotes omega. Reduce omega^2+omega+1=0.
    z = (b if a & 1 else 0) ^ (b << 1 if a & 2 else 0)
    return z ^ (7 if z & 4 else 0)


def f4_sum(xs):
    z = 0
    for x in xs:
        z ^= x
    return z


def split_check():
    split = [(0, 1, 2), (3, 4, 5)]
    field = [(3*i, 1+3*j, 2+3*k)
             for i, j, k in product(range(2), repeat=3) if 0 < i+j+k < 3]
    data = []
    for terms in (split, field):
        residual = centroid(alt(terms), 6)
        full = support(6, terms, True)
        full_centroid = centroid(full, 27)
        require(len(residual) == 2, "residual centroid")
        require(len(full_centroid) == 57, "unreduced centroid")
        data.append({"U": terms, "residual_idempotents": idempotents(residual, 6),
                     "masked_centroid_dimension": len(full_centroid)})
    require([x["residual_idempotents"] for x in data] == [4, 2], "split contrast")
    # The low-variable change is [[I,omega I],[I,omega^2 I]]. Its determinant is 1.
    def P(i, j):
        if i % 3 != j % 3:
            return 0
        return 1 if j < 3 else (2 if i < 3 else 3)
    require(P(0, 3) ^ P(3, 3) == 1, "invertibility")
    for i, j, k in product(range(6), repeat=3):
        y = f4_sum(f4_mul(f4_mul(P(a, i), P(b, j)), P(c, k)) for a, b, c in split)
        require(y == int((i, j, k) in field), "F4 pullback of U")
    return data


indices = list(product(range(2), repeat=3))
orders = list(permutations(range(3)))
group = [((a,b),(c,d)) for a,b,c,d in product(range(2), repeat=4) if (a*d-b*c)%2]


def transform(U, g):
    return tuple(sum(v*g[i][a]*g[j][b]*g[k][c]
                     for (i,j,k),v in zip(indices, U)) % 2 for a,b,c in indices)


def residual_single(t):
    return tuple(int(tuple(sorted(x-y for x,y in zip(t,m))) == (0,1,2)) for m in indices)


def residue(terms):
    return tuple(sum(col) % 2 for col in zip(*(residual_single(t) for t in terms))) if terms else (0,)*8


def lift_basis():
    pivots = {}
    for t in product(range(4), repeat=3):
        v = sum(bit << i for i,bit in enumerate(residual_single(t)))
        terms = {t}
        while v:
            key = v.bit_length()
            if key not in pivots:
                pivots[key] = v, terms
                break
            p, g = pivots[key]
            v ^= p
            terms ^= g
    require(len(pivots) == 8, "onto")
    return pivots


def lift(U, pivots):
    v = sum(bit << i for i,bit in enumerate(U))
    terms = set()
    while v:
        w, rows = pivots[v.bit_length()]
        v ^= w
        terms ^= rows
    require(residue(terms) == U, "lift")
    return sorted(terms)


def diagonal(U):
    return tuple(sum(c for c, t in zip(U,indices) if sum(t) == j) % 2 for j in range(4))


def epsilon(U, a, b):
    data = dict(zip(indices, U))
    for inp, val in data.items():
        x = list(inp)
        x[a], x[b] = x[b], x[a]
        if inp[a]==inp[b] and val or val != data[tuple(x)]:
            return 1
    return 0


@lru_cache(None)
def shifts(n, p):
    # Column-indexed list of exterior multiplication maps.
    outs = {s:i for i,s in enumerate(combinations(range(n),p+1))}
    return [[(i,outs[tuple(sorted(s+(i,)))]) for i in range(n) if i not in s]
             for s in combinations(range(n),p)]


def koszul_binary(terms, n, p, order):
    columns = [[[] for _ in range(n)] for _ in range(n)]
    for t in terms:
        i,j,k = (t[q] for q in order)
        columns[i][j].append(k)
    def form_columns():
        for rows in shifts(n,p):
            out = [0]*n
            for i,r in rows:
                for j,elts in enumerate(columns[i]):
                    for k in elts:
                        out[j] ^= 1 << (r*n+k)
            yield from out
    return len(echelon(form_columns()))


def orbit_check(full):
    remaining = set(product(range(2), repeat=8))
    pivots = lift_basis()
    size = Counter()
    orbit_count = good_count = nz_count = computations = 0
    while remaining:
        U = min(remaining)
        orbit = {transform(U, g) for g in group}
        require(orbit <= remaining, "partition")
        remaining -= orbit
        orbit_count += 1
        nz = any(diagonal(U))
        all_good = all(epsilon(U,i,j) for i,j in combinations(range(3),2))
        require(not nz or all_good, "alternation")
        nz_count += int(nz)
        good_count += int(all_good)
        size[len(orbit)] += 1
        terms = support(4, lift(U, pivots), False)
        if full:
            for order in orders:
                r = epsilon(U,order[0],order[1])
                s = epsilon(U,order[0],order[2])
                for p, base, add1, add2 in zip(range(1,6), [110,495,1320,2310,2772],
                                               [1,7,21,35,35], [0,1,7,21,35]):
                    got = koszul_binary(terms, 11, p, order)
                    expected = base+r*add1+s*add2
                    require(got == expected, ("Koszul profile", U, order, p, expected, got))
                    computations += 1
    require((orbit_count, nz_count, good_count) == (52,47,48), "orbit counts")
    return {"orbits": orbit_count, "diagonal_nonzero": nz_count, "equal_Koszul": good_count,
            "orbit_size_histogram": dict(sorted(size.items())),
            "full_matrix_rank_checks": computations}


def cubics_check():
    supports = [[(0,1,3),(0,2,3),(1,1,2),(1,2,2)],
                [(0,1,3),(0,2,3),(1,1,2),(1,2,2),(1,2,3)],
                [(0,1,2),(0,1,3),(1,1,2),(1,2,3)]]
    values = [residue(s) for s in supports]
    coeffs = [(0,1,1,0),(0,1,1,1),(1,1,0,1)]
    for u,c in zip(values,coeffs):
        require(u==tuple(c[sum(t)] for t in indices), "symmetric residuals")
    roots = [sum(sum(a*u**i*v**(3-i) for i,a in enumerate(c))%2==0
                 for u,v in [(0,1),(1,0),(1,1)]) for c in coeffs]
    require(roots==[3,1,0], "root counts")
    return {"F2_projective_roots": roots}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    print(json.dumps({"orbits_F2": orbit_check(args.full),
                      "cubic_examples":cubics_check(),
                      "period_2_F2":split_check()}, indent=2))
