"""Finite independent tests for ETG.md; Python 3.10+, standard library only.

These tests check tensor-coordinate assertions and a finite grid recursion, not
Euclidean spectrum existence, the large-format capacity, or a CW realization.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb, prod
import json


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def sparse_rank(rows, p):
    basis = {}
    for row in rows:
        a = {i: x % p for i, x in row.items() if x % p}
        while a:
            i = max(a)
            v = a[i]
            if i not in basis:
                inv = pow(v, -1, p)
                basis[i] = {j: (inv * x) % p for j, x in a.items()}
                break
            for j, x in basis[i].items():
                w = (a.get(j, 0) - v * x) % p
                if w:
                    a[j] = w
                else:
                    a.pop(j, None)
    return len(basis)


def tensor(n, extra=()):
    terms = []
    for i, j in product(range(n), repeat=2):
        t = (n + i + j, i, j)
        terms += [t[h:] + t[:h] for h in range(3)]
    terms.extend(extra)
    return terms


def contraction(terms, size, x):
    rows = [defaultdict(int) for _ in range(size)]
    cols = [defaultdict(int) for _ in range(size)]
    for i, j, k in terms:
        if x[k]:
            rows[i][j] += x[k]
            cols[j][i] += x[k]
    return rows, cols


def koszul(terms, size, p):
    columns = [defaultdict(int) for _ in range(size * size)]
    for i, j, k in terms:
        for u in range(size):
            if i < u:
                columns[size * u + j][i, u, k] += 1
            elif i > u:
                columns[size * u + j][u, i, k] -= 1
    return sparse_rank(columns, p)


def centroid(terms, size, p):
    # Unknown matrices F_i, requiring F_0(T)=F_1(T)=F_2(T).
    eqs = defaultdict(lambda: defaultdict(int))
    for triple in terms:
        for axis in range(3):
            for row in range(size):
                out = list(triple)
                out[axis] = row
                var = (axis, row, triple[axis])
                for other in (1, 2):
                    if axis == 0 or axis == other:
                        eqs[tuple(out), other][var] += 1 if axis == 0 else -1
    return 3 * size * size - sparse_rank(eqs.values(), p)


def check_low_high():
    reports = {}
    for n in (3, 4):
        a = 3*n - 1
        base = tensor(n)
        extra = tensor(n, [(0, 1, 2)])
        for p in (2, 3, 5, 37, 1009):
            expected = [a*(a-1), a*(a-1)+1]
            for perm in permutations(range(3)):
                pair = [[tuple(t[i] for i in perm) for t in z] for z in (base, extra)]
                require([koszul(z, a, p) for z in pair] == expected, "Koszul rank")
            centroids = [centroid(z, a, p) for z in (base, extra)]
            require(centroids == [a, a], "centroid dimension")
            reports[f"n={n},p={p}"] = {"centroid_dimensions": centroids,
                                        "koszul_all_six_orders": expected}
            if n != 3 or p > 3:
                continue
            hist = Counter()
            for axis in (0, 1, 2):
                pair = [[t[axis:] + t[:axis] for t in z] for z in (base, extra)]
                local = Counter()
                for x in product(range(p), repeat=a):
                    (r1, c1), (r2, c2) = (contraction(z, a, x) for z in pair)
                    rank = sparse_rank(r1, p)
                    require(rank == sparse_rank(r2, p), "contraction rank")
                    require(rank == sparse_rank(r1+r2, p), "identical kernels")
                    require(rank == sparse_rank(c1+c2, p), "identical images")
                    require((rank == 2*n) == any(x[:n]), "low support test")
                    local[rank] += 1
                if hist:
                    require(local == hist, "rank distributions across legs")
                hist = local
            bias = sum(Fraction(v, p**r) for r, v in hist.items()) / p**a
            reports[f"n={n},p={p}"].update({
                "all_contractions_checked_per_leg": p**a,
                "common_rank_histogram": dict(hist),
                "common_zero_probability": str(bias)})
    return reports


def parity(pi):
    return (-1)**sum(a > b for i, a in enumerate(pi) for b in pi[i+1:])


def check_quotient():
    reports = {}
    for n in range(2, 7):
        shear_rows = {}
        for i, j, k in product(range(n), repeat=3):
            shear_rows[i, j, k] = {(0, i, j+k): 1, (1, j, i+k): 1, (2, k, i+j): 1}
        residual_rows = []
        for f in product(range(n-2), repeat=3):
            row = {}
            summed = Counter()
            for e in permutations(range(3)):
                ijk = tuple(a+b for a, b in zip(e, f))
                row[ijk] = parity(e)
                for v in shear_rows[ijk]:
                    summed[v] += parity(e)
            require(not any(summed.values()), "annihilate all shears over Z")
            residual_rows.append(row)
        for p in (2, 3, 5, 37):
            d = (n-2)**3
            require(sparse_rank(shear_rows.values(), p) == n**3 - d, "shear rank")
            require(sparse_rank(residual_rows, p) == d, "residual rank")
        reports[n] = {"quotient_dimension": (n-2)**3,
                      "primes": [2, 3, 5, 37]}
    return reports


def binary_form(g, e, j):
    a, b, c, d = g
    terms = Counter()
    for i, k in product(range(j+1), range(e-j+1)):
        terms[i+k] += comb(j, i)*a**i*b**(j-i)*comb(e-j, k)*c**k*d**(e-j-k)
    return terms


def apply_form(g, e, f):
    z = Counter()
    for monomial, scalar in f.items():
        factors = [binary_form(g, e, i) for i in monomial]
        for keys in product(*(p.keys() for p in factors)):
            z[keys] += scalar*prod(p[i] for p, i in zip(factors, keys))
    return z


def vandermonde(f):
    z = Counter()
    for exponents, v in f.items():
        for pi in permutations(range(3)):
            z[tuple(i+j for i, j in zip(exponents, pi))] += parity(pi)*v
    return z


def check_gl2():
    output = {}
    for p in [2, 3]:
        num = 0
        for g in product(range(p), repeat=4):
            a, b, c, d = g
            det = a*d-b*c
            if not det % p:
                continue
            num += 1
            for exponents in product(range(2), repeat=3):
                f = {exponents: 1}
                lhs = apply_form(g, 3, vandermonde(f))
                rhs = vandermonde(apply_form(g, 1, f))
                require(all(lhs[e] == det**3*rhs[e] for e in set(lhs)|set(rhs)),
                        "GL2 residual covariance over Z")
        require(num == (p*p-1)*(p*p-p), "GL2 count")
        output[p] = {"n": 4, "all_GL2_matrices": num, "monomials_per_matrix": 8}
    return output


def check_edge():
    # Symbolic coefficients for the six collinear exponent orders (t,1-t,1).
    hist = Counter()
    for p in permutations((1, 2, 3, 4)):
        a, b, c, w = p
        hist[parity(p)] += w*a*c
    require(hist == {1: 150, -1: 150}, "S4 local ranks")
    for order in permutations(range(3)):
        coeff = Counter()
        for p in permutations((1, 2, 3, 4)):
            a, b, c = (p[i] for i in order)
            coeff[Fraction(a, b)] += parity(p)*p[3]*b*c
        require(not any(coeff.values()), "all edge functions agree")
    return {"s4_rank": 150, "edge_orders": 6}


def check_grid(d):
    if d == 1:
        return [((0,), (1,))]
    k = d//2
    bound = 1 << (d-1).bit_length()
    out = []
    for (u, v), (x, y) in product(check_grid(k), check_grid(d-k)):
        m = tuple(a+b for a, b in zip(u, v))
        n = tuple(a+b for a, b in zip(x, y))
        points = [tuple(2*i for i in u)+n, m+tuple(2*i for i in x),
                  tuple(2*i for i in v)+n, m+tuple(2*i for i in y)]
        for a, b in zip(points, points[1:]+points[:1]):
            require(all(0 <= i <= bound for i in a), "grid extent")
            require(all(abs(i-j) == 1 for i, j in zip(a, b)), "unit corner edges")
            out.append((a, b))
    require(len(out) == 4**(d-1), "support with multiplicities")
    return out


if __name__ == "__main__":
    print(json.dumps({
        "low_high": check_low_high(), "quotient": check_quotient(), "GL2": check_gl2(),
        "edges": check_edge(), "grid_edge_samples_with_repetition": {
            d: len(check_grid(d)) for d in range(1, 9)}
    }, indent=2))
