"""Finite algebra checks accompanying Middle.tex. Run python -B verify.py.

Integers, fractions and Laurent polynomials only. No group, homotopy
or infinite-diagram equivalence is inferred from this script.
"""
from __future__ import annotations

from collections import defaultdict, Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil, gcd
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")


def clean(a):
    return {u: v for u, v in a.items() if v}


# A 4 by 4 matrix over Z[z,w,w^-1]. Key = row, column, z power, w power.
def add(*args):
    c = Counter()
    for a in args:
        c.update(a)
    return clean(c)


def scale(x, m):
    return clean({i: x * y for i, y in m.items()})


def mul(a, b):
    r = defaultdict(int)
    for (i, j, s, t), x in a.items():
        for (k, l, u, v), y in b.items():
            if k == j:
                r[i, l, s + u, t + v] += x*y
    return clean(r)


def unit(i, j, z=0, w=0):
    return {(i, j, z, w): 1}


def idx(i, c):
    return 2*i+c


def sign(k):
    return (-1)**(k % 2)


def internal_d():
    base = add(*(unit(idx(1-i, c), idx(i, c), 0, -i)
                 for i in range(2) for c in range(2)))
    return add(base, {(i, j, 2, v): -n for (i, j, _, v), n in base.items()})


D = internal_d()
ONE = add(*(unit(i, i) for i in range(4)))


@lru_cache(None)
def matrix(s, c):
    # String in written product order. The rightmost letter acts first.
    current = c
    a = [[1, 0], [0, 1]]
    z = w = 0
    for letter in reversed(s):
        if letter == "a":
            current = 1-current
            z += 1
        else:
            if not current:
                a = [a[1], [0, 0]]
            else:
                a = [[0, 0], a[0]]
                w += 1
    return clean({(idx(i, current), idx(j, c), z, w):
                  a[i][j]*sign((current-c)*j)
                  for i in range(2) for j in range(2)})


@lru_cache(None)
def boundary(s):
    r = Counter()
    for i, letter in enumerate(s):
        if letter == "h":
            k = sign(s[:i].count("h"))
            r[s[:i] + s[i+1:]] += k
            r[s[:i] + "aa" + s[i+1:]] -= k
    return clean(r)


def words(n):
    yield ""
    if n:
        for s in words(n-1):
            yield "a"+s
    if n >= 2:
        for s in words(n-2):
            yield "h"+s


def cost(s):
    return len(s) + s.count("h")


def subst(a, z):
    r = Counter()
    for (i, j, u, v), x in a.items():
        r[i, j, 0, v] += x*z**u
    return clean(r)


def block_det(a, rows, cols):
    def element(i, j):
        return {(0, 0, u, v): x
                for (p, q, u, v), x in a.items()
                if p == rows[i] and q == cols[j]}
    return add(mul(element(0, 0), element(1, 1)),
               scale(-1, mul(element(1, 0), element(0, 1))))


def matrix_checks():
    cnt = prods = nz = 0
    for c in range(2):
        for s in words(14):
            cnt += 1
            ds = boundary(s)
            assert not add(*(scale(q, boundary(t)) for t, q in ds.items()))
            b = matrix(s, c)
            r = s.count("h")
            if b:
                nz += 1
                assert cost(s) >= 3*r-1
            assert all(cost(t) <= cost(s) for t in ds)
            assert add(*(scale(q, matrix(t, c)) for t, q in ds.items())) == add(
                mul(D, b), scale(-sign(r+s.count("a")), mul(b, D)))
            if cost(s) > 10:
                continue
            for t in words(10-cost(s)):
                prods += 1
                mid = (c+t.count("a")) % 2
                q = sign(s.count("a")*t.count("h"))
                assert mul(matrix(s, mid), matrix(t, c)) == scale(q, matrix(s+t, c))
    # Compute both factors and the whole scalar polynomial. The cost-bound
    # contradiction itself uses the UFD argument, not point evaluations.
    phi = add(unit(0, 0, 0, 1), unit(0, 0), scale(-2, unit(0, 0, 2)), unit(0, 0, 4))
    phi_over_w = mul(phi, unit(0, 0, 0, -1))
    expected = {(i, i, u, v): x for i in range(4)
                for (_, _, u, v), x in phi_over_w.items()}
    assert add(mul(D, D), ONE) == expected
    assert not subst(D, 1)
    special = subst(add(D, matrix("h", 0), matrix("h", 1)), 0)
    even, odd = [idx(0, 0), idx(1, 1)], [idx(1, 0), idx(0, 1)]
    p = block_det(special, odd, even)
    q = block_det(special, even, odd)
    assert p == unit(0, 0, 0, -1)
    assert q == add(unit(0, 0, 0, 1), scale(2, unit(0, 0)), unit(0, 0, 0, -1))
    assert mul(p, q) == subst(mul(phi_over_w, phi_over_w), 0)
    return dict(colored_words=cnt, nonzero_images=nz, products=prods,
                cost_cutoff=14, product_cutoff=10, determinant="pass")


def rational_rank(columns):
    """Sparse elimination with primitive integer columns, exact over Q."""
    pivots = {}
    for col in columns:
        v = clean(col)
        while v:
            i = max(v)
            if i not in pivots:
                pivots[i] = v
                break
            p = pivots[i]
            v = add(scale(p[i], v), scale(-v[i], p))
            if v:
                content = gcd(*v.values())
                if content > 1:
                    v = {j: x//content for j, x in v.items()}
    return len(pivots)


def scalar_resolution(cuts, lag):
    # Build Hom(J,J^lag) itself, with the final relation included.
    m = len(cuts)-1
    nodes = [(i, u) for i in range(m) for u in (0, 1)]
    born = {(i, u): cuts[i+u] for i, u in nodes}
    d = defaultdict(dict)
    for i in range(m):
        d[i, 1][i, 0] = 1
        if i < m-1:
            d[i, 1][i+1, 0] = -1
    basis = {v: [] for v in (-1, 0, 1)}
    for a, b in product(nodes, repeat=2):
        if born[b] <= born[a]+lag:
            basis[b[1]-a[1]].append((a, b))
    diff = {}
    for degree in (1, 0):
        for a, b in basis[degree]:
            s = Counter()
            for e, q in d[b].items():
                s[a, e] += q
            for e in nodes:
                s[e, b] -= sign(degree)*d[e].get(a, 0)
            diff[a, b] = clean(s)
            assert set(diff[a, b]) <= set(basis[degree-1])
    for g in basis[1]:
        assert not add(*(scale(q, diff[h]) for h, q in diff[g].items()))
    ranks = {v: rational_rank(diff[e] for e in basis[v]) for v in (1, 0)}
    assert len(basis[1]) == ranks[1]
    assert len(basis[-1]) == ranks[0]
    dim = int(lag < cuts[-1]-cuts[0])
    assert len(basis[0])-ranks[1]-ranks[0] == dim
    transport = {(a, a): 1 for a in nodes}
    assert not add(*(diff[e] for e in transport))
    assert rational_rank([diff[e] for e in basis[1]] + [transport]) == ranks[1]+dim
    return sum(map(len, basis.values()))


def scalar_checks():
    shapes, generators = 0, 0
    for m in range(1, 8):
        for seq in [range(m+1), [i*(i+1)//2 for i in range(m+1)]]:
            for lag in range(seq[-1]+2):
                generators += scalar_resolution(seq, lag)
                shapes += 1
    return dict(resolution_shapes=shapes, generators=generators)


def time_checks():
    nchecks = edge_witnesses = 0
    ex = {}
    for d in (2, 3, 4, 5, 7, 10, 16, 31):
        b = F(3*d-1, d)
        B = 4*d
        N = 2*B
        L = N*(3*d-1)
        for r in (1, 2, 3, 5, 7, 19, 43, 97):
            s = (3*d-1)*r
            for lag in sorted({1, r*d, s-1, s-r, s-2, (s+1)//2}):
                for n in range(1, N+1):
                    nchecks += 1
                    assert (n*lag)//r+1 <= n*(3*d-1)
                    assert n*lag < (L+1)*r
                    if n > B:
                        assert 3*n-4 > n*b
            if s//r + 1 > 3*d-1:
                edge_witnesses += 1
            else:
                raise AssertionError("the strict endpoint must fail the estimate")
        if d in (2, 3, 5):
            ex[d] = dict(B=B, N=N, L=L, R=L//(2*d)+2, ratio=str(b))
    return dict(shift_inequalities=nchecks, endpoint_cutoff_witnesses=edge_witnesses,
                examples=ex)


def phase_checks():
    count = arrows = tests = 0
    for d in range(2, 9):
        for bits in range(1, 1 << (d-1)):
            residues = [0]+[i for i in range(1, d) if bits & (1 << (i-1))]
            gaps = [y-x for x, y in zip(residues, residues[1:]+[d])]
            rho = F(2*max(gaps), d)
            b = 3-rho/2
            B = ceil(8/rho)
            assert 3*(B+1)-4 > (B+1)*b
            # Scale one time unit by d*3. Each period now has 6*d ticks.
            t = 3*d
            H = 12*t
            starts = sorted(2*i*t+6*j for i in range(6) for j in residues)
            for lag in sorted({t, t+1, int((3-rho)*t)-1}):
                assert t <= lag < (3-rho)*t
                samples = [set(x+c*t for x in starts) for c in (0, 1)]
                for c in (0, 1):
                    for x in list(samples[c]):
                        v, j = x+lag, 1-c
                        while v < H+j*t:
                            assert j*t <= v
                            samples[j].add(v)
                            v, j = v+lag, 1-j
                floors = []
                for c in (0, 1):
                    a = c*t
                    fv = {}
                    for x in range(a, H+a):
                        if x in samples[c]:
                            a = x
                        fv[x] = a
                    floors.append(fv)
                for c in (0, 1):
                    for x, y in floors[c].items():
                        if x+lag in floors[1-c]:
                            arrows += 1
                            assert y+lag <= floors[1-c][x+lag]
                for n in range(1, 2*B+1):
                    cap = n*F(lag, t)+rho
                    high = int(cap)
                    high -= (high-n) % 2
                    assert high <= n*b
                    tests += 1
                count += 1
    return dict(phase_lag_pairs=count, minimal_cross_arrows=arrows,
                weight_budgets=tests)



# The invariant polynomial bar comparison of Section 4 for finite paths.
# Use algebra with e_i J e_j = k for 0 < i-j <= band and composition
# given by truncated matrix multiplication. A monomial in normalized
# polynomial p-cochains assigns every edge on a path to one of p slots.
def all_paths(n, band):
    for mask in range(1 << (n-1)):
        vertices = [n]+[i for i in range(n-1, 0, -1) if mask & (1 << (i-1))]+[0]
        path = tuple(zip(vertices, vertices[1:]))
        if all(a-b <= band for a, b in path):
            yield path


def basis_words(path):
    for p in range(1, len(path)+1):
        for slots in product(range(p), repeat=len(path)):
            if len(set(slots)) == p:
                yield tuple(tuple(e for e, s in zip(path, slots) if s == j)
                            for j in range(p))


def poly_d(monomial):
    # For x*y = x+y+xy, expand one slot, retaining only terms with
    # both new variables present. Pure terms cancel with adjacent faces.
    r = Counter()
    for i, slot in enumerate(monomial):
        typ = []
        for a, b in slot:
            options = [(((a, b),), ()), ((), ((a, b),))]
            options += [(((a, j),), ((j, b),)) for j in range(b+1, a)]
            typ.append(options)
        for split in product(*typ):
            u = sum((x for x, y in split), ())
            v = sum((y for x, y in split), ())
            if u and v:
                r[monomial[:i]+(u, v)+monomial[i+1:]] += sign(i+1)
    return clean(r)


def bar_d(path):
    r = Counter()
    for i, (a, b) in enumerate(path):
        for j in range(b+1, a):
            r[path[:i]+((a, j), (j, b))+path[i+1:]] += sign(i+1)
    return clean(r)


def cup(path):
    return tuple((e,) for e in path)


def bar_checks():
    ngraphs = nbars = polys = 0
    for n in range(1, 6):
        for band in range(1, n+1):
            ngraphs += 1
            paths = list(all_paths(n, band))
            nbars += len(paths)
            db = {p: bar_d(p) for p in paths}
            dp = {x: poly_d(x) for p in paths for x in basis_words(p)}
            polys += len(dp)
            for p in paths:
                assert {cup(q): v for q, v in db[p].items()} == dp[cup(p)]
            for x in dp:
                assert not add(*(scale(q, dp[y]) for y, q in dp[x].items()))
            # Quasi-isomorphism checked as acyclicity of the quotient.
            cut = {cup(p) for p in paths}
            r = rational_rank({v: q for v, q in ds.items() if v not in cut}
                              for y, ds in dp.items() if y not in cut)
            assert 2*r == len(dp)-len(cut)
    return dict(directed_algebras=ngraphs, tensor_words=nbars,
                polynomial_monomials=polys, quotient="acyclic")


def weight_checks():
    trials = kept = 0
    for n in range(2, 6):
        edges = tuple((a, b) for a in range(n) for b in range(a))
        primes = [2, 3, 5, 7, 11][:n]
        weights = []
        for i in range(n):
            x = F(1)
            for p in primes[i:]:
                x /= p
            weights.append(x)
        assert all((weights[i]/weights[j]).denominator == 1 for i, j in edges)
        for mult in product(range(3), repeat=len(edges)):
            trials += 1
            w = F(1)
            active = []
            for m, (a, b) in zip(mult, edges):
                if m:
                    w *= (weights[b]/weights[a])**m
                    active += [(a, b)]*m
            active.sort(reverse=True)
            match = [(i, j) for i, j in edges if weights[j]/weights[i] == w]
            if not active:
                assert w == 1
                continue
            ordered = all(f[1] == g[0] for f, g in zip(active, active[1:]))
            assert bool(match) == ordered
            assert w != 1
            if match:
                kept += 1
                assert match == [(active[0][0], active[-1][1])]
    return dict(multiplicity_vectors=trials, nonempty_paths=kept)


def main():
    report = dict(status="pass", matrix=matrix_checks(), resolution=scalar_checks(),
                  mesh=time_checks(), phase=phase_checks(),
                  bar=bar_checks(), weights=weight_checks())
    body = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if sys.argv[1:] == ["--compare"]:
        assert Path(__file__).with_name("verified.json").read_text(encoding="utf-8") == body
    elif sys.argv[1:] == ["--save"]:
        Path(__file__).with_name("verified.json").write_bytes(body.encode())
    elif sys.argv[1:]:
        raise SystemExit("Use --save, --compare or no arguments")
    print(body, end="")


if __name__ == "__main__":
    main()

