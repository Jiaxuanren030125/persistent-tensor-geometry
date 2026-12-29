#!/usr/bin/env python3
"""Finite checks for Transfer.tex. Python 3.10+ with the standard library.

This program constructs the simplicial filtrations from vertices and edges.
Ranks use exact fraction-free elimination over Q. No upstream Lean proofs
are imported or run. All tests are deterministic and require no internet.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd

A, B, Z, C, D, U = (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)
GRID = tuple(product(range(3), repeat=2))


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def le(p, q):
    return p[0] <= q[0] and p[1] <= q[1]


def add(row, i, z):
    row[i] = row.get(i, 0) + z
    if row[i] == 0:
        del row[i]


def rank(rows):
    """Sparse Gaussian elimination with exact integer pivoting."""
    pivots = {}
    for source in rows:
        row = dict(source)
        while row:
            i = min(row)
            if i not in pivots:
                scale = gcd(*row.values())
                pivots[i] = {j: a // scale for j, a in row.items()}
                break
            ref = pivots[i]
            a, b = row[i], ref[i]
            row = {j: b * x for j, x in row.items()}
            for j, y in ref.items():
                add(row, j, -a * y)
    return len(pivots)


def graph(lengths):
    """Vertex labels 2i and 2i+1. Only grade labels enter the module."""
    n = sum(lengths)
    verts = {i: (A if i % 2 == 0 else B) for i in range(2*n)}
    edges, offset, last = [], 0, None
    for size in lengths:
        if last is not None:
            edges.append((last, 2*offset, U))
        for j in range(size):
            a = 2*(offset+j)
            edges.append((a, a+1, C))
            edges.append((a+1, 2*(offset+(j+1) % size), D))
        last = 2*offset+1
        offset += size
    degrees = Counter(v for x, y, _ in edges for v in (x, y))
    require(max(degrees.values()) <= 3, "graph degree")
    require(len(set(tuple(sorted((x, y))) for x, y, _ in edges)) == len(edges), "simple graph")
    require(all(le(verts[x], g) and le(verts[y], g) for x, y, g in edges), "filtration")
    return verts, edges


def components(verts, edges, p):
    parent = {x: x for x, g in verts.items() if le(g, p)}

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y, g in edges:
        if le(g, p):
            parent[root(x)] = root(y)
    groups = defaultdict(list)
    for x in parent:
        groups[root(x)].append(x)
    return tuple(sorted(tuple(xs) for xs in groups.values()))


def module(lengths):
    vertices, edges = graph(lengths)
    bags = {p: components(vertices, edges, p) for p in GRID}
    dim = {p: len(lst) for p, lst in bags.items()}
    maps = {}
    for p, q in product(GRID, repeat=2):
        if not le(p, q):
            continue
        index = {x: i for i, bag in enumerate(bags[q]) for x in bag}
        maps[p, q] = tuple(index[bag[0]] for bag in bags[p])
        for i, bag in enumerate(bags[p]):
            require(all(index[v] == maps[p, q][i] for v in bag), "component map")
    for p, q, r in product(GRID, repeat=3):
        if le(p, q) and le(q, r):
            require(tuple(maps[q, r][i] for i in maps[p, q]) == maps[p, r], "functoriality")
    require(dim[U] == 1 and dim[A] == sum(lengths), "dimension")
    return dim, maps


def perm(maps):
    def inv(h):
        require(sorted(h) == list(range(len(h))), "anchor not invertible")
        return {y: x for x, y in enumerate(h)}
    first, last = inv(maps[B, C]), inv(maps[A, D])
    return tuple(last[maps[B, D][first[x]]] for x in maps[A, C])


def orbit_count(p):
    left, sizes = set(range(len(p))), []
    while left:
        j, width = min(left), 0
        while j in left:
            left.remove(j)
            width += 1
            j = p[j]
        sizes.append(width)
    return sorted(sizes)


def all_intervals():
    for mask in range(1, 1 << len(GRID)):
        I = tuple(x for j, x in enumerate(GRID) if mask >> j & 1)
        if any(y not in I and le(x, y) and le(y, z) for x, z in product(I, repeat=2) for y in GRID):
            continue
        seen, work = {I[0]}, [I[0]]
        while work:
            x = work.pop()
            for y in I:
                if y not in seen and (le(x, y) or le(y, x)):
                    work.append(y)
                    seen.add(y)
        if len(seen) == len(I):
            yield I


def generalized(I, diagram):
    """rank of lim -> colim from one block elimination.

    L is the system of limit equations, B the matrix of colimit relations.
    The rank is rank [[L,0],[Pi,B]] - rank L - rank B for projection
    Pi onto a single grade followed by inclusion into the direct sum.
    """
    dim, maps = diagram
    idx = {(x, i): j for j, (x, i) in enumerate((x, i) for x in I for i in range(dim[x]))}
    n = len(idx)
    L, Bmat, rel = [], [{} for _ in range(n)], n
    for x, y in product(I, repeat=2):
        if not le(x, y) or sum(y)-sum(x) != 1:
            continue
        lines = [{idx[y, j]: -1} for j in range(dim[y])]
        for i, j in enumerate(maps[x, y]):
            add(lines[j], idx[x, i], 1)
            add(Bmat[idx[x, i]], rel, 1)
            add(Bmat[idx[y, j]], rel, -1)
            rel += 1
        L.extend(lines)
    cost = rank(L) + rank(Bmat)
    for i in range(dim[I[0]]):
        a = idx[I[0], i]
        add(Bmat[a], a, 1)
    ans = rank(L + Bmat) - cost
    require(0 <= ans <= min(dim[x] for x in I), "limit rank range")
    return ans


def binary_nullity(diagram, r):
    dim, maps = diagram
    n = dim[A]
    rows = [{} for _ in range(2*n*r)]
    for i, j in product(range(r), range(n)):
        xi, yi, xnext = i*n+j, (r+i)*n+j, ((i+1) % r)*n+j
        add(rows[i*n+maps[A, C][j]], xi, 1)
        add(rows[i*n+maps[B, C][j]], yi, 1)
        add(rows[(r+i)*n+maps[A, D][j]], xnext, 1)
        add(rows[(r+i)*n+maps[B, D][j]], yi, 1)
    return 2*n*r-rank(rows)


def companion_nullity(diagram, prime):
    """Polynomial 1+x+...+x^(p-1) for the prime order witness."""
    dim, maps = diagram
    n, d = dim[A], prime-1
    rows = [{} for _ in range(2*n*d)]
    for i, j in product(range(d), range(n)):
        xs, ys = i*n+j, (i+d)*n+j
        add(rows[i*n+maps[A, C][j]], xs, 1)
        add(rows[i*n+maps[B, C][j]], ys, -1)
        add(rows[(i+d)*n+maps[B, D][j]], ys, 1)
        dst = rows[(i+d)*n+maps[A, D][j]]
        if i:
            add(dst, (i-1)*n+j, -1)
        add(dst, (d-1)*n+j, 1)
    return 2*n*d-rank(rows)


def direct_powers(p, steps):
    """Iterate the integer transfer 4H on each initial vector."""
    n, out = len(p), [0]*(steps+1)
    for start in range(n):
        xs = [0]*n
        xs[start] = 1
        for j in range(steps+1):
            out[j] += xs[start]
            if j == steps:
                break
            ys = [2*x for x in xs]
            for i, z in enumerate(p):
                ys[z] += xs[i]
                ys[i] += xs[z]
            xs = ys
    return [F(x, 4**j) for j, x in enumerate(out)]


def cycle_formula(lengths, j):
    return sum(F(l*(comb(2*j, j) + 2*sum(comb(2*j, j+q) for q in range(l, j+1, l))), 4**j)
               for l in lengths)


def check_resolvent(S, T, diff):
    # sqrt(1-z)=(1-w)/(1+w). The omitted series has a rational absolute bound.
    for w in [F(1, 3), F(1, 5), F(-1, 8)]:
        z = 4*w/(1+w)**2
        G = sum(sign*l*w**l/(1-w**l) for seq, sign in [(S, 1), (T, -1)] for l in seq)
        exact = 2*G*(1+w)/(1-w)
        partial = sum(x*z**i for i, x in enumerate(diff))
        require(abs(exact-partial) <= 2*sum(S)*abs(z)**len(diff)/(1-abs(z)), "resolvent tail")


def verify_finite():
    intervals = list(all_intervals())
    p1, p2 = (4, 7), (5, 6)
    d1, d2 = module(p1), module(p2)
    require(all(generalized(I, d1) == generalized(I, d2) for I in intervals), "interval equality")
    print(f"PASS  {len(intervals)} convex connected restrictions on the 3 by 3 grid for {p1} and {p2}")
    for S, T in [(p1, p2), ((3, 5), (4, 4)), ((11, 12, 14, 16, 19), (12, 13, 14, 16, 17))]:
        values = []
        for lengths in [S, T]:
            diagram = module(lengths)
            p = perm(diagram[1])
            require(orbit_count(p) == sorted(lengths), "permutation readout")
            for r in range(1, max(lengths)+1):
                require(binary_nullity(diagram, r) == sum(gcd(r, l) for l in lengths), "binary cycle system")
            if min(lengths) >= 11:
                require(companion_nullity(diagram, 11) == 10*sum(l % 11 == 0 for l in lengths),
                        "companion of order 11")
            powers = direct_powers(p, 96)
            require(powers == [cycle_formula(lengths, j) for j in range(len(powers))], "trace formula")
            values.append(powers)
        diff = [x-y for x, y in zip(*values)]
        b = min(l for l in set(S+T) if S.count(l) != T.count(l))
        require(next(j for j, v in enumerate(diff) if v) == b, "first time")
        require(diff[b] == F(2*b*(S.count(b)-T.count(b)), 4**b), "first difference")
        check_resolvent(S, T, diff)
        print(f"PASS  {S} / {T}, n={sum(S)}, first power difference at {b} is {diff[b]}")
    print("PASS  integer cyclic systems, order-11 companion, powers 0..96 and three resolvent tails per pair")


def check_purity_and_cap():
    # Direct finite powers, including repeated cycle sizes. The same
    # extra copies must scale the trace and inversely scale the purity.
    S, T = (4, 7), (5, 6)
    for lengths in (S, T):
        p = direct_powers(perm(module(lengths)[1]), 64)
        mult = direct_powers(perm(module(lengths*3)[1]), 64)
        for j in range(33):
            purity = p[2*j] / p[j]**2
            require(F(1, sum(lengths)) <= purity <= F(1, len(lengths)), "purity range")
            require(mult[2*j] / mult[j]**2 == purity / 3, "purity repetition")
        # Recover values at 4, 8, 16, 32 and 64 from the first-step
        # ratios and Z(2), computed from the no-winding term alone.
        z = F(sum(lengths) * comb(4, 2), 4**2)
        for j in (2, 4, 8, 16, 32):
            z = z**2 * (p[2*j] / p[j]**2)
            require(z == p[2*j], "purity doubling")
    # Explicit repeated-length pair by the order-six forward difference.
    m = 120
    weights = [(-1)**i * comb(6, i) for i in range(7)]
    for j in range(6):
        require(sum(c*(m+i)**j for i, c in enumerate(weights)) == 0, "finite difference")
    repeated = [tuple(m+i for i, c in enumerate(weights) for _ in range(max(0, sign*c)))
                for sign in (1, -1)]
    require(sum(repeated[0]) == sum(repeated[1]) and len(repeated[0]) == len(repeated[1]), "repeat sizes")
    for seq in repeated:
        require(sum(gcd(1, l) for l in seq) == 32, "repeat count")
    print("PASS  exact purity ratios, repetition scaling and doubling. Checked a bounded-multiplicity collision.")


def exhaustive():
    trials, collisions = 0, 0
    for m in range(4, 14):
        by_size = defaultdict(list)
        for S in combinations(range(m, 2*m), m//2):
            by_size[sum(S)].append(S)
        for group in by_size.values():
            codes = set()
            for S in group:
                trials += 1
                code = tuple(sum(gcd(r, l) for l in S) for r in range(1, 2*m))
                require(code not in codes, "reconstruction collision")
                codes.add(code)
            collisions += comb(len(group), 2)
    print(f"PASS  {trials} subsets for m=4..13, excluding collisions among {collisions} equal-size pairs")


def explicit():
    for s in (8, 10, 12):
        r, m = 2**s, 4**s
        signs = [(-1)**i.bit_count() for i in range(r)]
        for j in range(s):
            require(sum(a*i**j for i, a in enumerate(signs)) == 0, "Prouhet power sums")
        require(sum(a*i**s for i, a in enumerate(signs)) != 0, "next power sum")
        q = F(5*r, m)
        bound = 120*m*r*q**s/(1-q)
        if s == 10:
            require(bound == F(146484375, 146853376649297133568) and bound < F(1, 10**12), "explicit bound")
        print(f"PASS  s={s}, m={m}, all-time bound {bound} (about {float(bound):.4g})")


if __name__ == "__main__":
    verify_finite()
    exhaustive()
    check_purity_and_cap()
    explicit()
