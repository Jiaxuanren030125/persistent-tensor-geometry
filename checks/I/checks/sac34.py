"""Exact finite checks for notes/SAC34.md. Python 3.10+ and the standard library.

Default: recompute and compare with the JSON beside this script.
Pass --write to replace only that JSON. No arithmetic-paper theorem is assumed.
"""
from __future__ import annotations

import argparse
import itertools as it
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from random import Random


OUT = Path(__file__).with_suffix(".json")


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def rank(rows, p):
    """Row rank over F_p. Columns can be passed instead."""
    pivots = {}
    for row in rows:
        v = [a % p for a in row]
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j not in pivots:
                inv = pow(a, -1, p)
                pivots[j] = [(inv*x) % p for x in v]
                break
            v = [(x - a*y) % p for x, y in zip(v, pivots[j])]
    return len(pivots)


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            lead = x.bit_length()
            if lead not in pivots:
                pivots[lead] = x
                break
            x ^= pivots[lead]
    return len(pivots)


def basis(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(A, B, p):
    return [[sum(x*y for x, y in zip(row, col)) % p
             for col in zip(*B)] for row in A]


def kron(v, w):
    return [x*y for x in v for y in w]


def pmul(f, g, p):
    out = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] = (out[i+j]+a*b) % p
    return out


def pencil(A, f, s, p, enlarged):
    """Assemble D_x itself as a k-linear map. f listed from constant term."""
    n = len(A)
    fs = [1]
    for _ in range(s):
        fs = pmul(fs, f, p)
    q = len(fs)-1
    zero = [0]*n
    E = basis(n)
    # Input bases are columns of the inclusions into k^(2n).
    U = [[v+zero for v in E], [zero+v for v in E],
         [v+v for v in E], [v+list(c) for v, c in zip(E, zip(*A))]]
    X = basis(q)[1:] + [[(-a) % p for a in fs[:-1]]]
    cols = []
    for i in range(4):
        for v in (basis(2*n) if enlarged & (1 << i) else U[i]):
            for j, e in enumerate(basis(q)):
                col = kron(v, e)
                one = col if i != 1 else [0]*len(col)
                two = ([0]*len(col) if i == 0 else
                       kron(v, X[j]) if i == 3 else col)
                cols.append(one+two)
    return len(cols)-rank(cols, p)


def polynomial_nullity(A, f, s, p):
    """Independent prediction from p(A)^s, with no star matrix."""
    E = basis(len(A))
    B = [[0]*len(A) for _ in A]
    for a in reversed(f):
        B = mm(B, A, p)
        for i in range(len(A)):
            B[i][i] = (B[i][i]+a) % p
    C = E
    for _ in range(s):
        C = mm(B, C, p)
    return len(A)-rank(C, p)


def pencil_checks():
    specs = [
        (2, 2, [(1, 1, 1)]),
        (2, 3, [(1, 1, 1), (1, 1, 0, 1), (1, 0, 1, 1)]),
        (3, 1, [(1, 1)]),
        (3, 2, [(1, 1), (1, 0, 1), (2, 1, 1), (2, 2, 1)]),
        (5, 1, [(3, 1), (2, 1), (1, 1)])]
    result = []
    for p, n, polys in specs:
        E = basis(n)
        total, used, calls = p**(n*n), 0, 0
        for data in it.product(range(p), repeat=n*n):
            A = [data[i:i+n] for i in range(0, n*n, n)]
            B = [[a-e for a, e in zip(row, eye)] for row, eye in zip(A, E)]
            if rank(A, p) != n or rank(B, p) != n:
                continue
            used += 1
            for f in polys:
                for s in (1, 2):
                    seen = pencil(A, f, s, p, 0)
                    predicted = polynomial_nullity(A, f, s, p)
                    check(seen == predicted, ("pencil", p, A, f, s, seen, predicted))
                    calls += 1
                    if used == 1:
                        for enlarged in range(1, 16):
                            seen = pencil(A, f, s, p, enlarged)
                            predicted = enlarged.bit_count()*n*s*(len(f)-1)
                            check(seen == predicted, ("saturation", p, A, f, s, enlarged))
                            calls += 1
        result.append({"field": p, "order": n, "all_matrices": total,
                       "admissible": used, "direct_pencil_checks": calls})
    return result


@lru_cache(None)
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,)+tail for i in range(min(n, cap), 0, -1)
                 for tail in parts(n-i, i))


def canonical_checks(p, max_n):
    """Enumerate formal rational canonical forms, not just triangular matrices."""
    counts = {}
    pool = []
    for d in range(1, max_n+1):
        counts[d] = (p**d-sum(j*m for j, m in counts.items() if d % j == 0))//d
        pool.extend([d]*(counts[d]-(2 if d == 1 else 0)))

    def forms(n, start):
        if n == 0:
            yield ()
            return
        for index in range(start, len(pool)):
            d = pool[index]
            if d > n:
                break
            for load in range(1, n//d+1):
                for shape in parts(load, load):
                    for tail in forms(n-d*load, index+1):
                        yield ((index, shape),)+tail

    first = {}
    totals = {}
    for n in range(1, max_n+1):
        bags = {}
        count = 0
        for form in forms(n, 0):
            count += 1
            for depth in (1, 2):
                # Recompute the nullity signatures by summing min(s,e).
                key = tuple((i, tuple(sum(min(s, e) for e in shape)
                                      for s in range(1, depth+1)))
                            for i, shape in form)
                char = tuple((i, sum(shape)) for i, shape in form)
                for known in (False, True):
                    test = depth, known
                    token = test, key, char if known else ()
                    if token in bags and test not in first:
                        check(form != bags[token], "canonical-form enumerator repeated an entry")
                        first[test] = n
                    bags[token] = form
        totals[n] = count
    for depth in (1, 2):
        dmin = 2 if p == 2 else 1
        same_char = (2*depth+2)*dmin
        check(first[depth, True] == same_char, ("threshold with char", p, depth))
        check(first[depth, False] == (same_char if p <= 3 else 2*depth+1),
              ("threshold", p, depth))
    return {"field": p, "admissible_forms_by_order": totals,
            "first_collision": [{"depth": d, "no_char": first[d, False],
                                 "with_char": first[d, True]} for d in (1, 2)]}


def ratio(v):
    a, b, c, d = v
    return Fraction((c-a)*(d-b), (c-b)*(d-a))


def parity_Q():
    data = [0, 1, 2, 3, 4, 6, 8, 10]
    vals = [ratio([data[2*i+bit] for i, bit in enumerate(s)])
            for s in it.product(range(2), repeat=4)]
    check(len(set(vals)) == 16, "rational cross-ratios")
    check(len({(v.numerator*pow(v.denominator, -1, 47)) % 47 for v in vals}) == 16,
          "residue cross-ratios")
    return {"slopes": data, "cross_ratios": list(map(str, vals))}


# Use a small, explicitly checked extension for the characteristic-two test.
DEG = 11
FIELD_POLY = (1 << DEG) | 5


def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def times(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
    return rem(v, FIELD_POLY)


def power(a, n):
    v = 1
    while n:
        if n & 1:
            v = times(v, a)
        a = times(a, a)
        n //= 2
    return v


def ratio_binary(v):
    a, b, c, d = v
    return times(times(c ^ a, d ^ b),
                 power(times(c ^ b, d ^ a), (1 << DEG)-2))


@lru_cache(None)
def line_constraints(source, target):
    """All k-linear, not just K-linear, blocks G with G L(source) in L(target)."""
    # Unknown entries of G in row-major order; output (u,v) must satisfy v=target*u.
    rows = []
    for j in range(DEG):
        x = 1 << j
        w = x | (times(x, source) << DEG)
        for bit in range(DEG):
            equation = w << ((DEG+bit)*2*DEG)
            for k in range(DEG):
                if (times(1 << k, target) >> bit) & 1:
                    equation ^= w << (k*2*DEG)
            rows.append(equation)
    return rows


def parity_binary():
    check(all(rem(FIELD_POLY, g) for g in range(2, 1 << (DEG//2+1))),
          "extension polynomial has a small divisor")
    data = [1531, 1857, 416, 1351, 421, 886, 1231, 1115, 117, 262]
    vals = [ratio_binary([data[2*i+bit] for i, bit in enumerate(s)])
            for s in it.product(range(2), repeat=4)]
    orbit = {power(v, 1 << j) for v in vals for j in range(DEG)}
    check(len(orbit) == 16*DEG, "Frobenius orbit collision")
    words = list(it.product(range(2), repeat=5))
    plus, minus = [[s for s in words if sum(s) % 2 == a] for a in (0, 1)]
    for s in plus:
        for t in minus:
            rows = (row for i in range(5)
                    for row in line_constraints(data[2*i+s[i]], data[2*i+t[i]]))
            check(binary_rank(rows) == (2*DEG)**2, ("nonzero cross block", s, t))
        for i in range(5):
            change = tuple(bit ^ (i == j) for j, bit in enumerate(s))
            check(change in minus and all(s[j] == change[j] for j in range(5) if j != i),
                  ("flip", s, i))
    return {"arms": 5, "base_field": 2, "extension_polynomial": "x^11+x^2+1",
            "slopes_in_power_basis_bitmasks": data, "cross_ratios": vals,
            "distinct_conjugates": len(orbit), "arm_dimension": len(plus)*DEG,
            "ordered_plus_minus_block_pairs": len(plus)*len(minus),
            "full_rank_of_each_binary_block_system": (2*DEG)**2}


def small_five():
    p = 11
    values = {}
    funcs = [lambda a, b: a, lambda a, b: b,
             lambda a, b: Fraction(b, a),
             lambda a, b: Fraction(b*(a-1), a*(b-1)),
             lambda a, b: Fraction(a-1, b-1)]
    for which, f in zip([5, 4, 3, 2, 1], funcs):
        pair = [f(2, 4), f(3, 8)]
        residues = [x.numerator*pow(x.denominator, -1, p) % p for x in pair]
        check(len(set(residues)) == 2, ("deleted fourth normal form", which))
        values[which] = residues
    # Verify existence of actual invertible maps after each deletion. Compute all
    # 4x4 solutions by row reduction, then enumerate the nullspace over F_11.
    E = basis(4)
    def arms(plus):
        return [E[:2], E[2:], [[1,0,1,0], [0,1,0,1]],
                [[1,0,2,0], [0,1,0,3]],
                [[1,0,4,int(not plus)], [0,1,int(plus),8]]]

    def nullspace(rows, n):
        rows = [[x % p for x in r] for r in rows]
        piv = []
        for j in range(n):
            m = len(piv)
            idx = next((i for i in range(m, len(rows)) if rows[i][j]), None)
            if idx is None:
                continue
            rows[m], rows[idx] = rows[idx], rows[m]
            inv = pow(rows[m][j], -1, p)
            rows[m] = [x*inv % p for x in rows[m]]
            for i in range(len(rows)):
                if i != m:
                    c = rows[i][j]
                    rows[i] = [(x-c*y) % p for x, y in zip(rows[i], rows[m])]
            piv.append(j)
        result = []
        for j in range(n):
            if j in piv:
                continue
            vec = [0]*n
            vec[j] = 1
            for i, pivot in enumerate(piv):
                vec[pivot] = -rows[i][j] % p
            result.append(vec)
        return result

    maps = {}
    left, right = arms(True), arms(False)
    for omitted in range(6):
        constraints = [kron(ann, src)
                       for i in range(5) if i+1 != omitted
                       for src in left[i] for ann in nullspace(right[i], 4)]
        kernel = nullspace(constraints, 16)
        n_inv = 0
        for coeff in it.product(range(p), repeat=len(kernel)):
            v = [sum(c*row[j] for c, row in zip(coeff, kernel)) % p for j in range(16)]
            n_inv += rank([v[t:t+4] for t in range(0, 16, 4)], p) == 4
        check(bool(n_inv) == bool(omitted), ("five-arm GL test", omitted, n_inv))
        maps[omitted] = n_inv
    test = [[1,0], [0,1], [1,1], [1,2], [1,4]]
    hom_dimensions = []
    for S in (left, right):
        eqns = [kron(a, source) for source, target in zip(test, S)
                for a in nullspace(target, 4)]
        hom_dimensions.append(8-rank(eqns, p))
    check(hom_dimensions == [1, 0], "five-arm test")
    return {"field": p, "normalized_diagonals_after_deletion": values,
            "number_of_invertible_maps_by_omitted_arm_0_means_none": maps,
            "test_Hom_dimensions": hom_dimensions}


def arms_of(A, B, eps):
    return [[j for j, b in enumerate(B)
             if max(b[0]-a[0], b[1]-a[1]) <= eps] for a in A]


def shifts():
    """Compare the finite criterion with direct GL matching over F_5."""
    p = 5
    def lines(a):
        return [(1,0), (0,1), (1,1), (1,a)]
    gl = [g for g in it.product(range(p), repeat=4)
          if (g[0]*g[3]-g[1]*g[2]) % p]
    masks = {}
    for a,b in it.product((2,3), repeat=2):
        masks[a,b] = []
        for u,v,w,z in gl:
            labels = {(i,j)
                      for i,(x,y) in enumerate(lines(a))
                      for j,(s,t) in enumerate(lines(b))
                      if ((u*x+v*y)*t-(w*x+z*y)*s) % p == 0}
            masks[a,b].append(labels)
    sets = [list(zip(x,y[::-1])) for x in it.combinations(range(5), 4)
            for y in it.combinations(range(5), 4)]
    count = 0
    incompatible = 0
    for A,B,eps in it.product(sets, sets, range(5)):
        J, I = arms_of(A, B, eps), arms_of(B, A, eps)
        nonempty = all(J+I)
        pairs = {(i,t[0]) for i,t in enumerate(J) if len(t) == 1}
        pairs |= {(t[0],j) for j,t in enumerate(I) if len(t) == 1}
        partial = len(pairs) == len({i for i,j in pairs}) == len({j for i,j in pairs})
        if nonempty and partial:
            check(all(j < l for i,j in pairs for k,l in pairs if i < k), "ordering")
        for a,b in masks:
            criterion = nonempty and partial and (len(pairs) < 4 or a == b)
            actual = nonempty and any(pairs <= mask for mask in masks[a,b])
            check(criterion == actual, ("different supports", A, B, a, b, eps))
            count += 1
            incompatible += not criterion
    return {"field": p, "configurations_per_direction": len(sets), "group_order": len(gl),
            "tested_pairs_and_thresholds": count, "negative_cases": incompatible}


def sharp_ratios():
    """Check extremal witnesses and sample independent block-rank inequalities."""
    stats = []
    rng = Random(143)
    for h, p in it.product(range(2, 8), (2, 3, 5, 11)):
        E = basis(h)
        def Y1(i, j):
            return [[(a-(s == i)*b) % p for a,b in zip(E[s],E[0])]
                    for s in range(1, j+1)]

        def X2(i, j):
            return E[:j-1]+[[int(k == h-1)+int(i and k == i-1)
                              for k in range(h)]]

        def A1(i, j): return E[:j]
        def B2(i, j): return E[:j]

        # At their last non-full stage the first pair's target hyperplanes
        # have independent normal vectors. The initial source intersection
        # equals the line e1. For the second pair the witness takes sums.
        normals = [[int(k == 0)+int(i != 0 and k == i) for k in range(h)]
                   for i in range(h)]
        check(rank(normals, p) == h, "target intersection")
        check(all(sum(x*y for x,y in zip(row,normals[i])) % p == 0
                  for i in range(h) for row in Y1(i,h-1)), "normal vector")
        check(rank([X2(i,1)[0] for i in range(h)], p) == h, "source span")
        tested = 0
        for X,Y,sign in ((A1,Y1,1),(X2,B2,-1)):
            for i,j in it.product(range(h), range(1,h)):
                for U in (X,Y):
                    check(rank(U(i,j), p) == j, ("dimension", h,p,i,j))
                    if j+1 < h:
                        check(rank(U(i,j)+U(i,j+1), p) == j+1, "flag")
                if j+1 < h:
                    check(rank(Y(i,j)+X(i,j+1),p) == j+1, "reverse inclusion")
            for _ in range(64):
                n = rng.randint(2,h+1)
                b = rng.randint(1,4)
                trials = [(rng.randrange(h),rng.randint(1,h-1),
                           [rng.randrange(p) for _ in range(b)])
                          for _ in range(n)]
                def value(f):
                    return rank([kron(x,c) for i,j,c in trials for x in f(i,j)],p)
                check(sign*(value(Y)-value(X)) >= 0, ("deformation inequality", h, p))
                tested += 1
        stats.append({"field":p, "height":h, "full_to_small_ratio":2*h-1,
                      "sampled_block_inequalities":tested})
    return stats


def mixed_ranks():
    """Exact conditional ranks from the projected multiplication; sampled masks.

    Four source slots sit at the four different anchors. Each has W_i nonzero
    only at its own label. All columns are built in the shared output basis.
    """
    rng = Random(1701)
    p = 5
    tags = [("S",i) for i in range(4)]+[("D",i) for i in range(4)]+[("C",0)]
    def test(lam, sources, outputs, scalars, ys, us):
        W = [(1,0),(0,1),(1,1),(1,lam)]
        # S_i uses two ambient copies V+V. D_i and C use single copies.
        cols=[]
        for j in range(4):
            beta=1
            for i in range(4):
                if i != j:
                    beta = beta*scalars[i] % p
            def double(slot):
                coeff = 0
                for k in range(4):
                    if k == j:
                        continue
                    gamma = 1
                    for l in range(4):
                        if l != j and l != k:
                            gamma = gamma*scalars[l] % p
                    coeff = (coeff+gamma*slot[k]) % p
                return coeff
            def add(items):
                v = [0]*26
                for offset, c, w, tag in items:
                    if tag in outputs:
                        for bit in (0,1):
                            v[offset+bit] += c*w[bit]
                cols.append(v)
            for i in range(4):
                if ("S",i) in sources[j]:
                    for v in basis(2):
                        add([(4*i,beta,v,("S",i)), (16+2*i,double(us),v,("D",i)),
                             (24,double(ys[i]),v,("C",0))])
                    if j == i:
                        add([(4*i+2,beta,W[i],("S",i)),
                             (24,double(ys[i]),W[i],("C",0))])
                if ("D",i) in sources[j]:
                    for v in basis(2):
                        add([(16+2*i,beta,v,("D",i))])
            if ("C",0) in sources[j]:
                for v in basis(2):
                    add([(24,beta,v,("C",0))])
        return len(cols), rank(cols,p)
    seen=set()
    tests=512
    for rep in range(tests):
        sources=[{tag for tag in tags if rng.getrandbits(1)} for _ in range(4)]
        outputs={tag for tag in tags if rng.getrandbits(1)}
        scalars=[rng.randrange(p) for _ in range(4)]
        ys=[[rng.randrange(p) for _ in range(4)] for _ in range(4)]
        us=[rng.randrange(p) for _ in range(4)]
        if rep < 16:
            # Force only a selected subset of W_i to survive in C after D_i.
            sources=[{("S",j)} if rep>>j&1 else set() for j in range(4)]
            outputs={("C",0)}|{("D",i) for i in range(4)}
            scalars=[1]*4
            ys=[[1]*4 for _ in range(4)]
            us=[1]*4
        values={test(l,sources,outputs,scalars,ys,us) for l in (2,3,4)}
        check(len(values) == 1, ("mixed product rank",rep))
        _, r=values.pop()
        if rep < 16:
            check(r == 2*rep.bit_count()+min(2,rep.bit_count()), "masked product")
        seen.add(r)
    return {"field":5, "cross_ratios":[2,3,4], "conditional_tests":tests,
            "deliberate_cancellation_tests":16, "conditional_ranks":sorted(seen)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = {"pencils":pencil_checks(),
              "depth":[canonical_checks(p,n) for p,n in [(2,12),(3,6),(5,6)]],
              "parity_Q":parity_Q(),"parity_F2":parity_binary(),
              "small_five":small_five(),"different_supports":shifts(),
              "sharp_ratios":sharp_ratios(),"mixed_masks":mixed_ranks()}
    encoded = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(encoded, encoding="utf8")
    else:
        check(json.loads(encoded) == json.loads(OUT.read_text(encoding="utf8")),
              "stored SAC34 results differ")
    print("PASS sac34: pencils, depth, parity, five-arm maps, supports, two stability gaps, mixed masks")


if __name__ == "__main__":
    main()

