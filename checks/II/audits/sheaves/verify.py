"""Finite regression tests for the algebra in RESULT and PARITY.

Standard-library Python 3.10+. These checks do not prove the sheaf statements.
No network, imports from R1, external data or random seeds are used.
"""
from __future__ import annotations
import argparse
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json


def power_above(p, m):
    x = 1
    while x < m:
        x *= p
    return x


def monomial(j, r):
    """Signed coefficient list of T^j modulo T^(2r)-T^r+1."""
    sign = -1 if (j // (3*r)) % 2 else 1
    e = j % (3*r)
    if e < 2*r:
        return ((e, sign),)
    return ((e-r, sign), (e-2*r, -sign))


def arithmetic():
    total = 0
    for m in range(2, 24):
        size = m*m + m + 2
        r = power_above(2, size) * power_above(3, size)
        for j in range(1, size+1):
            q = gcd(j, 6*r)
            assert r % q == 0
            # Extended Euclidean coefficients solve j*k = r mod 6r.
            k = ((r//q)*pow(j//q, -1, (6*r)//q)) % ((6*r)//q)
            assert k > 0 and (j*k-r) % (6*r) == 0
            # T^r (1+T^j+...+T^((k-1)j)) (1-T^j)
            reduced = {}
            for a, weight in ((r,1), (r+j*k,-1)):
                for e,c in monomial(a,r):
                    reduced[e] = reduced.get(e,0) + weight*c
            assert {e:c for e,c in reduced.items() if c} == {0:1}
            total += 1
    return {"metric_sizes": [2,23], "unit_identities_checked": total}


def rank2(vectors):
    pivots = {}
    for v in vectors:
        while v:
            col = v.bit_length()
            other = pivots.get(col)
            if other is None:
                pivots[col] = v
                break
            v ^= other
    return len(pivots)


def frame():
    report = {}
    for m in (2,3):
        size = m*m+m+2
        r = power_above(2,size)*power_above(3,size)
        d = 2*r
        # None is infinity. The string zero denotes parameter 0.
        labels = [None, "zero"] + list(range(size-2))
        blocks = []
        for t in labels:
            cols = []
            for j in range(d):
                v = 0
                for i in range(m):
                    if t is None:
                        terms = [(j,1)] if i == m-1 else []
                    elif t == "zero":
                        terms = [(j,1)] if i == 0 else []
                    else:
                        terms = monomial(j+t*i,r)
                    for e, coefficient in terms:
                        assert abs(coefficient)==1
                        v ^= 1 << (d*i+e)
                cols.append(v)
            blocks.append(cols)
        checked = 0
        for selection in combinations(blocks,m):
            assert rank2(e for b in selection for e in b) == m*d
            checked += 1
        report[str(m)] = {"block_width": d, "full_bases_checked_mod_2":checked}
    return report


def permutations():
    # Includes repeated values within a row. Test all five-point line metrics
    # with adjacent integer spacings in [1,4], plus an equilateral input.
    count = 0
    pairs = 0
    for gaps in [None] + list(product(range(1,5), repeat=4)):
        coords = [0]
        if gaps:
            for g in gaps:
                coords.append(coords[-1]+g)
        metric = [[abs(i-j) for j in coords] for i in coords] if gaps else [
            [int(i!=j) for j in range(5)] for i in range(5)]
        assigned = []
        for z in range(5):
            obj = []
            for row in metric:
                sites = sorted(set(row))
                pos = sites.index(row[z])
                obj.extend([sites[pos], *sites[:pos], *sites[pos+1:]])
            assigned.append(obj)
        for i,j in combinations(range(5),2):
            assert max(abs(a-b) for a,b in zip(assigned[i],assigned[j])) == metric[i][j]
            pairs += 1
        count += 1
    return {"metric_instances":count, "pairwise_displacements":pairs}


def mul(A,B):
    result = [[0]*len(B[0]) for _ in A]
    for i,row in enumerate(A):
        for k,a in enumerate(row):
            if a:
                for j,b in enumerate(B[k]):
                    result[i][j] += a*b
    return result


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def neg(A):
    return [[-a for a in row] for row in A]


def complement(A):
    return [[int(i==j)-a for j,a in enumerate(row)] for i,row in enumerate(A)]


def blocks(A,B,C,D):
    return [a+b for a,b in zip(A+C,B+D)]


def flag_lifts():
    count = 0
    # The two flags have slopes with large determinant. For common shift
    # s>=1 each one-step line is sent into a full annihilator at level -1.
    for g in range(1,9):
        for s in range(1,g+1):
            for slope in (2,7,101):
                b = 2
                n = (g+1)*b
                # Work in level numbers shifted by one. A maps level 0
                # identically, level 1 to a primitive line, later levels to 0.
                A = [[1,0,1,0]+[0]*(n-4), [0,1,0,0]+[0]*(n-4)]
                B = [[1,0,1,0]+[0]*(n-4), [0,1,slope,0]+[0]*(n-4)]
                V = [[1,3],[0,1]]
                Vi = [[1,-3],[0,1]]
                P = mul(V,A)+[[0]*n for _ in range(n-2)]
                Q = mul(Vi,B)+[[0]*n for _ in range(n-2)]
                # Add deterministically chosen kernel elements at all
                # reachable shifted levels. The second column of each line
                # block, and both columns of later blocks, map to zero.
                for j in range(n):
                    target = max(0,j//2-s)
                    if target:
                        P[2*target+1][j] += j-5
                        Q[2*target+1][j] += 7-2*j
                assert mul(B,P)==mul(V,A) and mul(A,Q)==mul(Vi,B)
                U = blocks(eye(n),neg(Q),P,complement(mul(P,Q)))
                Ui = blocks(complement(mul(Q,P)),Q,neg(P),eye(n))
                assert mul(U,Ui)==mul(Ui,U)==eye(2*n)
                src = [j//2 for j in range(n)]
                null = [max(0,j-s) for j in src]
                for M,domain,target in ((U,src+null,null+src),(Ui,null+src,src+null)):
                    assert all(abs(target[i]-domain[j])<=s
                               for i,row in enumerate(M) for j,v in enumerate(row) if v)
                AN = [row+[0]*n for row in A]
                BN = [[0]*n+row for row in B]
                assert mul(BN,U)==mul(V,AN) and mul(AN,Ui)==mul(Vi,BN)
                count += 1
    return {"two_sided_integral_checks":count, "max_slope_determinant":101}


def flag_exhaustive():
    # Rank-one flags with one proper level on each of four arms.
    # Enumerate GL_2(F_2), all ordered quadruples of the three lines and 
    # compare flag transport directly with annihilator matrix feasibility.
    def apply(A,x):
        return (A[0] if x&1 else 0) ^ (A[1] if x&2 else 0)
    def perp(x):
        return (x>>1) | ((x&1)<<1)
    GL = [(a,b) for a,b in product(range(1,4),repeat=2) if a!=b]
    flags = list(product(range(1,4), repeat=4))
    accepted = 0
    for M,N in product(flags,repeat=2):
        direct = any(all(apply(T,x)==y for x,y in zip(M,N)) for T in GL)
        dual = any(all(apply(V,perp(x))==perp(y) for x,y in zip(M,N)) for V in GL)
        assert direct==dual
        accepted += direct
    return {"ordered_pairs": len(flags)**2, "accepted_zero_delay": accepted}


def adapted_flags():
    """Enumerate all joint endpoint permutations of six labelled basis vectors."""
    from itertools import permutations
    g = 6
    r = list(range(g))
    X = [(e,j) for e in range(g) for j in range(r[e]+1)]
    count = 0
    for rp in permutations(r):
        Y = [(e,j) for e in range(g) for j in range(rp[e]+1)]
        n = len(X)
        assert n == len(Y)
        s = max(abs(a-b) for a,b in zip(r,rp))
        U = [[0]*n for _ in X]
        Ui = [[0]*n for _ in Y]
        for x in set(X).intersection(Y):
            U[Y.index(x)][X.index(x)] = 1
            Ui[X.index(x)][Y.index(x)] = 1
        for j in range(g):
            extra_x = [e for e,k in X if k==j and (e,k) not in Y]
            extra_y = [e for e,k in Y if k==j and (e,k) not in X]
            assert len(extra_x)==len(extra_y)
            for e,f in zip(extra_x,extra_y):
                x = X.index((e,j))
                y = Y.index((f,j))
                U[y][x] = 1
                U[Y.index((e,rp[e]))][x] += 1
                U[Y.index((f,r[f]))][x] -= 1
                Ui[x][y] = 1
                Ui[X.index((e,rp[e]))][y] -= 1
                Ui[X.index((f,r[f]))][y] += 1
        A = [[int(i==e) for e,j in X] for i in range(g)]
        B = [[int(i==e) for e,j in Y] for i in range(g)]
        assert mul(U,Ui)==mul(Ui,U)==eye(n)
        assert mul(B,U)==A and mul(A,Ui)==B
        for M,domain,target in ((U,X,Y),(Ui,Y,X)):
            assert all(abs(target[i][1]-domain[j][1])<=s
                       for i,row in enumerate(M) for j,v in enumerate(row) if v)
        count += 1
    return {"dimension":g,"all_distinct_endpoint_permutations":count}


def parity():
    # Cellular cochain differential at dimension j of RP^a is
    # 1+(-1)^j on untwisted coefficients and 1-(-1)^j on the sign system.
    checked = 0
    for p in (2,3,5,7):
        for n in range(2,31):
            sign = 1 + (-1)**(n-1)
            assert ((sign%p)!=0) == (p!=2 and n%2==1)
            if n%2 and p!=2:
                for a in (n-2,n-1):
                    for twisted in (False,True):
                        ranks = [0]+[int((1+(-1)**(i+twisted))%p!=0)
                                     for i in range(1,a+1)]+[0]
                        betti = [i for i in range(a+1) if 1-ranks[i]-ranks[i+1]]
                        expected = ([a] if a%2==0 else []) if twisted else (
                            [0,a] if a%2 else [0])
                        assert betti==expected
                        checked += 1
    return {"ordinary_and_twisted_projective_checks":checked,
            "sphere_euler_checks": 4*29}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    result = {"ring":arithmetic(), "frames": frame(), "transport":permutations(),
              "flags":flag_lifts(), "adapted":adapted_flags(), "flag_orbits":flag_exhaustive(),
              "projective":parity()}
    output = json.dumps(result, sort_keys=True, indent=2)+"\n"
    path = Path(__file__).with_name("verified.json")
    if args.write:
        path.write_text(output, encoding="utf-8")
    else:
        assert output == path.read_text(encoding="utf-8")
    print(output)


if __name__=="__main__":
    main()
