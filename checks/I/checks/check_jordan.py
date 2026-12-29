"""Independent integer checks for the three-slice construction and finite stars.

Python 3.10+. Run with --verify next to the corresponding JSON report.
All incidence matrices are built from the chosen points. Field operations in
the checks are exact. Finite samples do not prove the theorems.
"""
from __future__ import annotations

import argparse
import json
from itertools import product, combinations
from pathlib import Path

HERE = Path(__file__).resolve().with_suffix(".json")


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def le(x, y):
    return all(a <= b for a, b in zip(x, y))


def rank2(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length()
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def rankp(rows, prime):
    pivots = {}
    for row in rows:
        r = [x % prime for x in row]
        for i in range(len(r)):
            if r[i]:
                scale = r[i]
                if i not in pivots:
                    inv = pow(scale, -1, prime)
                    pivots[i] = [x * inv % prime for x in r]
                    break
                b = pivots[i]
                r = [(x - scale * y) % prime for x, y in zip(r, b)]
    return len(pivots)


def shifted(t, v):
    return [t * x + v for x in (0, 1)]


def three_slices(X, Y, C, K):
    """Integer coordinates in upper right cells at all input/output grades."""
    counts = len(X)+len(Y)
    d = len(X[0])
    max_count = max(max(map(abs, row)) for row in C)
    b = 2 * (max_count + 2)
    cell = (counts + 20) * (K+1) * b * 100
    jump = 5*(K+1)*b
    P = [tuple(cell * x + jump * (i + 2) for x in pt)
         for i, pt in enumerate(X)]
    Q = [tuple(cell * x + jump * (j + counts + 4) for x in pt)
         for j, pt in enumerate(Y)]

    def ends(B):
        return [(p[0] + b*h, p[1] - b*h, *p[2:]) for p in B
                for h in range(1, K + 1)]

    s0, s2 = ends(P), ends(Q)
    z = []
    for j, q in enumerate(Q):
        for i, p in enumerate(P):
            coeff = C[j][i]
            if not coeff:
                continue
            check(all(u<v for u,v in zip(p,q)), "illegal nonzero block")
            for row in range(1,K+1):
                cols = [row] if coeff>0 else range(1,K+1)
                for col in cols:
                    copies = coeff*(col==row)+max(0,-coeff)
                    for c in range(1,copies+1):
                        z.append((q[0]+row*b-c, p[1]-col*b+c,
                                  *((q[a]+p[a])//2 for a in range(2,d))))
    check(len(set(s0+z+s2))==len(s0)+len(z)+len(s2), "repeated point")
    for pts, bases in [(s0, X), (s2,Y)]:
        check(all(tuple(v//cell for v in p)==tuple(bases[i//K])
                  for i,p in enumerate(pts)), "point outside cell")
    # Count actual paths by intersecting neighborhoods as integer bitsets.
    cols = [sum(1<<r for r,w in enumerate(z) if le(x,w)) for x in s0]
    rows = [sum(1<<r for r,w in enumerate(z) if le(w,y)) for y in s2]
    W = [[(r&c).bit_count() for c in cols] for r in rows]
    maxranks={}
    for p in (2,3,5,101):
        e=[]
        for j,y in enumerate(Y):
            for i,x in enumerate(X):
                # Since L_K L_K^T has (u,v) entry min(u,v) with 1-based indices.
                delta=[[W[j*K+u][i*K+v]-C[j][i]*(min(u,v)+1)
                        for v in range(K)] for u in range(K)]
                if not le(x,y):
                    check(not any(any(row) for row in delta), "incomparable endpoints")
                e.append(rankp(delta,p))
        check(max(e)<=3,"rank error exceeds three")
        maxranks[str(p)] = max(e)
    return W,dict(K=K,dimension=d,sizes=[len(s0),len(z),len(s2)],max_error_rank=maxranks)


def pair_matrix(pair):
    a,b=pair
    parts=[{a,b}]+[{i} for i in (1,2,3,4) if i not in pair]
    return [[int(i in p) for i in range(1,5)] for p in parts]


def star_comparison():
    sets=[[(1,2),(2,3),(1,3)],[(1,2),(2,3),(3,4)]]
    fs=[[pair_matrix(pair) for pair in pairs] for pairs in sets]
    counts={}
    for p in (2,3,5,7,11):
        for inclusive in (False, True):
            checks=0
            for mask in range(16):
                for other in range(16):
                    if not inclusive and mask & other:
                        continue
                    def getrank(F):
                        cols=[(a,b) for a,n in enumerate((4,3,3,3))
                              if mask>>a & 1 for b in range(n)]
                        rows=[(a,b) for a,n in enumerate((4,3,3,3))
                              if other>>a & 1 for b in range(n)]
                        arr=[[int(a==c and b==e) if a==c else
                              F[c-1][e][b] if a==0 and c!=0 else 0
                              for a,b in cols] for c,e in rows]
                        return rankp(arr,p)
                    check(getrank(fs[0])==getrank(fs[1]), "multirank disagreement")
                    checks+=1
            counts["overlap" if inclusive else "disjoint"]=checks
        ranks=[rankp([r*1 + [0]*4 for r in F[0]]+
                     [[0]*4+r for r in F[1]]+[r+r for r in F[2]],p) for F in fs]
        check(ranks==[7,8],"witness")
    X=[(0,0,0)]*2
    Y=[(1,0,0),(0,1,0),(0,0,1)]
    C=[[1,0],[0,1],[1,1]]
    K=109
    W,res=three_slices(X,Y,C,K)
    lifts=[]
    for F in fs:
        rows=[]
        for jj, rr in enumerate(W):
            f=F[jj//K]
            r0=sum((a&1)<<(4*i) for i,a in enumerate(rr))
            for row in f:
                rows.append(sum(r0<<i for i,flag in enumerate(row) if flag))
        rk=rank2(rows)
        lifts.append(rk)
    check([round(r/K) for r in lifts]==[7,8],"the three-slice lift")
    res.update(dict(prime=2,actual_lifted_ranks=lifts,rounded=[round(r/K) for r in lifts],
                    max_rank_rounding_error=54))
    return dict(two_slice_checks_per_prime=counts,primes=[2,3,5,7,11],
                exact_witness=[7,8],real_parameter_lift=res)


def cube():
    # Unreduced H_0 directly from vertex-to-component maps on the Boolean cube.
    vertices=list(product((0,1),repeat=3))
    cases=[[(1,2),(2,3),(1,3)],[(1,2),(2,3),(3,4)]]
    output={}
    def parts(x,pairs):
        if sum(x)==0:
            return [(i,) for i in range(1,5)]
        if sum(x)==1:
            pair=pairs[x.index(1)]
            return [pair]+[(i,) for i in range(1,5) if i not in pair]
        return [(1,2,3,4)]
    tables=[]
    for pairs in cases:
        cols=[parts(x,pairs) for x in vertices]
        tables.append([[sum(1<<idx for idx,(x,col) in enumerate(
                    (x,col) for x,blocks in zip(vertices,cols) for col in blocks)
                   if le(x,y) and col[0] in target) for target in row]
                       for y,row in zip(vertices,cols)])
    dims=list(map(len,tables[0]))
    masks=[sum(((1<<d)-1)<<sum(dims[:i]) for i,d in enumerate(dims) if m>>i & 1)
           for m in range(256)]
    for m,mask in enumerate(masks):
        for n in range(256):
            vals=[rank2(row&mask for i,rows in enumerate(tab)
                        if n>>i & 1 for row in rows) for tab in tables]
            check(vals[0]==vals[1],("cube",m,n))
    return dict(prime=2,inclusive_pairs=256**2,disjoint_pairs=3**8,
                h0_dimensions=dims)


def imperfect_field():
    # Quadratic identity in characteristic two.
    def q(X):
        return sum(X[4*i+(i^v)]*X[4*j+(j^v)] for v in range(4)
                   for i,j in combinations(range(3),2))%2
    for v in range(4):
        P=[int((i^j)==v) for i in range(4) for j in range(4)]
        check(q(P)==1,"quadratic values")
        for a in range(16):
            e=[int(i==a) for i in range(16)]
            check(q([x+y for x,y in zip(P,e)])==q(P)^q(e),"polar identity")
    for x in product([0,1],repeat=4):
        for y in product([0,1],repeat=4):
            check(q([i*j for i in x for j in y])==0,"outer product")
    return dict(polar_equations=64,outer_products_over_F2=256,values=[1]*4)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    X=[(0,0),(0,1),(1,0),(1,0)]
    Y=[(1,1),(1,0),(0,1),(2,3)]
    C=[[2,-1,0,1],[1,0,3,-2],[-3,1,0,0],[0,2,-1,1]]
    results=dict(signed_matrix=C,
                 signed_tests=[three_slices(X,Y,C,K)[1] for K in (2,7,13,19)],
                 stars=star_comparison(),cube=cube(),imperfect_field=imperfect_field())
    data=json.dumps(results,indent=2,sort_keys=True)+"\n"
    if args.verify:
        check(data==HERE.read_text(encoding="utf8"),"report mismatch")
        print("PASS",HERE.name)
    else:
        HERE.write_text(data,encoding="utf8")
        print(data)


if __name__=="__main__":
    main()
