"""Finite checks of common-cut interpolation and the weighted filtration, with integer weights.

Run with Python 3.10+. Distances use edge thresholds (twice the radii of REPORT.md).
These checks cover all nonempty subsets on each sampled coupling support, at all
critical density thresholds implicitly by comparing their two maximum thresholds.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random
import json

rng=Random(202612290619)
totals=Counter()


def cut_metric(n):
    weights=[(rng.randint(1,5),rng.randrange(1,2**n-1)) for _ in range(9)]
    return [[F(int(i!=j)+sum(w for w,s in weights if ((s>>i)^(s>>j))&1))
             for i in range(n)] for j in range(n)]


def ball_mass(d,weights,t):
    return [sum(weights[j] for j,dist in enumerate(row) if dist<=t) for row in d]


def diameter(d,S):
    return max(d[i][j] for i in S for j in S)


def check_family():
    for k in range(32):
        n=rng.randrange(2,5)
        m=rng.randrange(2,5)
        pairs={(i,rng.randrange(m)) for i in range(n)}|{(rng.randrange(n),j) for j in range(m)}
        pairs=sorted(pairs)
        w=[rng.randrange(1,6) for p in pairs]
        p=[i for i,j in pairs]
        q=[j for i,j in pairs]
        mu=[sum(z for h,z in enumerate(w) if p[h]==i) for i in range(n)]
        nu=[sum(z for h,z in enumerate(w) if q[h]==j) for j in range(m)]
        X,Y=cut_metric(n),cut_metric(m)
        A=[[X[i][j] for j in p] for i in p]
        B=[[Y[i][j] for j in q] for i in q]
        size=len(w)
        ids=range(size)
        subsets=[tuple(i for i in ids if bits>>i&1) for bits in range(1,2**size)]
        for C in [F(1),F(5,4),F(2),F(7,2)]:
            totals["families"]+=1
            eta=max(max(A[i][j],B[i][j])-C*min(A[i][j],B[i][j]) for i in ids for j in ids)
            D=[[(C*(A[i][j]+B[i][j])+eta*(i!=j))/(C+1) for j in ids] for i in ids]
            for i in ids:
                for j in ids:
                    assert max(A[i][j],B[i][j])<=D[i][j]<=C*min(A[i][j],B[i][j])+eta
                    assert (D[i][j]==0)==(i==j)
                    assert all(D[i][j]<=D[i][h]+D[h][j] for h in ids)
            for Z,H,M,projection in [(A,X,mu,p),(B,Y,nu,q)]:
                diam=[(S,diameter(Z,S),diameter(D,S)) for S in subsets]
                for S,d0,d1 in diam:
                    image=set(projection[i] for i in S)
                    closure=[i for i in ids if projection[i] in image]
                    assert set(S)<=set(closure)
                    assert diameter(Z,closure)==d0==diameter(H,image)
                    assert sum(w[i] for i in S)<=sum(w[i] for i in closure)==sum(M[j] for j in image)
                    totals["projection_tests"]+=1
                for t in set(v for r in Z+D for v in r):
                    a=ball_mass(Z,w,t)
                    b=ball_mass(D,w,t)
                    c=ball_mass(D,w,C*t+eta)
                    h=ball_mass(H,M,t)
                    assert all(a[i]==h[projection[i]] and b[i]<=a[i]<=c[i] for i in ids)
                    for S,d0,d1 in diam:
                        if d0<=t:
                            assert d1<=C*t+eta
                            assert min(a[i] for i in S)<=min(c[i] for i in S)
                        if d1<=t:
                            assert d0<=t
                            assert min(b[i] for i in S)<=min(a[i] for i in S)
                        totals["filtration_tests"]+=1


def check_markers():
    # The four endpoint colour classes in Sec. 5.2 give exact limiting averages.
    for C in [F(6,5),F(8,5),F(2),F(5),F(49,7),F(40)]:
        eps=F(1,100*C.numerator**2)
        U=[(0,0),(1,1)]
        V=[(0,1),(1,0)]
        def cuts(d1,d2):
            return C+eps+(C-1)*eps*d1,C+(C+1)*eps*d2
        positives=[cuts(b,b) for b in [0,1]]
        negatives=[cuts(b,1-b) for b in [0,1]]
        assert all(abs(a-b)==eps for a,b in positives)
        assert all(abs(a-b)==C*eps for a,b in negatives)
        assert sum(max(p) for p in positives)-sum(min(q) for q in negatives)==(C+1)*eps
        rho=1/(3*C)
        eta=(C+1)*eps/2
        assert eta<rho and C*rho+eta<1
        totals["two_embedding_tests"]+=1
        for n in range(1,15):
            for i in range(n+1):
                for j in range(n+1):
                    assert n*(i+j)-2*i*j-i*(n-i)-j*(n-j)==(i-j)**2
                    totals["cut_imbalance_identities"]+=1


def check_nine_points():
    pts=list(range(9))
    P,Q=pts[:5],pts[5:]
    cuts=[set((i,j)) for i in P for j in Q]
    def delta(T,i,j):
        return int((i in T)!=(j in T))
    for i,j in combinations(pts,2):
        a=sum(delta(T,i,j) for T in cuts)
        b=F(11,10)*a+F(1,10)*sum(delta({u},i,j) for u in P)
        expected=(8,9) if i in P and j in P else (10,11) if i in Q and j in Q else (7,F(39,5))
        assert (a,b)==expected
        totals["nine_point_pairs"]+=1
    for bits in range(512):
        T={i for i in pts if bits>>i&1}
        h=sum(1 if i in P else -1 for i in T)
        score=sum((1 if (i in P)==(j in P) else -1)*delta(T,i,j) for i,j in combinations(pts,2))
        assert score==h*(1-h)<=0
        totals["nine_point_cuts"]+=1


def check_composition():
    for c0 in range(1,6):
        for d0 in range(1,6):
            c,d=F(c0),F(d0)
            if c*d==1:
                continue
            for a in range(1,20):
                for b in range(1,20):
                    for lam in range(1,4):
                        if a>c*b+lam*(c-1) or b>d*a+lam*(d-1):
                            continue
                        f=(d*(c-1)*a+c*(d-1)*b+lam*(c-1)*(d-1))/(c*d-1)
                        assert max(a,b)<=f<=min(c*b+lam*(c-1),d*a+lam*(d-1))
                        totals["composition_inequalities"]+=1

if __name__=="__main__":
    check_family()
    check_markers()
    check_nine_points()
    check_composition()
    print(json.dumps(dict(totals),indent=2,sort_keys=True))
