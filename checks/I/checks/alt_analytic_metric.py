"""Finite independent checks for the construction in ALT-analytic.md, section 11.

Python 3.10+, standard library. Use --verify to compare the saved certificate.
No full high-dimensional Whitehead-space triangulation is attempted here.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import json


def verify(condition, message):
    if not condition:
        raise ArithmeticError(message)


def gap(m):
    """Exact F without the common M(1,2,3). F_pad is strictly between 1 and 6."""
    t = 20*m
    g = t**6
    f = [0,0]
    degree = 0
    for labels, coeff in [((0,1,2),g*(g-1)), ((0,1,3),-g), ((0,2,3),1)]:
        a,b,c = [g**e for e in labels]
        degree += abs(coeff)*(a*b+b*c+c*a)
        for p in permutations(labels):
            sign = (-1)**sum(u>v for u,v in combinations(p,2))
            s = sign*coeff
            f[int(s<0)] += abs(s)*t**sum(a*b for a,b in zip(p,(3,4,5)))
    x,y,z = t**3,t**4,t**5
    verify(g*(f[0]-f[1]) == -(y-x)*(z-x)*(z-y)*(x-g)*(y-g)*(z-g), "factorization")
    verify(2*f[0]>=t**26 and f[1]+6<=10*t**25 and f[0]>=m*(f[1]+6), "amplification")
    return {"m":m, "g":g, "unpadded_dimension":degree,
            "Fplus_without_pad":f[0], "Fminus_without_pad":f[1]}


def all_schedules(d):
    n = len(d)
    D = max(map(max,d))
    verify(n>=2 and all(d[i][i]==0 for i in range(n)), "diagonal")
    verify(all(d[i][j]==d[j][i]>0 for i,j in combinations(range(n),2)), "metric")
    verify(all(d[i][k]<=d[i][j]+d[j][k] for i,j,k in product(range(n),repeat=3)), "triangle")
    h = []
    for x in range(n):
        row=[]
        for i in range(n):
            rest=sorted(D+d[v][i] for v in range(n) if v!=x)
            row.append([D+d[x][i]]+rest)
        h.append(row)
    return h


def test_schedule(d):
    n = len(d)
    h = all_schedules(d)
    D = max(map(max,d))
    g = gap(n)
    comparisons=0
    for x,y in permutations(range(n),2):
        dist = d[x][y]
        # This includes possible ties in the original metric.
        for i in range(n):
            verify(sorted(h[x][i])==sorted(h[y][i]), "death multiset")
            diff=max(abs(s-t) for s,t in zip(h[x][i],h[y][i]))
            verify(diff==abs(d[x][i]-d[y][i])<=dist, "sorted deletion bound")
        verify(max(abs(a-b) for i in range(n) for a,b in zip(h[x][i],h[y][i]))==dist,
               "infinity norm")
        # Use the x-coordinate. All changes take place at one of these thresholds.
        i=x
        events=sorted({0,dist}|{v-D for v in h[y][i] if v-D<=dist})
        for delta in events[:-1]:
            verify(0<=delta<dist<=D, "erosion offset")
            verify(D-delta>=0 and D+delta<3*D and 3*D+delta<4*D, "chamber bounds")
            verify(h[x][i][0]<=D and h[y][i][0]>D+delta, "distinguished death")
            neg_early=sum(v>D for v in h[x][i][1:])
            neg_late=sum(v>D+delta for v in h[y][i][1:])
            late=g["Fplus_without_pad"]+neg_late*g["Fminus_without_pad"]
            early=neg_early*(g["Fminus_without_pad"]+6)
            verify(late>early, "one-sided erosion witness")
            comparisons+=1
    return {"distance_matrix":d, "schedules":h, "ordered_pairs":n*(n-1),
            "constant_survival_intervals":comparisons, "amplification":g}


def solve_posdef(B,b):
    """Exact symmetric elimination; the pivots also certify positive definiteness."""
    n=len(b)
    A=[[Q(x) for x in row]+[Q(rhs)] for row,rhs in zip(B,b)]
    for i in range(n):
        p=A[i][i]
        verify(p>0,"nonpositive Gram pivot")
        for j in range(i+1,n):
            c=A[j][i]/p
            for k in range(i,n+1):
                A[j][k]-=c*A[i][k]
    out=[Q(0)]*n
    for i in range(n-1,-1,-1):
        out[i]=(A[i][n]-sum(A[i][j]*out[j] for j in range(i+1,n)))/A[i][i]
    verify(all(sum(a*x for a,x in zip(row,out))==y for row,y in zip(B,b)), "wrong solve")
    return out


def check_face_model():
    """A small separate test of equations (14)-(15), not the separation gadget."""
    d=[[0,1,2,4],[1,0,1,3],[2,1,0,2],[4,3,2,0]]
    n=len(d)
    D=max(map(max,d))
    # Base triangle boundary with n extra 2-simplices sharing the edge {0,1}.
    # Their new faces have birth grades (death_j,3D) in this miniature test.
    core=[(0,),(1,),(2,),(0,1),(1,2),(0,2)]
    owner={tuple(t):None for t in core}
    for j in range(n):
        for t in ((),(0,),(1,),(0,1)):
            owner[t+(3+j,)]=j
    faces=list(owner)
    N=len(faces)
    M=5*n*D
    R=4*N*M
    H=R+M
    b=[0 if owner[u] is None else 3*D for u in faces]
    h=all_schedules(d)
    a=[[0 if owner[u] is None else h[x][0][owner[u]] for u in faces] for x in range(n)]
    verify(all(Counter(zip(v,b))==Counter(zip(a[0],b)) for v in a), "grade counts")
    def comparable(i,j):
        return set(faces[i])<set(faces[j]) or set(faces[j])<set(faces[i])
    dist=[[0 if i==j else (R+max(b[i],b[j]) if comparable(i,j) else H)
           for j in range(N)] for i in range(N)]
    # Alternative Gram matrix, origin at point 0. No square roots are needed.
    gram=[[Q(dist[0][i]**2+dist[0][j]**2-dist[i][j]**2,2)
           for j in range(1,N)] for i in range(1,N)]
    norms=[]
    tests=0
    for row in a:
        rhs=[v-row[0] for v in row[1:]]
        weights=solve_posdef(gram,rhs)
        norm=sum(q*w for q,w in zip(rhs,weights))
        verify(0<=norm<=Q(2,8*N-1)<Q(3,4), "projection norm")
        norms.append(str(norm))
        for s,r in product(sorted(set(row)),[0,R-1,R,R+3*D-1,R+3*D,H-1,H]):
            visible={j for j in range(N) if row[j]<=s}
            active={0}|{j for j in visible if b[j]<=r-R}
            edges={p for p in combinations(sorted(visible),2) if dist[p[0]][p[1]]<=r}
            predicted={p for p in combinations(sorted(active),2) if comparable(*p)}
            if r>=H:
                predicted=set(combinations(sorted(visible),2))
            verify(edges==predicted,"flag complex mismatch")
            component={0}
            for _ in range(N):
                component |= {v for e in edges if component.intersection(e) for v in e}
            verify(component==(active if r<H else visible), "incorrect component")
            tests+=1
    return dict(description="toy face poset only", N=N,R=R,H=H,checked_states=tests,
                heights=a, exact_squared_slope_norm=norms)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    opt=cli.add_mutually_exclusive_group()
    opt.add_argument("--write",action="store_true")
    opt.add_argument("--verify",action="store_true")
    args=cli.parse_args()
    sets=[[(0,),(2,)],[(0,),(1,),(2,),(4,)],
          [(0,0),(2,0),(3,4),(7,1),(2,3)],
          [(i%3,i//3) for i in range(9)]]
    cases=[]
    for pts in sets:
        d=[[sum(abs(a-b) for a,b in zip(u,v)) for v in pts] for u in pts]
        cases.append(test_schedule(d))
    result=dict(scope="finite checks of the metric and Euclidean realization lemmas",
                cases=cases, independent_geometry_test=check_face_model())
    cert=Path(__file__).with_suffix(".json")
    txt=json.dumps(result,sort_keys=True,indent=2)+"\n"
    if args.write:
        cert.write_text(txt,encoding="utf-8",newline="\n")
    if args.verify:
        verify(cert.read_text(encoding="utf-8")==txt,"certificate mismatch")
    if args.verify or args.write:
        print("PASS",cert.name,sum(c["ordered_pairs"] for c in cases),"ordered pairs,",
              result["independent_geometry_test"]["checked_states"],"toy geometric states")
    else:
        print(txt,end="")


if __name__=="__main__":
    main()
