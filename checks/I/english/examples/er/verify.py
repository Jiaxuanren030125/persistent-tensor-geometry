"""Cross-check revised low-cardinality examples. Standard library."""
from fractions import Fraction as Q
from math import inf
from itertools import product, permutations, combinations
from pathlib import Path
import json
def labels(p,h,rsq,s):
    idx=[i for i in range(len(h)) if h[i]<=s]
    sets={a:{a} for a in idx}
    for i,j in combinations(idx,2):
        if sum((x-y)**2 for x,y in zip(p[i],p[j])) <=rsq:
            D=sets[i]|sets[j]
            for t in D:sets[t]=D
    return {i:min(sets[i],key=lambda a:h[a]) for i in idx}
def distance_sq(p):return sorted(set(sum((x-y)**2 for x,y in zip(a,b)) for a,b in combinations(p,2)))
def sig(p,h):
    return [[list(labels(p,h,r,s).values()) for r in [0]+distance_sq(p)] for s in sorted(h)]
def match(s,t):
    for a,b in zip(s,t):
        for u,v in zip(a,b):assert set(u)==set(v)
def planar():
    P=[(-100,0),(100,0),(-20,-80),(-4,1)];Q=P[:3]+[(4,-1)];h=(0,1,2,20)
    assert distance_sq(P)==distance_sq(Q)==[6817,9217,10817,12800,20800,40000]
    match(sig(P,h),sig(Q,h))
    assert labels(P,h,12800,2)==labels(Q,h,12800,2)=={0:0,1:1,2:0}
    assert labels(P,h,9217,20)=={0:0,1:1,2:0,3:0}
    assert labels(Q,h,9217,20)=={0:0,1:1,2:1,3:1}
    assert 96**2<9217<97**2 and 104**2<10817<105**2 and 113**2<12800<114**2
    assert 97+16<=113 and (114+8)**2<20800
    return 28
def line():
    P=[(a,) for a in (0,25,15,5,10)]
    Q=[(a,) for a in (0,25,10,15,5)];h=(0,1,2,3,4)
    match(sig(P,h),sig(Q,h));tests=0
    for X,Y in [(P,Q),(Q,P)]:
        for i in range(5):
            for r in (0,5,10,15,20,25):
                x=labels(X,h,r*r,i)
                y=labels(Y,h,r*r,i+1)
                for a,b in combinations(x,2):
                    if x[a]==x[b]: assert y[a]==y[b]
                    tests+=1
    assert labels(P,h,100,2)=={0:0,1:1,2:1}
    assert labels(Q,h,100,2)=={0:0,1:1,2:0}
    assert labels(P,h,25,4)==labels(Q,h,25,4)=={0:0,1:1,2:0,3:0,4:0}
    return tests
def upper():
    ans=[]
    for eta in [Q(1,5),Q(1,100),Q(1,10**6)]:
        X=[(0,[]),(3,[(4,3)]),(1,[(9,1),(5,3)]),(1+eta,[(7,1+eta)])]
        Y=[(0,[]),(3,[(4,3)]),(1+eta,[(7,1+eta),(5,3)]),(1,[(16,1),(9,1+eta),(7,3)])]
        def trivial(I):return min([max(Q(r)/2,Q(s-I[0])/2) for r,s in I[1]],default=inf)
        def dom(I,J):
            return max([min([max(Q(a-r),Q(b-s),0) for a,b in J[1]],default=inf) for r,s in I[1]],default=0)
        def cost(I,J):
            return min(max(trivial(I),trivial(J)),max(abs(I[0]-J[0]),dom(I,J),dom(J,I)))
        opt=min(max(cost(i,j) for i,j in zip(X,L))for L in permutations(Y))
        assert opt==2-eta
        ans.append((str(eta),str(opt)))
    return ans
if __name__=='__main__':
    out={'planar_cells':planar(),'line_comparisons':line(),'collinear_exact_distances':upper()}
    print(json.dumps(out))
