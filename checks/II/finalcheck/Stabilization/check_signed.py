"""Finite transport checks of the signed cube multiplier formula in REPORT.md §6."""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
import json,random

def cost(X,Y,d):
    # Common denominator 2(d+1).
    if Y is None:return (X[1]-X[0])**(d+1)
    l=X[1]-X[0];m=Y[1]-Y[0]
    return min(l**(d+1)+m**(d+1),abs(l**(d+1)-m**(d+1))+
               (d+1)*min(l,m)**d*abs(sum(X)-sum(Y)))

def discrepancy(I,J,Z,d):
    pos,neg=[],[]
    for U,sign in ((I,1),(J,-1)):
        for (a,b),w in Z:
            x=max(U[0],a);y=min(U[1],b)
            if x<y:(pos if sign*w>0 else neg).extend([(x,y)]*abs(w))
    @lru_cache(None)
    def visit(i,T):
        if i==len(pos):return sum(cost(q,None,d) for q in T)
        opt=cost(pos[i],None,d)+visit(i+1,T)
        for j,b in enumerate(T):
            opt=min(opt,cost(pos[i],b,d)+visit(i+1,T[:j]+T[j+1:]))
        return opt
    return visit(0,tuple(neg))

def norm(Z,d,pts):
    E=[(-1,pts[0]),*zip(pts,pts[1:]),(pts[-1],pts[-1]+1)]
    candidates=[]
    for i,j in combinations_with_replacement(range(len(E)),2):
        a,b=E[i];c,e=E[j]
        x=2*a+b;y=c+2*e
        if x>=y:continue
        A=B=0;left={};right={}
        for (s,t),w in Z:
            if s*3<x and 3*t>y:A+=w
            elif s*3<x<3*t<y:left[t]=left.get(t,0)+w
            elif x<3*s<y<3*t:right[s]=right.get(s,0)+w
        for r,l in product([a,b],[c,e]):
            if r>=l:continue
            value=Fraction(abs(A))+sum(abs(w)*Fraction(t-r,l-r)**d for t,w in left.items())+sum(
                   abs(w)*Fraction(l-s,l-r)**d for s,w in right.items())
            candidates.append((value,i,j,r,l))
    M,i,j,r,l=max(candidates)
    K=10**8
    x=K*r+(1 if r==E[i][0] else -1)*10**4
    y=K*l+(1 if l==E[j][0] else -1)*10**4
    # A regular common translation of a probe near that extremal corner.
    big=[((a*K,b*K),w) for (a,b),w in Z]
    I=(x,y);J=(x+1,y+1)
    actual=Fraction(discrepancy(I,J,big,d),cost(I,J,d))
    assert 0<=M-actual<Fraction(1,100), (Z,d,M,actual)
    return M,M-actual

def main():
    pts=list(range(4));arr=list(combinations(pts,2))
    probes=list(combinations(range(-2,9),2))
    seed=random.Random(624)
    counts=tests=0;gap=Fraction(0)
    for weights in product([-1,0,1],repeat=len(arr)):
        if not 1<=sum(map(abs,weights))<=3:continue
        Z=[(a,b) for a,b in zip(arr,weights) if b]
        scaled=[((2*a,2*b),w) for (a,b),w in Z]
        for d in (1,2,3,5):
            N,err=norm(Z,d,pts)
            gap=max(gap,err);counts+=1
            for _ in range(48):
                I,J=seed.sample(probes,2)
                obs=discrepancy(I,J,scaled,d)
                assert obs<=cost(I,J,d)*N,(Z,I,J,N,obs)
                tests+=1
    s=dict(classes_including_dimensions=counts,finite_probe_tests=tests,
           maximum_corner_error_below_one_hundredth=str(gap))
    path=Path(__file__).with_name('signed.json')
    if path.exists():assert json.loads(path.read_text(encoding='utf8'))==s
    else:path.write_text(json.dumps(s,indent=2)+'\n',encoding='utf8')
    print(json.dumps(s,indent=2))
if __name__=='__main__':main()
