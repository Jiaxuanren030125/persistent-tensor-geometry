"""Exact finite stress checks for the stabilization report. Python 3.10+, standard library."""
from itertools import combinations_with_replacement, product
from fractions import Fraction as Fr
from heapq import heappush,heappop
from pathlib import Path
from math import comb
import json

def act(bar,p):
    return bar[0]<=p<bar[1]

def all_maps(A,B,h):
    support=[(i,j) for i,(a,b) in enumerate(A) for j,(c,d) in enumerate(B)
             if c<=a+h<d<=b+h]
    for chosen in range(1<<len(support)):
        F=[0]*len(A)
        for b,(i,j) in enumerate(support):
            if chosen>>b&1:
                F[i]|=1<<j
        yield tuple(F)

def mask(A,p):
    return sum(1<<i for i,a in enumerate(A) if act(a,p))

def apply(F,x):
    s=0
    while x:
        bit=x&-x;x^=bit;s^=F[bit.bit_length()-1]
    return s

def back(A,B,F,G,h):
    for p in range(0,16,4):
        for i,a in enumerate(A):
            if act(a,p) and (apply(G,F[i]&mask(B,p+h))&mask(A,p+2*h))!=((1<<i) if act(a,p+2*h) else 0):
                return False
    return True

def matrix(A,B,F,G,h,t,p):
    a=p-t;b=p-h+t;c=p+t;d=p+h-t;n=len(A)
    return (tuple(((1<<i)&mask(A,c)) | ((F[i]&mask(B,d))<<n)
                   if act(interval,a) else 0 for i,interval in enumerate(A))+
            tuple(((1<<j)&mask(B,d))<<n | (G[j]&mask(A,c))
                   if act(interval,b) else 0 for j,interval in enumerate(B)))

def rank(F):
    basis={}
    for x in F:
        while x:
            b=x&-x
            if b not in basis:basis[b]=x;break
            x^=basis[b]
    return len(basis)

def sample_interpolation():
    I=[(4*a,4*b) for b in range(1,5) for a in range(b)]
    bars=[x for n in range(3) for x in combinations_with_replacement(I,n)]
    h=4; checked=admissible=products=nontrivial=strict=0
    for A,B in combinations_with_replacement(bars,2):
        for F,G in product(all_maps(A,B,h),all_maps(B,A,h)):
            checked+=1
            if not (back(A,B,F,G,h) and back(B,A,G,F,h)):continue
            admissible+=1
            mass=[]
            for t in range(h+1):
                mt=0
                for p in range(-h,16+2*h):
                    T=matrix(A,B,F,G,h,t,p)
                    U=matrix(A,B,F,G,h,h-t,p-h)
                    # Over F_2 the diagonal sign matrix is the identity.
                    assert all(apply(T,v)==0 for v in U)
                    rt=rank(T);ru=rank(U)
                    ambient=mask(A,p-t).bit_count()+mask(B,p-h+t).bit_count()
                    assert rt+ru<=ambient
                    nontrivial+=int(rt>0 and ru>0)
                    mt+=rt;products+=1
                mass.append(mt)
            assert mass[0]==sum(b-a for a,b in A) and mass[h]==sum(b-a for a,b in B)
            assert all(2*mass[j]<=mass[j-1]+mass[j+1] for j in range(1,h))
            strict+=int(2*mass[h//2]<mass[0]+mass[h])
    return dict(barcodes=len(bars),matrix_pairs=checked,interleavings=admissible,products=products,
                both_images_nonzero=nontrivial,midpoint_strict=strict)

def del_cost(r,h,d):
    return sum((2*i)**d for i in range(r-h,0,-h))

def pair(r,s,x,h,d):
    L=max(1,(x+abs(r-s)+h-1)//h)
    deletion=del_cost(r,h,d)+del_cost(s,h,d)
    def Q(l):
        if l*h>=r+s:return deletion
        return sum(max(r+s+x-l*h,2*(r-i*h),2*(s-(l-i)*h))**d for i in range(1,l))
    p=min(deletion,Q(L),Q(L+1))
    if d==1:assert p==min(deletion,Q(L))
    assert p==min([deletion]+[Q(j) for j in range(L,(r+s+h-1)//h)])
    return p

def graph_cost(R,X,h,d):
    # Scale all geometric coordinates by two. Costs are (2*radius)^d.
    # Include one collapsed diagonal node (−1,0).
    states=[(x,r) for x in range(2*X+1) for r in range(1,2*R+1)]+[(-1,0)]
    graph={v:[] for v in states}
    for i,(x,r) in enumerate(states):
        for y,s in states[:i]:
            if (abs(x-y) if r and s else 0)+abs(r-s)<=2*h:
                graph[x,r].append(((y,s),s**d))
                graph[y,s].append(((x,r),r**d))
    comparisons=0
    for r in range(1,R+1):
        source=(0,2*r)
        heap=[(0,source)];dist={source:0}
        while heap:
            v,u=heappop(heap)
            if v!=dist[u]:continue
            for w,c in graph[u]:
                if w not in dist or dist[w]>v+c:
                    dist[w]=v+c;heappush(heap,(v+c,w))
        assert dist[-1,0]==del_cost(r,h,d)
        for s in range(1,R+1):
            for x in range(X+1):
                a=pair(r,s,x,h,d)
                b=0 if x==0 and r==s else dist[2*x,2*s]-(2*s)**d
                assert a==b,(r,s,x,h,d,a,b)
                # Compare finite prediction to exact weighted path integral.
                cost=Fr(2**d,d+1)
                rho=min(cost*(r**(d+1)+s**(d+1)),
                    cost*abs(r**(d+1)-s**(d+1))+(2*min(r,s))**d*x)
                assert h*a<=rho<=h*(a+Fr((2*r)**d+(2*s)**d,2))
                comparisons+=1
    return comparisons

def check_parity():
    assert pair(81,81,38,37,2)==15842
    # Independent exhaustive search of feasible one-/two-intermediate
    # radii and available horizontal capacity. Values in half units.
    costs=[]
    for k in (1,2):
        m=10**20
        for mid in product(range(1,163),repeat=k):
            radii=(162,)+mid+(162,)
            steps=[abs(u-v) for u,v in zip(radii,radii[1:])]
            if max(steps)<=74 and sum(74-e for e in steps)>=76:
                m=min(m,sum(x*x for x in mid))
        costs.append(m)
    costs.append(del_cost(81,37,2)*2)
    assert costs==[15876,15842,15880]
    return costs

def main():
    out=dict(interpolation=sample_interpolation(),finite_cube_cases=sum(graph_cost(9,10,h,d)
                 for h in (1,2,3,4,5) for d in (1,2,3,5,10)),parity_counterexample=check_parity())
    target=Path(__file__).with_name('checks.json')
    report=json.dumps(out,indent=2,sort_keys=True)
    if target.exists():assert json.loads(target.read_text(encoding='utf8'))==out
    else:target.write_text(report+'\n',encoding='utf8')
    print(report)
if __name__=='__main__':main()
