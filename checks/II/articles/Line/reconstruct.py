"""Reconstruct a rational line metric from lists of ordinary H0 Rips deaths.

Each pair record is its one finite death, each triple record is an unordered
pair of finite deaths. Inputs are promised to come from a finite set of
distinct rational points, with all subsets counted including multiplicity.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from exact_line import exact

def square(P):
    A=Counter()
    for a,c in P.items():
        for b,d in P.items():A[a+b]+=c*d
    return A

def from_pairs_and_diameter_triples(pair_deaths,triple_deaths):
    data=[2*Q(v) for v in pair_deaths]
    if not data:return [Q(0)]
    n=(1+isqrt(1+8*len(data)))//2
    assert n*(n-1)==2*len(data)
    L=max(data)
    S=Counter({Q(0):2,L:2});P=Counter({L:n})
    for v in data:
        P[L-v]+=1;P[L+v]+=1
    for x,y in triple_deaths:
        a,b=2*Q(x),2*Q(y)
        assert a+b==L
        S[a]+=1;S[b]+=1
    W=square(S)
    for t,c in P.items():W[t]-=4*c
    H=Counter()
    for j in range(2*n+1):
        H2=square(H)
        exp=max((z for z in W.keys()|H2.keys() if W[z]!=H2[z]),default=None)
        if exp is None:break
        if j==0:
            assert W[exp]==1
            H[exp/2]=1
        else:
            a=max(H)
            assert abs(W[exp]-H2[exp])==2
            H[exp-a]=(W[exp]-H2[exp])//2
    else:raise ValueError('invalid deck')
    roots=[[x for x in sorted(S) if S[x]+z*H[x]==2] for z in [1,-1]]
    assert all(len(B)==n for B in roots)
    return min(roots)

def from_triples(triple_deaths):
    counts=Counter()
    T=list(triple_deaths)
    if not T:raise ValueError('at least three points required')
    n=3
    while n*(n-1)*(n-2)<6*len(T):n+=1
    assert n*(n-1)*(n-2)==6*len(T)
    for a,b in T:counts.update([Q(a),Q(b),Q(a)+Q(b)])
    assert all(j%(n-2)==0 for j in counts.values())
    return from_pairs_and_diameter_triples(
        (v for v in counts for _ in range(counts[v]//(n-2))),
        ((a,b) for a,b in T if Q(a)+Q(b)==max(counts)))

def deck(A):
    return [tuple(sorted((Q(b-a)/2,Q(c-b)/2))) for a,b,c in combinations(sorted(A),3)]

if __name__=='__main__':
    import json
    cnt=0
    for n in range(3,9):
        for B in combinations(range(1,11),n-1):
            X=[0,*B];T=deck(X);R=from_triples(T)
            assert R==min(X,[X[-1]-x for x in reversed(X)])
            cnt+=1
    A={0,1,3};B={0,10,25}
    X={a+b for a in A for b in B};Y={25+a-b for a in A for b in B}
    assert sorted(abs(x-y) for x,y in combinations(X,2))==sorted(abs(x-y) for x,y in combinations(Y,2))
    assert Counter(deck(X))!=Counter(deck(Y))
    assert exact(from_triples(deck(X)),from_triples(deck(Y)))[0]==Q(1,2)
    print(json.dumps(dict(examples=cnt,homometric_GH="1/2",triples_distinguish=True),indent=2))
