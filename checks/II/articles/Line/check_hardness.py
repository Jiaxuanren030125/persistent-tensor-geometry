"""Deterministic tests for the defect-sensitive variants of the reductions.

The exact-cover equivalence is proved in the article. These checks exercise
the sparse padding witnesses and numerical Hall margin, independently of the
separate primary list reduction checker. No large graphs are built.
"""
from random import Random
from collections import Counter
from itertools import combinations
import json

def make_groups(k,triples):
    S=65*k;M=13*k;D=len(triples)*S+M+2;K=6*k+1
    X=[];Y=[];permutation=[];blocks=[]
    for j,C in enumerate(triples):
        Y.extend([j*S]*K)
        for v in C:
            for r in [10*k-v,10*k+v]:
                if j<k:
                    permutation.append(len(Y))
                    X.append(-r)
                Y.append(j*S+r)
    Y.extend([len(triples)*S]*K)
    selected=set(permutation)
    permutation.extend([t for t in range(len(Y)) if t not in selected])
    X.extend([D]*(len(Y)-len(X)))
    assert len(X)==len(Y)==len(set(permutation))
    return list(zip(X,[Y[z] for z in permutation])), D,M

def one(rng,k,triples):
    pairs,D,M=make_groups(k,triples)
    N=len(pairs)
    assert all(abs(abs(x-y)-abs(a-b))<=D for (x,a),(y,b) in combinations(set(pairs),2))
    c=N**3 +8*N+1
    B=c*D+2*N
    p1=list(range(N));p2=list(range(N))
    rng.shuffle(p1);rng.shuffle(p2)
    perturbed=[(x*c+a,y*c+b) for (x,y),a,b in zip(pairs,p1,p2)]
    assert len(set(x for x,y in perturbed))==len(set(y for x,y in perturbed))==N
    assert max(abs(x-y) for x,y in perturbed)<=B
    assert min(4*B+4-max(x,y) for x,y in perturbed)>1+B+c
    assert c*(D+1)-2*(N-1)>B+c-4*N
    L=N**3
    P=2*L*D+3*L*M+3*L+4
    assert (2*L*D+L*M+L+3)+(2*L*M+2*L)<P
    assert L*(D+M)+1+P*N==L*(D-M-2)+1+P*N+2*L*M+2*L
    T=L*(D-M-2)
    # Cross-distances to every common added tail point have this signed
    # difference, independent of the added vertex's position down that tail.
    diff=lambda x,y,a,b:L*(M+2)-x+y+a-b
    assert all(abs(diff(x*L,y*L,1,1))<=L*D for x,y in pairs)
    for x in [1,L*(D-M)-1]:
        for y,b in [(0,0),(T,0),(2*L*M,1)]:assert abs(diff(x,y,0,b))<=L*D
    for x in [-L*M,0]:assert abs(diff(x,2*L*M,0,1))<=L*D
    for x in [L*(D-M),L*D]:assert abs(diff(x,4*L*M,0,1))<=L*D
    return N

def main():
    rng=Random(40586);ns=[]
    for k in (1,2,3,4,5):
        triples=list(combinations(range(1,3*k+1),3))
        for _ in range(100):
            U=list(range(1,3*k+1));rng.shuffle(U)
            cover=[tuple(sorted(U[j:j+3])) for j in range(0,len(U),3)]
            rest=[v for v in triples if v not in cover];rng.shuffle(rest)
            ns.append(one(rng,k,cover+rest[:rng.randint(0,min(len(rest),4*k))]))
    return dict(instances=len(ns),min_list_length=min(ns),max_list_length=max(ns),
                checked='yes witness, padding separation, Hall margin and long-tail comparisons')
if __name__=='__main__': print(json.dumps(main(),indent=2))
