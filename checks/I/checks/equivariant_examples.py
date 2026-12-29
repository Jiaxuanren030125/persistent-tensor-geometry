"""Enumerate subset births and check equivariant matching for D.8 over a small sample."""
from itertools import combinations
from collections import Counter
from math import comb
from functools import lru_cache
import json


def ensure(cond, *data):
    if not cond:
        raise ValueError(data)


def split(rows, j):
    a=Counter()
    for group in combinations(rows,j):
        x,y=zip(*group)
        a[(max(x),max(y))]+=1
    return a


def cost(A,B):
    out={}
    ys={y for _,y in A}|{y for _,y in B}
    for y in ys:
        a=sorted(x for x,t in A.elements() if y==t)
        b=sorted(x for x,t in B.elements() if y==t)
        ensure(len(a)==len(b))
        out[y]=max((abs(u-v) for u,v in zip(a,b)),default=0)
    return max(out.values(),default=0)


def run():
    out=[]
    for t in range(1,5):
        D=2*t+1
        M=[(2*i,0) for i in range(1,t+1) for _ in range(2)]+[(0,D)]*(2*t)
        N=[(2*i-1,0) for i in range(1,t+1) for _ in range(2)]+[(0,D)]*(2*t-1)+[(D,D)]
        tests=[(split(M,j),split(N,j)) for j in range(1,4*t+1)]
        ds=[cost(*pair) for pair in tests]
        combined=cost(tests[0][0]+tests[1][0],tests[0][1]+tests[1][1])
        ensure(ds[0]==D and combined==1 and max(ds[1:])<=1)
        out.append(dict(k=t,n=4*t,original=D,single_j_distances=ds,mixed_12=combined))
    total=0
    for p in [2,3,5,7,11,13]:
        for r in range(2,501):
            u=r
            while u%p==0:
                u//=p
            ensure(any(comb(r,b)%p for b in range(1,r))==(u!=1),p,r)
            total+=1
    return dict(free_diagrams=out,orbit_checks=total)

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
