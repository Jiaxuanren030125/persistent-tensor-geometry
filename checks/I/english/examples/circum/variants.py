from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import json
from pathlib import Path

def sq(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))
def srad(a,b,u):
    det=4*a*b-(a+b-u)**2
    assert det>0
    return F(a*b*u,det)
def vec(n,d,k,j,B):
    assert n==d+1
    x=[[F(0)]*d for _ in range(n)]
    w=d-2*k
    for i in range(w):x[i+1][i]=F(1)
    for i,t in enumerate(B):
        C=w+1+2*i;X=C+1
        x[C][0],x[X][0]=(F(0),F(0)) if i<j else (F(1),F(-1))
        x[C][w+2*i]=F(2)
        x[X][w+2*i]=F(4,5) if t else F(0)
        x[X][w+2*i+1]=F(3,5) if t else F(1)
        assert x[X][w+2*i+1]!=0 and x[C][w+2*i]!=0
    return x
def test(k,j,nanchors):
    n=2*k+nanchors;d=n-1;Z=vec(n,d,k,j,[0]*k)
    T=[(i,i+1) for i in range(nanchors,n,2)]
    P=[(i,h) for i,h in combinations(range(n),2) if (i,h) not in T]
    z=[sq(Z[i],Z[h])for i,h in P]
    r=[srad(sq(Z[0],Z[i]),sq(Z[0],Z[h]),sq(Z[i],Z[h])) for i,h in T]
    tables=set()
    for seq in product([0,1],repeat=j):
        V=vec(n,d,k,j,list(seq)+[0]*(k-j))
        assert z==[sq(V[i],V[h]) for i,h in P]
        assert r==[srad(sq(V[0],V[i]),sq(V[0],V[h]),sq(V[i],V[h])) for i,h in T]
        tables.add(tuple(sq(V[i],V[h]) for i,h in T))
    assert len(tables)==2**j
    for i,h in T[j:]:
        a,b,c=sq(Z[0],Z[i]),sq(Z[0],Z[h]),sq(Z[i],Z[h])
        assert (a-b)**2/c==1<5
    return len(tables)
def main():
    counts={s:{k:[test(k,j,s)for j in range(k+1)]for k in range(1,7)}for s in (2,4)}
    print(counts)
    print('actual table checks',sum(sum(v) for g in counts.values() for v in g.values()))
    Path(__file__).with_suffix('.json').write_text(json.dumps(counts,indent=2))
if __name__=='__main__':main()
