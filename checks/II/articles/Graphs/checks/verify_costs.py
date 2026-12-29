"""Exact finite checks for the three-slot identity and sparse-cover extraction."""
from itertools import product
from random import Random
from collections import Counter
from json import dumps
rng=Random(5424)
def tree(n):
    E=[[]for _ in range(n)]
    for u in range(1,n):
        v=rng.randrange(u)
        E[u].append(v)
        E[v].append(u)
    d=[]
    for i in range(n):
        L=[i];D=[-1]*n;D[i]=0
        for u in L:
            for v in E[u]:
                if D[v]==-1:D[v]=D[u]+1;L.append(v)
        d.append(D)
    return d
def ineq(n):
    a,b=tree(n),tree(n)
    den=rng.randrange(1,5)
    c=Counter((x,y)for _ in range(den)for x,y in enumerate(rng.sample(range(n),n)))
    P=list(c)
    d={(i,j):a[i[0]][j[0]]-b[i[1]][j[1]]for i,j in product(P,repeat=2)}
    costs={p:sum(c[i]*c[j]*abs(h)**p for (i,j),h in d.items()) for p in (1,2,3)}
    triple={p:0 for p in (1,2,3)}
    for i in P:
        for j in P:
            for k in P:
                e=abs(d[i,j]+d[i,k]-d[j,k])
                mass=c[i]*c[j]*c[k]
                for p in triple:triple[p]+=mass*e**p
    for p in triple:
        assert n*den*costs[p]<=triple[p]<=3**p*n*den*costs[p]
    assert triple[2]==3*n*den*costs[2]-2*sum(c[i]*sum(c[j]*d[i,j] for j in P)**2 for i in P)
def lift(n,P):
    # A cover with a deficit in every Hall extraction would require
    # at least P edges beyond the replicated size nP.
    m=n*P
    S=set(enumerate(rng.choices(range(m),k=m)))
    for j in set(range(m))-{y for x,y in S}:
        S.add((rng.randrange(m),j))
    if len(S)>=m+P:
        S=set(enumerate(rng.sample(range(m),m)))
        for z in range(rng.randrange(P)):S.add((rng.randrange(m),rng.randrange(m)))
    assert m<=len(S)<m+P
    N=[{y//P for x,y in S if x//P==u} for u in range(n)]
    for A in range(1,1<<n):
        assert len(set.union(*(N[i]for i in range(n) if A>>i&1)))>=A.bit_count()
if __name__=='__main__':
    for _ in range(120):ineq(rng.randrange(2,9))
    for _ in range(400):lift(rng.randrange(2,10),rng.randrange(1,10))
    print(dumps({'tensor_mixtures':120,'hall':400},indent=2))
