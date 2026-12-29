"""Finite exact stress test of Appendix C, without relying on float arithmetic, Python >= 3.10."""
from itertools import combinations
from random import Random
from fractions import Fraction as F
from json import dumps
from collections import Counter

def require(value,*evidence):
    if not value:
        raise ArithmeticError(evidence)

def minimum_tree(n,wt):
    # Kruskal. Every weight is the value of a fixed affine line at the given regular time.
    U=list(range(n));D=[]
    for e in sorted(wt,key=lambda e:(wt[e],e)):
        i,j=e;a,b=U[i],U[j]
        if a!=b:
            D.append(e)
            U=[a if k==b else k for k in U]
    require(len(D)==n-1)
    return D

def path_owners(n,wt):
    # For each pair return the heaviest edge on its unique tree path.
    U=list(range(n));f={}
    for e in sorted(wt,key=lambda e:(wt[e],e)):
        i,j=e;a,b=U[i],U[j]
        if a!=b:
            for u,v in combinations(range(n),2):
                if {U[u],U[v]}=={a,b}:
                    f[u,v]=e
            U=[a if k==b else k for k in U]
    require(len(f)==n*(n-1)//2)
    return f

def one(n,rng):
    edges=list(combinations(range(n),2))
    W={e:(rng.randint(1,9),rng.randint(1,9)) for e in edges}
    slope={e:y-x for e,(x,y) in W.items()}
    def wt(t):
        return {e:F(x)+slope[e]*t for e,(x,y) in W.items()}
    knots={F(0),F(1)}
    for e,f in combinations(edges,2):
        if slope[e]!=slope[f]:
            z=F(W[f][0]-W[e][0],slope[e]-slope[f])
            if 0<z<1:
                knots.add(z)
    t=sorted(knots)
    owner=[];D=[];E=[]
    for u,v in zip(t,t[1:]):
        g=wt((u+v)/2)
        src=path_owners(n,g)
        owner.append(src)
        h={e:g[src[e]] for e in edges}
        tree=minimum_tree(n,h)
        D.append(tree)
        # Velocity profile on the regular window, by a second realization of the same ultrametric.
        require(sorted(slope[src[e]] for e in tree)==sorted(slope[e] for e in minimum_tree(n,g)))
        E.append({e:slope[src[e]] for e in edges})
    record=Counter()
    for _ in range(8):
        a,b=sorted(rng.sample(range(len(t)),2))
        c=rng.randrange(a,b)
        eta=max(max(r[e]for r in E[a:b])-min(r[e]for r in E[a:b])for e in edges)
        l=t[b]-t[a]
        D0=D[c]
        first=[]
        for ix in (a,b):
            z=wt(t[ix])
            r=ix if ix==a else ix-1
            h={e:z[owner[r][e]]for e in edges}
            first.append(h)
            A=path_owners(n,{e:h[e]for e in D0})
            err=max(h[A[e]]-h[e] for e in edges)
            require(all(h[e]<=h[A[e]] for e in edges),h,A)
            require(err<=2*eta*l,err,eta,l,D0)
            record['endpoint_estimates']+=1
            if err>0:record['nonzero_endpoint_error']+=1
        for e in D0:
            require(abs(first[1][e]-first[0][e]-E[c][e]*l)<=eta*l)
            record['edge_velocity_bounds']+=1
        if eta==0:
            record['zero_oscillation_intervals']+=1
    record['intervals']=8
    record['labelled_paths']=1
    return record

if __name__=='__main__':
    rng=Random(1338)
    result=Counter()
    for n in range(3,9):
        for _ in range(35):
            result.update(one(n,rng))
    print(dumps(dict(result),indent=2))
