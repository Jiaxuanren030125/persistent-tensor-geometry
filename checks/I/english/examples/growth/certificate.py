"""Sample and topology checks using exact integer metric and F2 clique matrices.
No imports from other papers are used."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from math import factorial
import json

def windows(block,kind):
    return [] if block[0]==block[1] else [tuple(block)]*kind

def clouds(A,B,P=0):
    # A,B already paired and may have degenerate slots.
    m=len(A)
    n=1+(2*(2*P+1) if P else 9)*m
    W=2+max(v for a,b in A+B for v in (a,b))
    C=10*n*W
    def init():
        return [[0 if i==j else C+W for j in range(n)] for i in range(n)]
    def edge(M,u,v,x=0):
        assert u!=v and M[u][v]==C+W
        M[u][v]=M[v][u]=C+x
    X=init();Y=init()
    perm=list(range(n));lo=1
    for ax,ay in zip(A,B):
        assert 1<=ax[0]<=ax[1]<W and 1<=ay[0]<=ay[1]<W
        if not P:
            z=[0,lo,lo+1,lo+2]
            lo+=3
            for M in (X,Y):
                for i in range(3):edge(M,z[i],z[i+1])
            for i,j in ((0,3),(0,2),(1,3)):
                u,v=z[i],z[j]
                l,r=lo,lo+1;lo+=2
                for M,ho,he in ((X,ax,ay),(Y,ay,ax)):
                    a,b=ho[int(j-i==2)],he[int(j-i==2)]
                    edge(M,u,v,a);edge(M,u,l,b);edge(M,v,r,b);edge(M,l,r,a)
                    edge(M,l,z[i+1]);edge(M,r,z[i+1])
                    if j-i==3:edge(M,r,z[i+2])
        else:
            for i,(a,b) in enumerate((ax,ay)):
                markers=list(range(lo,lo+2*P))
                v=lo+2*P;lo=v+1
                if i==0:
                    for x in markers+[v]:
                        perm[x]=x+2*P+1
                        perm[perm[x]]=x
                for side,M in enumerate((X,Y)):
                    for x in markers:edge(M,0,x);edge(M,v,x,a)
                    edge(M,0,v,b)
                    lists=(markers[:P],markers[P:]) if side==i else (markers,)
                    for L in lists:
                        for x,y in zip(L,L[1:]+L[:1]):edge(M,x,y)
    assert lo==n
    assert all(sorted(X[i])==sorted(Y[i]) for i in range(n))
    assert max(abs(X[i][j]-Y[perm[i]][perm[j]]) for i in range(n) for j in range(n))==max(abs(x-y) for u,v in zip(A,B) for x,y in zip(u,v))
    for M in (X,Y):
        D=(C+W)**2
        assert all(sum(D-v*v for v in row if v)<=D for row in M)
    return X,Y,C,W

def linrank(B):
    e={}
    for x in B:
        while x:
            u=x.bit_length()
            if u in e:x^=e[u]
            else:e[u]=x;break
    return len(e)
def hom(M,t):
    # rank of clique boundary and cycle image propagation.
    verts=range(len(M))
    L=[{(x,):x for x in verts}]
    for d in range(1,4):
        new={}
        for face in L[-1]:
            for i in range(face[-1]+1,len(M)):
                if all(M[i][j]<=t for j in face):new[face+(i,)]=len(new)
        L.append(new)
    R=[0]
    for d in range(1,4):
        R.append(linrank(sum(1<<L[d-1][a] for a in combinations(face,d)) for face in L[d]))
    return tuple(len(L[d])-R[d]-R[d+1] for d in range(3))
def run(P,A,B):
    X,Y,C,W=clouds(A,B,P)
    rows=0
    for t in range(W):
        for M,D in ((X,A),(Y,B)):
            b0,b1,b2=hom(M,C+t)
            assert b0==(1+sum(t<a for a,b in A+B) if P else 1)
            assert b1==sum(a<=t<b for a,b in D)
            assert b2==(b1+sum(a<=t<b for a,b in A+B) if P else 0)
            rows+=1
    return rows

def induced(M,num,root=None):
    # Unordered sampling without replacement, by canonical distance row histograms.
    # Use exact labelled support counts instead via enumerating ordered types with repetition
    # from canonical forms for subsets of size <=6.
    import itertools
    result=Counter()
    for t in combinations(range(len(M)),num):
        if root is not None and root not in t:continue
        # invariant under vertex permutations. Resolve all ties exactly in each row class.
        bysig={}
        for i in t:
            key=(int(i!=root),tuple(sorted(M[i][j] for j in t)))
            bysig.setdefault(key,[]).append(i)
        perms=[list(itertools.permutations(bysig[k])) for k in sorted(bysig)]
        key=min(tuple(M[u][v] for u,v in combinations(sum(g,()),2)) for g in product(*perms))
        result[key]+=1
    return result

def checks():
    topo=0
    for A,B in (([(1,3)],[(2,4)]), ([(1,2)],[(1,3)]), ([(2,2)],[(1,3)]), ([(1,3),(1,5)],[(2,5),(3,3)])):
        for P in (0,4,5,6):topo+=run(P,A,B)
    full=[]
    for A,B in (([(1,3)],[(2,4)]), ([(1,2)],[(1,3)])):
        X,Y,C,W=clouds(A,B,4)
        rv=[]
        for root in (1,None):
            for j in range(1,7):
                if induced(X,j,root)!=induced(Y,j,root):
                    rv.append(j);break
        assert rv==[4,6 if A[0][0]==B[0][0] else 5]
        full.append(rv)
    return dict(F2_betti_checks=topo,sample_differences=full)
if __name__=='__main__':
    print(json.dumps(checks()))
