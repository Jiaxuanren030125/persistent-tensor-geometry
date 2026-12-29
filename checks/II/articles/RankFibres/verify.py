"""Deterministic finite regression tests for RankFibres.tex. Python 3.11+, standard library.

No step here verifies the universal statements. These checks instantiate the
new three-parameter comparison chain, evaluate its short steps on triples,
test the long-delay naturality obstruction by solving linear equations, and
compare generalized ranks on arbitrary finite subposets by linear algebra.
"""
from itertools import product, combinations
from math import ceil
from random import Random
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
rng=Random(20261229)
counts=Counter()

def rank(rows,k):
    """Sparse finite-field elimination."""
    pivots={}
    for row in rows:
        if isinstance(row,dict):
            v={j:x%k for j,x in row.items() if x%k}
        else:
            v={j:x%k for j,x in enumerate(row) if x%k}
        while v:
            j=min(v)
            if j not in pivots:
                t=pow(v[j],-1,k)
                pivots[j]={i:x*t%k for i,x in v.items()}
                break
            t=v[j]
            for i,x in pivots[j].items():
                y=(v.get(i,0)-t*x)%k
                if y: v[i]=y
                else: v.pop(i,None)
    return len(pivots)

def unit(a,b,x=1):
    """a by b rectangular identity."""
    return tuple(tuple(x if j==i else 0 for j in range(b)) for i in range(a))

def mul(A,B,k):
    return tuple(tuple(sum(x*y for x,y in zip(row,col))%k for col in zip(*B))
                 for row in A)

def compose(A,B,m,n,k):
    """Outer dimensions m,n supplied to handle maps factoring through zero."""
    if not B: return unit(m,n,0)
    return mul(A,B,k)

def up(p,s=1):
    return tuple(z+s for z in p)

def le(p,q):
    return all(a<=b for a,b in zip(p,q))

def join(p,q):
    return tuple(max(u,v) for u,v in zip(p,q))

class Module:
    def __init__(self,r,k,T,w):
        self.r=r
        self.k=k
        self.T=tuple(T)
        self.w=tuple(tuple(v) for v in w)
        self.b=len(w)
        s=20*r*(self.b+2)
        self.anchors=[(s,0,0),(0,s,0),(0,0,s)]+[
            (s//2,10*r*j,10*r*(self.b+1-j)) for j in range(1,self.b+1)]
        self.cache={}
    def grade(self,p):
        if p in self.cache: return self.cache[p]
        labels=tuple(i for i,v in enumerate(self.anchors) if le(v,p))
        if len(labels)==1:
            i=labels[0]
            if i<2:
                n=min(self.r,1+min(z-x for z,x in zip(p,self.anchors[i])))
            elif i==2: n=self.r
            else: n=1
        elif labels==(0,1):
            n=max(0,min(self.r,2*self.r-1-p[2]))
        elif labels==(0,2) or labels==(1,2) or (len(labels)==2 and labels[0]==0):
            n=self.r
        else:
            n=0
        self.cache[p]=labels,n
        return labels,n
    def dim(self,p):
        return self.grade(p)[1]
    def arr(self,p,q):
        assert le(p,q)
        A,n=self.grade(p)
        B,m=self.grade(q)
        if not m or not n: return unit(m,n,0)
        if A==(0,) and B==(0,1):
            return tuple(tuple(self.T[j] if j==i else 0 for j in range(n))
                         for i in range(m))
        if len(A)==1 and A[0]>=3 and len(B)==2:
            assert B==(0,A[0])
            return tuple((v,) for v in self.w[A[0]-3])
        return unit(m,n)
    def diagram(self):
        S=list(self.anchors)
        S.extend(join(self.anchors[i],self.anchors[j])
                 for i,j in combinations(range(len(self.anchors)),2))
        seen=set()
        out=[]
        for p in S:
            for dx in range(0,2*self.r+1):
                q=up(p,dx)
                if q not in seen and self.dim(q):
                    out.append(q)
                    seen.add(q)
        return out

def swapour(X,i):
    T=list(X.T)
    ws=[list(v) for v in X.w]
    T[i],T[i+1]=T[i+1],T[i]
    for v in ws: v[i],v[i+1]=v[i+1],v[i]
    return Module(X.r,X.k,T,ws)

def cross(X,Y,p,j):
    """Component at p of the proposed unit interleaving, j the swap index or None."""
    a,n=X.grade(p)
    b,m=Y.grade(up(p))
    if j is None or (len(a)==1 and a[0]>=3):
        return Y.arr(p,up(p))
    if not n or not m:return unit(m,n,0)
    # Evaluate in the common full space before imposing source/target flags.
    out=[[0]*n for i in range(m)]
    for i in range(n):
        t=j+1 if i==j else j if i==j+1 else i
        if t<m:
            out[t][i]=Y.T[t] if a==(0,) and b==(0,1) else 1
    return tuple(tuple(row) for row in out)

def check_inter(X,Y,j,arrows):
    for p,q in arrows:
        # Test the actual structure maps and returns in both directions.
        assert X.dim(p)==Y.dim(p)
        assert rank(X.arr(p,q),X.k)==rank(Y.arr(p,q),Y.k)
        counts['equal ordinary arrow ranks']+=1
        for M,N in ((X,Y),(Y,X)):
            k=M.k
            v=M.dim(p)
            w=N.dim(up(q))
            L=compose(cross(M,N,q,j),M.arr(p,q),w,v,k)
            R=compose(N.arr(up(p),up(q)),cross(M,N,p,j),w,v,k)
            assert L==R,(p,q,M.T,N.T,L,R)
            assert compose(cross(N,M,up(p),j),cross(M,N,p,j),M.dim(up(p,2)),v,k)==M.arr(p,up(p,2))
            counts['one-way naturality and return checks']+=1

def check_gi(M,S):
    # Compute rank of inverse limit -> direct limit by a block-matrix identity.
    S=list(dict.fromkeys(S))
    n=0
    start={}
    for p in S:
        start[p]=n
        n+=M.dim(p)
    eq=[]; rel=[]
    comp={S[0]}
    for p in S:
        for q in S:
            if p==q or not le(p,q):continue
            A=M.arr(p,q)
            # limit equations
            for i,row in enumerate(A):
                z={start[p]+j:x for j,x in enumerate(row) if x}
                z[start[q]+i]=-1
                eq.append(z)
            # colimit relations, one column per row in this list
            for j in range(M.dim(p)):
                z={start[q]+i:row[j] for i,row in enumerate(A) if row[j]}
                z[start[p]+j]=-1
                rel.append(z)
    for _ in range(len(S)):
        new={q for q in S if any(le(q,p) or le(p,q) for p in comp)}
        if comp==new:break
        comp=new
    if len(comp)!=len(S):return None
    # rank on kernel modulo relations by adjoining the first-coordinate projection
    big=eq[:]
    bottom=[{} for _ in range(n)]
    for i in range(M.dim(S[0])):
        bottom[i][i]=1
    for j,row in enumerate(rel):
        for i,x in row.items():
            bottom[i][n+j]=x
    return rank(big+bottom,M.k)-rank(eq,M.k)-rank(rel,M.k)

def test_long(X,Y,delta):
    # Force alpha at the sole marker source to be one. This is permitted by the
    # return identity and simultaneous rescaling of all forward components.
    pts=list(X.anchors)
    pts.extend(join(pts[i],pts[j]) for i,j in [(0,1),(0,2),(1,2),(0,3)])
    unknown={}
    for p in pts:
        for i in range(Y.dim(up(p,delta))):
            for j in range(X.dim(p)):
                unknown[p,i,j]=len(unknown)
    A=[]
    for p in pts:
        for q in pts:
            if p==q or not le(p,q):continue
            C=X.arr(p,q)
            D=Y.arr(up(p,delta),up(q,delta))
            for i in range(len(D)):
                for j in range(X.dim(p)):
                    row={}
                    for a in range(Y.dim(up(p,delta))):
                        row[unknown[p,a,j]]=D[i][a]
                    for b in range(X.dim(q)):
                        row[unknown[q,i,b]]=-C[b][j]
                    A.append(row)
    r0=rank(A,X.k)
    assert r0==rank(A+[{unknown[pts[3],0,0]:1}],X.k)
    counts['linear obstruction delays']+=1

def test_chain(r,k,ws,T,newT,ordinary):
    X=Module(r,k,T,ws)
    chain=[X];steps=[]
    for j in range(r-1):
        chain.append(swapour(chain[-1],j));steps.append(j)
    Y=chain[-1]
    chain.append(Module(r,k,list(Y.T[:-1])+[newT],Y.w));steps.append(None)
    for j in range(r-2,-1,-1):
        chain.append(swapour(chain[-1],j));steps.append(j)
    grids=X.diagram()
    arrows=[(p,q) for p in grids for q in grids if le(p,q)]
    if len(arrows)>2200:arrows=rng.sample(arrows,2200)
    # Exercise points on each side of actual cell boundaries as well.
    for _ in range(100):
        p=rng.choice(grids)
        h=tuple(v-rng.choice([0,0,1,2]) for v in p)
        q=tuple(z+rng.randrange(5) for z in h)
        arrows.append((h,q))
    for i,j in enumerate(steps):
        check_inter(chain[i],chain[i+1],j,arrows)
    if ordinary:
        for e in range(2*r-1):test_long(X,chain[-1],e)
    else:
        # Positive and zero generalized ranks on small, arbitrary connected
        # subposets, including disconnected copies of the same marker label.
        A=[x for x in grids if X.dim(x)]
        p0=X.anchors[0]
        for it in range(100):
            S=[rng.choice(A)]
            if it%2==0:S=[rng.choice(X.anchors[3:])]
            while len(S)<7:
                options=[p for p in A if p not in S and any(le(p,q) or le(q,p) for q in S)]
                if not options:break
                S.append(rng.choice(options))
            vals={check_gi(M,S) for M in chain}
            assert len(vals)==1 and None not in vals,(r,S,vals)
            counts[f'generalized rank {vals.pop()}']+=1
    counts['comparison chains']+=1

def tensor(a,b):
    return [[x*y for x in rx for y in ry] for rx in a for ry in b]

def testtensor():
    for k in [3,5,7,11]:
        for mu in range(1,k):
            lam=mu% (k-1)+1
            C=[[1]]
            D=[[1]]
            for n in range(1,5):
                C=tensor(C,[[-lam*pow(mu,-1,k),1,0],[0,1,1],[1,0,1]])
                D=tensor(D,[[-1,1,0],[0,1,1],[1,0,1]])
                assert rank(C,k)==3**n and rank(D,k)==2**n
                counts['cycle tensor matrix pairs']+=1

def arity():
    for r in range(1,31):
        for t in range(1,13):
            for u in range(1,11):
                q,a=divmod(r-1,t+u)
                B=q*u+max(0,a-t)
                assert B==max(x for x in range(r) if x+t*ceil(x/u)<=r-1)
                counts['arity formula cases']+=1

def order(z,p):
    w=z%p; n=1
    while w!=1:w=w*z%p;n+=1
    return n

def main():
    for k in [3,5]:
        for r in range(1,7):
            test_chain(r,k,[[1]+[0]*(r-1)],[1]*r,2,True)
    # p-1=210 has a prime divisor 7 and quotient of size 30. In these tests
    # r<=4. The marker coset order 30 exceeds r(r-1).
    p=211;g=next(x for x in range(2,p) if order(x,p)==210);a=pow(g,30,p)
    for r in range(1,5):
        ws=[[pow(g,i*j,p) for i in range(r)] for j in range(1,r+2)]
        assert all(rank(M,p)==r for M in combinations(ws,r))
        test_chain(r,p,ws,[pow(a,i,p) for i in range(1,r+1)],pow(a,r+1,p),False)
    testtensor()
    arity()
    for k,v in sorted(counts.items()): print(f'{k}: {v}')
    print("All finite regression tests passed.")

if __name__=="__main__": main()
