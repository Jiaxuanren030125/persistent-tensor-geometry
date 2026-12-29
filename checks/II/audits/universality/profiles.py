"""Finite verification for weighted strips and the integral midpoint of Theorem 11.
No third-party packages.  Each test includes all adjacent squares and both
returns at every generator in one common finite rectangle.  These checks do
not certify the infinite family or the general descent theorem.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import json,sys

PRIMES=(2,3,5,7,11)

def require(truth,*info):
    if not truth:raise ValueError(info)

def experiment(exception,p):
    if exception:
        P=exception
        multiple=prod(i for i in PRIMES if i<P)
        rows=[(1,multiple*j) for j in range(P)]+[(0,1)]
        weights=[1]*len(rows)
    else:
        rows=[(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(1,3),(3,-1),(4,1),(1,4)]
        weights=[prod(i for i in PRIMES if i<=j+2) for j in range(len(rows))]
    centres=[10*j for j in range(len(rows))]
    X0,X1,Y0,Y1=-6,centres[-1]+6,-centres[-1]-6,6
    domain=list(product(range(X0,X1+1),range(Y0,Y1+1)))
    def shift(z,d):return z[0]+d,z[1]+d
    @lru_cache(None)
    def state(z):
        x,y=z
        if not (X0<=x<=X1 and Y0<=y<=Y1):
            return 10000,0,False,False,False,False,False
        s,t=x-y,x+y
        j=min(range(len(rows)),key=lambda i:abs(s-2*centres[i]))
        d=abs(s-2*centres[j])
        return t,j,(0<=t<max(4,8-d)),(d-4<=t<4),(d-6<=t<2),(2<=t<6),(2<=t<6-d)
    Z=(0,0); E=(1,0); U=(0,1)
    vectors=[((-m*b)%p,(m*a)%p) for (a,b),m in zip(rows,weights)]
    def dot(u,v):return (u[0]*v[0]+u[1]*v[1])%p
    chosen=next((v for v in product(range(p),repeat=2) if v!=Z and all(w==Z or dot(v,r) for w,r in zip(vectors,rows))),None)
    require((chosen is None)==(p==exception),p,exception,'direction test')
    fun=[]
    if chosen:
        for j,w in enumerate(vectors):
            u=rows[j] if w!=Z else (E if chosen[0] else U)
            m=pow(dot(u,chosen),-1,p)
            fun.append((m*u[0]%p,m*u[1]%p))
    def mul(s,x):return s*x[0]%p,s*x[1]%p
    def add(u,v):return (u[0]+v[0])%p,(u[1]+v[1])%p
    @lru_cache(None)
    def basis(T,z):
        t,j,c,a,w,h,d=state(z)
        if T=='B':return (E,U) if h else ((E,)if w else ())
        return ((E,) if (c if T=='A' else d) else ()) + ((U,) if a else ())
    def check(T,z,v):
        b=basis(T,z)
        require((not v[0] or E in b) and (not v[1] or U in b),'codomain',T,z,v)
        return v
    def arrow(T,z,q,v):
        t,j,c,a,w,h,d=state(z)
        r,i,l,b,u,f,n=state(q)
        if T=='B':
            if w and f:return mul(v[0],vectors[j])
            if (w and u and i==j) or (h and f):return v
            return Z
        if T=='A':return (v[0] if c and l else 0,v[1] if a and b and i==j else 0)
        return (v[0] if d and n and i==j else 0,v[1] if a and b and i==j else 0)
    def compare(T,S,delay,z,v):
        t,j,c,a,w,h,d=state(z)
        r,i,l,b,u,f,n=state(shift(z,delay))
        if not basis(S,shift(z,delay)):return Z
        if S=='B':
            central=mul(v[0],chosen) if T=='A' and delay==1 and t<4 else Z
            wing=mul(v[1],E if u else vectors[j]) if a and t<6-2*delay else Z
            return add(central,wing)
        if T=='B':
            if S=='H':return (0,v[0] if w else 0)
            return (dot(fun[j],v) if delay==1 and d else 0,v[0] if w and t<4-2*delay else 0)
        if T=='A':return (v[0] if n and t>=0 else 0,v[1] if a and t<2 else 0)
        return (v[0],v[1] if t<2 else 0)
    comparisons=[('A','H',1),('H','B',1),('A','B',2)]
    if chosen:comparisons.append(('A','B',1))
    counts=Counter()
    for L,R,delay in comparisons:
        for T,S in ((L,R),(R,L)):
            for z in domain:
                for v in basis(T,z):
                    y=shift(z,delay)
                    u=check(S,y,compare(T,S,delay,z,v))
                    back=compare(S,T,delay,y,u)
                    require(back==arrow(T,z,shift(z,2*delay),v),'return',p,exception,T,S,z,delay,v)
                    counts['returns']+=1
                    for q in ((z[0]+1,z[1]),(z[0],z[1]+1)):
                        m=compare(T,S,delay,q,arrow(T,z,q,v))
                        r=arrow(S,y,shift(q,delay),u)
                        require(m==r,'square',p,exception,T,S,z,delay,v,q,m,r)
                        counts['squares']+=1
    return dict(exception=exception or 'truncated rational list',p=p,active=sum(v!=Z for v in vectors),avoiding=chosen,**counts)

def run():
    values=[experiment(r,p) for r in (0,2,3,5,7) for p in PRIMES]
    return json.loads(json.dumps(dict(squares=sum(v['squares']for v in values),
                                     returns=sum(v['returns']for v in values),
                                     trials=values)))
if __name__=='__main__':
    a=run();f=Path(__file__).with_suffix('.json')
    if '--write'in sys.argv:f.write_text(json.dumps(a,indent=2)+'\n',encoding='utf8')
    else:require(json.loads(f.read_text(encoding='utf8'))==a)
    print('All',len(a['trials']),'weighted strip trials passed.',a['squares'],'squares and',a['returns'],'returns.')
