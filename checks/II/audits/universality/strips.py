"""Exact finite checks for Theorem 10. No external packages.

Over F_p and F_(p^2), check all horizontal/vertical naturality squares and
all returns on integer grades of a clipped two-strip example, together with
the necessary row avoidance and forced equality of witnesses at short shifts.
Run in its own folder. Use --write only to regenerate the stored JSON.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
from collections import Counter
import json,sys

def require(b,*data):
    if not b:raise ValueError(data)

def test(p):
    # Elements of F_(p^2) are a+b*T, encoded as a+p*b. T^2=h*T+k.
    h=1 if p==2 else 0
    k=1 if p==2 else next(n for n in range(2,p)if all(i*i%p!=n for i in range(p)))
    @lru_cache(None)
    def add(a,b): return (a%p+b%p)%p+p*((a//p+b//p)%p)
    @lru_cache(None)
    def mul(a,b):
        x,y=a%p,a//p;u,v=b%p,b//p
        return (x*u+k*y*v)%p+p*((x*v+y*u+h*y*v)%p)
    inv=[0]+[next(v for v in range(1,p*p) if mul(u,v)==1)for u in range(1,p*p)]
    @lru_cache(None)
    def vec(a,x): return (mul(a,x[0]),mul(a,x[1]))
    lines=[(1,v)for v in range(p)]+[(0,1)]
    witness=(1,p)
    gens=[((-b)%p,a)for a,b in lines]
    def lin(i,x):return add(mul(lines[i][0],x[0]),mul(lines[i][1],x[1]))
    require(all(lin(j,gens[j])==0 and lin(j,witness)!=0 for j in range(len(lines))))
    avoids=lambda v:all(lin(j,v)!=0 for j in range(len(lines)))
    require(not any(avoids(v)for v in product(range(p),repeat=2)))
    num_ext=sum(avoids(v)for v in product(range(p*p),repeat=2))
    require(num_ext==(p*p-1)*(p*p-p))
    lift=tuple(inv[lin(j,witness)]for j in range(len(lines)))
    centres=[10*j for j in range(len(lines))]
    X0,X1=-6,10*p+6;Y0,Y1=-10*p-6,6
    points=list(product(range(X0,X1+1),range(Y0,Y1+1)))
    def psi(z,t):return z[0]+t,z[1]+t
    @lru_cache(None)
    def state(z):
        x,y=z
        if not X0<=x<=X1 or not Y0<=y<=Y1:return False,None,None,False,0,None
        s,t=x-y,x+y
        j=min(range(len(centres)),key=lambda i:abs(s-2*centres[i]))
        d=abs(s-2*centres[j])
        return (0<=t<max(4,8-d),
                j if d-4<=t<4 else None,
                j if d-6<=t<2 else None,
                2<=t<6,t,
                j if 2<=t<6-d else None)
    Z=(0,0);C=(1,0);A=(0,1)
    def abasis(z):
        c,j,*_=state(z);return ([C]if c else [])+([A]if j!=None else [])
    def bbasis(z):
        _,_,j,h,_,_=state(z)
        return [C,A]if h else ([gens[j]]if j!=None else [])
    def ar(z,w,x):
        c,j,*_=state(z);d,i,*_=state(w)
        return (x[0] if c and d else 0,x[1] if j!=None and j==i else 0)
    def br(z,w,x):
        *_,j,h,_,_=state(w)
        return x if j!=None or h else Z
    def f(z,x,b):
        c,j,_,_,t,_=state(z)
        if not bbasis(psi(z,b)):return Z
        a=vec(x[0],witness)if b==1 and c and t<4 else Z
        v=vec(x[1],gens[j])if j!=None and t<6-2*b else Z
        return tuple(add(i,j) for i,j in zip(a,v))
    def g(z,x,b):
        c,j,i,H,t,cap=state(z)
        if not abasis(psi(z,b)):return Z
        a=mul(lin(cap,x),lift[cap]) if b==1 and cap!=None else 0
        d=0
        if i!=None and t<4-2*b:
            # first nonzero coordinate of the wing's chosen vector
            d=mul(x[0],inv[gens[i][0]]) if gens[i][0] else mul(x[1],inv[gens[i][1]])
        return a,d
    def inA(z,x):
        c,j,*_=state(z)
        return (c or x[0]==0) and (j!=None or x[1]==0)
    def inB(z,x):
        c,a,j,H,*_=state(z)
        return H or x==Z or (j!=None and not lin(j,x))
    count=Counter()
    for b in (1,2):
        for z in points:
            w=psi(z,b)
            for x in abasis(z):
                require(inB(w,f(z,x,b)),p,b,z,x,'forward codomain')
                require(g(w,f(z,x,b),b)==ar(z,psi(z,2*b),x),p,b,z,x,'A return')
                count['A_returns']+=1
            for x in bbasis(z):
                require(inA(w,g(z,x,b)),p,b,z,x,'backward codomain')
                require(f(w,g(z,x,b),b)==br(z,psi(z,2*b),x),p,b,z,x,'B return')
                count['B_returns']+=1
            for q in ((z[0]+1,z[1]),(z[0],z[1]+1)):
                for x in abasis(z):
                    require(f(q,ar(z,q,x),b)==br(w,psi(q,b),f(z,x,b)),p,b,z,x,'f')
                    count['forward_squares']+=1
                for x in bbasis(z):
                    require(g(q,br(z,q,x),b)==ar(w,psi(q,b),g(z,x,b)),p,b,z,x,'g')
                    count['backward_squares']+=1
    # Parts of the obstruction as actual maps, for distinct floor-delay cases.
    for twice in range(4):
        s=twice//2
        for j,r in enumerate(centres):
            z=(r,-r);q=psi(z,-3)
            require(ar(z,psi(z,twice),C)==C)
            require(br(q,psi(z,s),gens[j])==gens[j])
            for x in abasis(psi(q,s)):require(ar(psi(q,s),psi(z,twice),x)==Z)
            if s==0:require(bbasis(z)==[gens[j]])
            count['lower_anchor_cases']+=1
        if s:
            for r in range(10*p):
                a=(r,-r);c=(r+1,-r-1);z=(r+1,-r)
                for q in (a,c):
                    require(ar(q,z,C)==C and bbasis(psi(q,1))==[C,A])
                    for x in (C,A):require(br(psi(q,1),psi(z,1),x)==x)
                count['joins']+=1
    return dict(characteristic=p,grid_shape=[X1-X0+1,Y1-Y0+1],quadratic_T2=[k,h],projective_directions=len(lines),prime_good_vectors=0,quadratic_good_vectors=num_ext,**count)

def run():
    return [test(p) for p in (2,3,5,7,11,13)]
if __name__=='__main__':
    a=run();f=Path(__file__).with_suffix('.json')
    if '--write'in sys.argv:f.write_text(json.dumps(a,indent=2)+'\n',encoding='utf8')
    else:require(json.loads(f.read_text(encoding='utf8'))==a)
    print(json.dumps(a,indent=2))
