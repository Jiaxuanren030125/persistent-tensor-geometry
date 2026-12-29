"""Independent finite checks of the terminal-quotient strip in RankTwoProfiles.inc.
For each tested F_p use field arithmetic modulo p.  Enabled gate cases also
test an interleaving over F_(p^2) by the common vector (1,T).  The tester
checks all grid-square relations and both returns, and all six cases of the
floored lower-test delays.  This is computational evidence only.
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
        multiple=prod(i for i in PRIMES if i<exception)
        rows=[(1,multiple*j) for j in range(exception)]+[(0,1)]
        weights=[1]*len(rows)
    else:
        rows=[(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(1,3),(3,-1),(4,1),(1,4)]
        weights=[prod(i for i in PRIMES if i<=j+2) for j in range(len(rows))]
    centres=[10*j for j in range(len(rows))]
    X0,X1,Y0,Y1=-7,centres[-1]+7,-centres[-1]-7,7
    domain=list(product(range(X0,X1+1),range(Y0,Y1+1)))
    def shift(z,d):return z[0]+d,z[1]+d
    @lru_cache(None)
    def state(z):
        x,y=z
        if not (X0<=x<=X1 and Y0<=y<=Y1):
            return 10000,0,False,False,False,False,False,False
        s,t=x-y,x+y
        j=min(range(len(rows)),key=lambda i:abs(s-2*centres[i]))
        d=abs(s-2*centres[j])
        return t,j,(0<=t<max(4,12-d)),(d-4<=t<4),(d-6<=t<2),(2<=t<6),(6<=t<10-d),t<10-d
    # Quadratic field T^2=h*T+k, representation x+p*y for x+y*T.
    h=1 if p==2 else 0
    k=1 if p==2 else next(n for n in range(2,p) if all(i*i%p!=n for i in range(p)))
    @lru_cache(None)
    def add(a,b):return (a%p+b%p)%p+p*((a//p+b//p)%p)
    @lru_cache(None)
    def mul(a,b):
        x,y=a%p,a//p;u,v=b%p,b//p
        return (x*u+k*y*v)%p+p*((x*v+y*u+h*y*v)%p)
    inv=[0]+[next(v for v in range(1,p*p)if mul(u,v)==1) for u in range(1,p*p)]
    Z=(0,0); E=(1,0); U=(0,1)
    def dot(u,v):return add(mul(u[0],v[0]),mul(u[1],v[1]))
    def times(s,x):return mul(s,x[0]),mul(s,x[1])
    def plus(x,y):return add(x[0],y[0]),add(x[1],y[1])
    rows=[(u%p,v%p)for u,v in rows]
    weights=[m%p for m in weights]
    lines=[times(m,((-v)%p,u)) for (u,v),m in zip(rows,weights)]
    avoiding=lambda v:v!=Z and all(m==0 or dot(r,v) for m,r in zip(weights,rows))
    chosen=next((v for v in product(range(p),repeat=2) if avoiding(v)),None)
    require((chosen is None)==(p==exception),p,exception,'direction test')
    extension=chosen is None
    if extension:chosen=1,p
    require(avoiding(chosen))
    rho=[];gamma=[]
    for j,m in enumerate(weights):
        a=rows[j] if m else (E if chosen[0] else U)
        b=inv[dot(a,chosen)]
        rho.append(times(b,a));gamma.append(b if m else 0)
    @lru_cache(None)
    def basis(T,z):
        t,j,c,a,w,f,h,r=state(z)
        if T=='B':return (E,U) if f else ((E,) if w or h else ())
        return ((E,) if c else ()) + ((U,)if a else ())
    def check(T,z,v):
        b=basis(T,z)
        require((not v[0] or E in b) and (not v[1] or U in b),'codomain',T,z,v)
        return v
    def arrow(T,z,q,v):
        t,j,c,a,w,f,h,r=state(z)
        u,i,C,A,W,F,H,R=state(q)
        if T=='A':
            m=weights[i] if t<8<=u else 1
            return (mul(v[0],m) if c and C else 0,v[1] if a and A and i==j else 0)
        if w and F:return times(v[0],lines[j])
        if f and H:return mul(weights[i],dot(rows[i],v)),0
        if (w and W and i==j) or (h and H and i==j) or (f and F):return v
        return Z
    def compare(T,z,v):
        t,j,c,a,w,f,h,r=state(z)
        _,i,C,A,W,F,H,R=state(shift(z,1))
        if T=='A':
            u=times(v[0],chosen) if c and F else Z
            if c and H:u=(mul(v[0],mul(weights[i],dot(rows[i],chosen))),0)
            b=times(v[1],E if W else lines[j]) if a and (W or F) else Z
            return plus(u,b)
        if h and C:return mul(gamma[j],v[0]),0
        if f and r and C:return dot(rho[j],v),0
        if w and A:return 0,v[0]
        return Z
    counts=Counter()
    for T,S in (('A','B'),('B','A')):
        for z in domain:
            for v in basis(T,z):
                y=shift(z,1)
                u=check(S,y,compare(T,z,v))
                back=compare(S,y,u)
                require(back==arrow(T,z,shift(z,2),v),'return',p,exception,T,S,z,v,back)
                require(arrow(T,z,shift(z,6),v)==Z,'six-step')
                counts['returns']+=2
                for q in ((z[0]+1,z[1]),(z[0],z[1]+1)):
                    m=compare(T,q,arrow(T,z,q,v))
                    n=arrow(S,y,shift(q,1),u)
                    require(m==n,'square',p,exception,T,S,z,v,q,m,n)
                    counts['squares']+=1
                a=(z[0]+1,z[1]);b=(z[0],z[1]+1)
                for q in (a,b):
                    l=arrow(T,q,y,arrow(T,z,q,v))
                    require(l==arrow(T,z,y,v),'module square',T,q,z,v)
                    counts['module_paths']+=1
    for k2 in range(6):
        k=k2//2
        for j,r in enumerate(centres):
            z=(r,-r);q=shift(z,-3)
            y=shift(z,k);z2=shift(z,k2)
            require(arrow('A',z,z2,E)==(E if k2<4 else (weights[j],0)))
            require(arrow('B',q,y,E)==(lines[j]if k else E))
            for v in basis('A',shift(q,k)):require(arrow('A',shift(q,k),z2,v)==Z)
            if not k:require(basis('B',z)==(E,))
            counts['anchor_cases']+=1
        if k:
            for r in range(centres[-1]):
                a=(r,-r);b=(r+1,-r-1);z=(r+1,-r)
                for q in (a,b):
                    require(arrow('A',q,z,E)==E and basis('B',shift(q,k))==(E,U))
                    for v in (E,U):require(arrow('B',shift(q,k),shift(z,k),v)==v)
                counts['joins']+=1
    if exception:
        # Equal-rank verification. The second strip has constant row (1,0).
        def Bmap(T,z,q,v):
            if T=='B':return arrow(T,z,q,v)
            t,j,c,a,w,f,h,r=state(z)
            u,i,C,A,W,F,H,R=state(q)
            if w and F:return 0,v[0]
            if f and H:return v[0],0
            if (w and W and i==j) or (h and H and i==j) or (f and F):return v
            return Z
        def wing(S,z,v):
            if state(z)[4]:return Bmap(S,z,shift(z,2),v)
            return Z
        for T,S in (('D','B'),('B','D')):
            for z in domain:
                y=shift(z,2)
                for v in basis('B',z):
                    u=check('B',y,wing(S,z,v))
                    require(wing(T,y,u)==Bmap(T,z,shift(z,4),v),'equal-rank return',p,exception,T,z,v)
                    counts['equal_returns']+=1
                    for q in ((z[0]+1,z[1]),(z[0],z[1]+1)):
                        require(wing(S,q,Bmap(T,z,q,v))==Bmap(S,y,shift(q,2),u),'equal-rank square',T,z,v)
                        counts['equal_squares']+=1
        if exception==p:
            # Necessary reduced equations from the proof: r=ell_0(w) nonzero,
            # b v + r u=0.  Test every remaining assignment, including v=0.
            for r in range(1,p):
                for b in range(p):
                    for v in product(range(p),repeat=2):
                        u=times(mul((-b)%p,inv[r]),v)
                        require(any(dot(row,v)==0 and dot(row,u)==0 for row in rows),'equal-rank obstruction',p,r,b,v,u)
                        counts['reduced_cases']+=1
    return dict(exception=exception or 'truncated rational list',p=p,active=sum(w!=0 for w in weights),quadratic=extension,avoiding=chosen,**counts)

def run():
    data=[experiment(r,p) for r in (0,2,3,5,7) for p in PRIMES]
    counts={k:sum(t.get(k,0)for t in data)for k in ('squares','returns','module_paths','anchor_cases','joins','equal_returns','equal_squares','reduced_cases')}
    return json.loads(json.dumps(dict(**counts,trials=data)))
if __name__=='__main__':
    a=run();f=Path(__file__).with_suffix('.json')
    if '--write'in sys.argv:f.write_text(json.dumps(a,indent=2)+'\n',encoding='utf8')
    else:require(json.loads(f.read_text(encoding='utf8'))==a)
    print('All',len(a['trials']),'terminal-quotient trials passed.',{k:v for k,v in a.items()if k!='trials'})
