"""Exact finite tests of the projective-kernel identity and star lower bound."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction

def rank(a,p):
    lead={}
    for v in a:
        v=list(v)
        while any(v):
            i=next(i for i,b in enumerate(v) if b)
            if i not in lead:
                lead[i]=[x*pow(v[i],-1,p)%p for x in v]
                break
            v=[(x-v[i]*y)%p for x,y in zip(v,lead[i])]
    return len(lead)

def prof(p,edges):
    nr=1+max(a for a,b in edges)
    nc=1+max(b for a,b in edges)
    rotations=set()
    for factors in product(range(1,p),repeat=nr+nc-1):
        r=(1,)+factors
        rotations.add(tuple(r[i]*r[nr+j]%p for i,j in edges))
    assert len(rotations)==(p-1)**(nr+nc-1)
    return nr,nc,rotations

def experiment(p,E):
    nr,nc,rot=prof(p,E)
    h=tuple(1+(i*i+3*i+1)%(p-1) for i in range(len(E)))
    good={tuple(u*v%p for u,v in zip(b,h)) for b in rot}
    choices=set()
    # One member of each nonzero orbit and one representative with every possible single omission.
    unused=set(product(range(1,p),repeat=len(E)))
    while unused:
        v=min(unused)
        choices.add(v)
        for g in rot:
            unused.discard(tuple(x*y%p for x,y in zip(g,v)))
    for i in range(len(E)):choices.add(h[:i]+(0,)+h[i+1:])
    weights=[(y, (1 if w==0 else -1)) for y in product(range(p),repeat=len(E))
         if (w:=sum(x*z for x,z in zip(h,y))%p) in (0,1)]
    for a in sorted(choices):
        counts=[0]*(nc+1)
        for y,w in weights:
            m=[[0]*nc for _ in range(nr)]
            for (i,j),t,b in zip(E,y,a):
                m[i][j]=b*t%p
            d=nc-rank(m,p)
            counts[d]+=w
        projective=sum(n*((p**j-1)//(p-1)) for j,n in enumerate(counts))
        nullity=sum(n*j for j,n in enumerate(counts))
        assert projective==int(a in good)*p**(len(E)-nr)
        assert (nullity-int(a in good))%(p-1)==0
    print('graph',p,nr,nc,len(E),'orbits and omissions',len(choices),'weighted tests',len(weights)*len(choices))
    return len(choices)

cases=0
for p,r,c in [(2,3,3),(3,2,2),(3,2,3),(3,3,2),(5,2,2),(3,3,3)]:
    cases+=experiment(p,list(product(range(r),range(c))))
for p in [2,3,5]:
    cases+=experiment(p,[(0,0),(1,0),(1,1),(2,1),(2,2)])
assert cases>50
def probe(v,Y):return sum(n for i,n in enumerate(v) if i&Y)
def star(r):
    size=1<<r
    # Every choice of unknown nonempty row support has a separate witness.
    for Y in range(1,size):
        if Y.bit_count()<2:continue
        d=[(-1)**((S&Y).bit_count()) if (S|Y)==size-1 else 0 for S in range(size)]
        assert sum(d)==0 and abs(d[-1])==1
        for Z in range(1,size):
            assert probe(d,Z)==-int(Y==Z)
    for S in range(size):
        assert sum((-1)**(Z.bit_count()-1) for Z in range(1,size) if Z&S)==int(S==size-1)
    return size-1-r
print('star costs, two to seven sources', [star(r) for r in range(2,8)])
print('rank transforms verified in',cases,'cases')
