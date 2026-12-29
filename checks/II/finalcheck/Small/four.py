"""Exhaust the equations in §§6.3 of Small.tex over the four-element field.
All field entries are bit representations in F2[t]/(t^2+t+1)."""
from itertools import product
from collections import Counter
import json
F=tuple(range(4)); N=(1,2,3)
def prod(a,b):
    u=(b if a&1 else 0)^((b<<1) if a&2 else 0)
    return (u^7 if u&4 else u)
def inv(x):
    assert x
    return prod(x,x)

def c(x,y,z,w):
    return any((u^x) and (u^z) and (u^x^y) and (u^x^y)==(u^z^w) for u in N)
def uniform(x,y,z,w):
    for a,b,d,e in product(N,repeat=4):
        shifted=(x^a,y^b,z^d,w^e)
        if not all(shifted):continue
        if c(a,b,d,e) and c(shifted[1],shifted[0],shifted[2],shifted[3]):
            return True
    return False

def weak(D,E):
    return {r for r in N if (r^D) and (r^E) and (r^D^E)
            and uniform(inv(r^D),inv(r^E),inv(r),inv(r^D^E))}
def strong(D,E):
    return bool(weak(D,E)) and D!=E
def disjunction(D,E):
    return len(weak(D,E))>=2 and any(
        strong(D,A) and strong(A,U) and strong(A,D^U) and weak(U,E)
        for A,U in product(F,repeat=2))
def harmonic(a,b):
    assert a and b and a!=b
    return inv(inv(a)^inv(b))
def Q(a,b,z):
    for u,v in product(N,repeat=2):
        if u==v:continue
        w=u^harmonic(u,v^u)
        if all(disjunction(m,n) for m in (a^b,z^a) for n in (a^u,b^v,z^w)):
            return True
    return False

def test():
    res=Counter()
    for a in N:assert prod(a,inv(a))==1
    for t in product(N,repeat=4):
        a,b,d,e=t
        assert uniform(*t)==(a^b==d^e),t
        if not c(*t) and a^b==d^e:res['cases_requiring_more_than_original_C']+=1
        res['sums']+=1
    for D,E in product(F,repeat=2):
        assert bool(disjunction(D,E))==(D==0 or E==0)
        res['logical_pairs']+=1
    for x,y,z in product(N,repeat=3):
        assert bool(Q(x,y,z))==(prod(x,x)==prod(z,y)),(x,y,z)
        a=prod(y,y)
        b=inv(a)
        assert bool(Q(x,b,prod(z,z)))==(prod(x,y)==z)
        res['nonzero_products']+=1
    print(json.dumps(res,indent=2))
if __name__=='__main__':test()
