"""Independent finite examples for Primes and Progressions, using Python 3.10+.
No floating point, external resources, or local inputs. This is not a proof.
"""
from fractions import Fraction as Fr
from itertools import product,combinations
from math import gcd, prod
from random import Random
from collections import Counter
import json

stats=Counter()
def det(A):
    B=[[Fr(x) for x in row] for row in A]
    d=Fr(1)
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if B[i][j]),None)
        if i is None:return 0
        if i!=j:B[i],B[j],d=B[j],B[i],-d
        p=B[j][j]
        d*=p
        for i in range(j+1,len(A)):
            k=B[i][j]/p
            for l in range(j,len(A)): B[i][l]-=k*B[j][l]
    assert d.denominator==1
    return int(d)

def coeff(seq):
    P=[1]
    for a,b in seq: # linear factor a*x+b
        P=[a*u+b*v for u,v in zip([0]+P,P+[0])]
    return P

def val(n,p):
    assert n>0
    k=0
    while n%p==0:
        n//=p
        k+=1
    return k

def cyclic():
    # Compute the ordinary Sylvester determinant independently in the 1-variable case.
    for d,e in product(range(1,5),repeat=2):
        for a,b in product(range(5),repeat=2):
            if a+b==0:continue
            A=[(-1,2**a)]+[(-p,1) for p in [3,7,13][:d-1]]
            B=[(2**b,-1)]+[(1,-p) for p in [5,11,17][:e-1]]
            F=coeff(A);G=coeff(B)
            rows=[[0]*i+P+[0]*(k-1-i) for P,k in ((F,e),(G,d)) for i in range(k)]
            D=abs(det(rows))
            branch=[abs(u*y-v*x) for u,v in A for x,y in B]
            assert D==prod(branch)>0
            stats['integer_resultants']+=1
            for p in (2,3,5,7,11,13,17,19):
                v=val(D,p)
                mx=max(val(z,p) for z in branch)
                # Lift all roots, without factoring over rings with zero divisors.
                active=[0]
                oldmod=1
                depth=0
                for j in range(1,v+2):
                    mod=oldmod*p
                    candidates=(x0+z*oldmod for x0 in active for z in range(p))
                    active=[x for x in candidates
                        if all(prod(u*x+v0 for u,v0 in row)%mod==0 for row in (A,B))]
                    if not active:break
                    oldmod=mod
                    depth=j
                assert mx<=depth<=v
                if sum(d0%p==0 for d0 in branch)==1:assert depth==v
                stats['prime_power_depths']+=1
                stats['depth_exceeds_max_branch']+=int(depth>mx)
                stats['depth_below_total_order']+=int(depth<v)

def table():
    # Directly compare all indexed point pairs, modulo p and p^2.
    for b in range(2,16):
        for a in range(1,b):
            if gcd(a,b)!=1:continue
            for p in (2,3,5,7,11,13,17,19,23,29,31):
                for N in (1,3,6,11,16):
                    pts=[(pow(a,2*i+1,p*p),pow(b,2*i+1,p*p)) for i in range(N+1)]
                    nondeg=all((u*v*(u-v))%p!=0 for u,v in pts)
                    ds=[u*y-v*x for (u,v),(x,y) in combinations(pts,2)]
                    actual=nondeg and any(d%p==0 for d in ds) and all(d%(p*p)!=0 for d in ds)
                    j=next((i for i in range(1,p) if (a**i-b**i)%p==0),None)
                    expected=bool(j and j%2==0 and j//2<=N<p*(j//2) and (a**j-b**j)%(p*p)!=0)
                    assert actual==expected
                    stats['prime_collision_tables']+=1
                    stats['admissible_tables']+=int(actual)

def rational():
    def orbit(v):
        return {v,1-v,1/v,v/(v-1),1/(1-v),(v-1)/v}
    def check(v,w,k):
        V,W=orbit(v),orbit(w)
        for x,y in product(V,W):
            if x==y:continue
            if (x-y).denominator==1 and int(x-y)%2==0:
                # Distinct integer translates in the smooth set must be on the same side.
                assert x.denominator==1 and (x<0<1<y or y<0<1<x)
        stats[k]+=1
    for a in range(1,33):
        for b in range(1,a):
            if gcd(a,b)!=1:continue
            check(Fr(a*a,b*b),Fr((a-b)**2,(a+b)**2),'degree_2_denominators')
            if (a+b)%2==1:
                check(Fr(b**4,a**4),Fr((a-b)**4,(a+b)**4),'degree_4_denominators')
    for a,b in product(range(-31,32),range(1,32)):
        if gcd(a,b)!=1 or a in (0,b,-b) or b+2*a==0 or 2*b+a==0:continue
        u=Fr(a,b)
        v=(1+2*u)/((1-u)*(1+u)**3)
        w=(1+2*u)**3/((1-u)**3*(1+u))
        r=1/(1-u*u)
        assert 3*r**4-4*(1+v)*r**3+6*v*r*r-v*v==0
        t=[0,1,v]
        q=[3*x+2*prod(x-y for y in t if y!=x)/(r-x)-2*r for x in t]
        assert w==(q[2]-q[0])/(q[1]-q[0])
        assert not ({x.denominator for x in orbit(v)} & {x.denominator for x in orbit(w)})
        check(v,w,'degree_3_quotients')
    for m in range(3,32):
        for z in range(-6,4*m+6):
            t=Fr(z,2)
            if t in range(2*m):continue
            # Assumes the separate isogeny classification; here only the final counts are tested.
            seen=set()
            for i in range(m):
                v=t-2*i
                if v in {-1,Fr(1,2),2}:continue
                seen.add(256*(v*v-v+1)**3/(v*v*(v-1)**2))
            assert (m-len(seen)>=2)==(z%2==1 and 2<=z//2<=2*m-4)
            stats['rational_list_counts']+=1

def matrix():
    # Purely algebraic terminal maps; arbitrary upper unitriangular extensions U.
    # Use two copies of an input pair, and a further product block.
    rng=Random(20261229)
    def eye():return [[int(i==j) for j in range(9)] for i in range(9)]
    def mul(a,b):
        return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*b)] for row in a]
    def action(M,P):return (mul(M[0],P[0]),mul(P[1],M[1]))
    def switch(M):return M[1],M[0]
    def stage(x,y,z):
        a,b=eye(),eye()
        for i,w in ((2,x),(4,y),(6,x),(7,y)):
            a[i][i+1]=w%p
            b[i][i+1]=(-w)%p
        a[6][8]=z%p
        b[6][8]=(x*y-z)%p
        return a,b
    def spare(x,y):
        a,b=eye(),eye()
        a[1][3],a[1][5]=x%p,y%p
        b[1][3],b[1][5]=(-x)%p,(-y)%p
        return a,b
    def H(x,y):return (x+y*y+3)%p,(y+1)%p
    def J(x,y):return (x-(y-1)**2-3)%p,(y-1)%p
    def X(P):return tuple(P[1][0][0]*P[0][i][i+1]%p for i in (2,4))
    def Y(P):return tuple(P[1][0][0]*P[0][1][i+1]%p for i in (2,4))
    def factor(P):
        x,y=Y(P)
        a,b=H(x,y)
        return action(stage(a,b,a*a+b),switch(stage(x,y,x*y)))
    def transform(P,undo=False):
        if not undo:
            P=action(spare(*X(P)),P)
            P=action(factor(P),P)
            return action(switch(spare(*J(*X(P)))),P)
        P=action(spare(*J(*X(P))),P)
        P=action(switch(factor(P)),P)
        return action(switch(spare(*X(P))),P)
    for p in (4,8,9,15,25):
        for _ in range(32):
            x,y=rng.randrange(p),rng.randrange(p)
            a,b=H(x,y)
            S=stage(x,y,x*y)
            assert transform(S)==stage(a,b,a*a+b)
            P=S
            for _ in range(18):
                c,d=rng.sample(range(9),2)
                m,n=eye(),eye()
                m[c][d]=rng.randrange(1,p)
                n[c][d]=(-m[c][d])%p
                P=action((m,n),P)
            assert mul(*P)==eye()
            assert transform(transform(P),True)==P and transform(transform(P,True))==P
            stats['composite_ring_matrix_pairs']+=1

if __name__=='__main__':
    cyclic();table();rational();matrix()
    print(json.dumps(stats,indent=2,sort_keys=True))
