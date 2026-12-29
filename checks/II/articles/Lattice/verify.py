"""Exact, dependency-free regression checks for the lattice paper.

Covers the signed multiplication test, both cycle templates, a mixed trace
obstruction and elementary PL-collapse incidences. It is not a PL proof.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict
import json

I = ((1, 0), (0, 1))
A = ((1, 1), (0, 1))
Ar = ((1, -1), (0, 1))
B = ((2, 0), (0, 1))
Br = ((Q(1, 2), 0), (0, 1))

def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)

def inv(a):
    n=len(a)
    z=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        k=next(i for i in range(j,n) if z[i][j])
        z[k],z[j]=z[j],z[k]
        z[j]=[v/z[j][j] for v in z[j]]
        for i in range(n):
            if i!=j:
                z[i]=[v-z[i][j]*w for v,w in zip(z[i],z[j])]
    return tuple(tuple(row[n:]) for row in z)

def gate():
    xs=sorted(set(Q(a,b) for a in range(-3,4) for b in range(1,4)))
    ctr=0
    for x,y in product(xs,repeat=2):
        for z in set(xs+[x*y,x*y+1]):
            F=((1,x,-z/2),(0,-1,y),(0,0,1))
            C=((1,z),(0,-1))
            J=inv(F)
            assert inv(C)==C
            assert J[0][2]==z/2-x*y
            assert (J[0][2]+inv(C)[0][1]/2==0)==(x*y==z)
            assert (mul(F,F)==((1,0,0),(0,1,0),(0,0,1)))==(x*y==z)
            ctr+=1
    return ctr

def cycles():
    count=0
    for edge,reverse in [(A,Ar),(B,Br)]:
        assert mul(edge,reverse)==I
        for n in range(3,51):
            L=n-1
            forward=lambda x:edge if x%n==L else I
            backward=lambda x:reverse if x%n==0 else I
            for i in range(n):
                path=[(i-j)%n for j in range(n)]
                f=[None]*n
                f[0]=I;f[-1]=forward(i)
                for j in range(1,(L+1)//2):
                    f[j]=mul(backward(path[j-1]),f[j-1])
                    f[L-j]=mul(forward(path[L-j+1]),f[L-j+1])
                for j in range(L):
                    a,b=min(j,L-j),min(j+1,L-j-1)
                    assert abs(a-b)<=1
                    assert (f[j] and f[j+1] and mul(backward(path[j]),f[j])==f[j+1]) or a+b+1>=L
                    count+=1
    return count

def helly():
    ctr=0
    for n in range(3,12):
        for mask in range((1<<n)-1):
            retained=[x for x in range(n) if mask>>x&1]
            rest=set(range(n))-set(retained)
            pivot=min(rest)
            frame={}
            for k in range(1,n):
                z=(pivot+k)%n
                if z in rest:continue
                prev=(z-1)%n
                frame[z]=mul(B if prev==n-1 else I,frame[prev]) if prev in frame else I
            for z in retained:
                w=(z+1)%n
                if w in frame:assert mul(frame[w],inv(frame[z]))==(B if z==n-1 else I)
            for x,y,z in combinations(retained,3):
                T=lambda v,w:mul(frame[w],inv(frame[v]))
                assert mul(T(z,x),mul(T(y,z),T(x,y)))==I
            ctr+=1
    return ctr

def triangle():
    # Three original vertices of the triangle become one vertex. Separate
    # radial edges from the cone point to these three vertices remain distinct.
    b={}
    for i in range(6):b['v'+str(i if i%2 else 0)]=set()
    b['a']=set()
    def v(i): return 'v'+str(i%6 if i%2 else 0)
    for i in range(6):
        b['e'+str(i)]={v(i),v(i+1)}
        b['r'+str(i)]={'a',v(i)}
        b['t'+str(i)]={'e'+str(i),'r'+str(i),'r'+str((i+1)%6)}
    count=0
    for s in [0,2,4]:
        left=b.copy()
        def collapse(t,f):
            nonlocal count
            assert t in left and f in left[t]
            assert {u for u in left if f in left[u]}=={t}
            assert not any(t in left[u] for u in left)
            del left[t],left[f];count+=1
        for i in [s,s+1]:collapse('t'+str(i),'e'+str(i))
        collapse('r'+str(s+1),v(s+1))
        for i in range(s+2,s+6):collapse('t'+str(i%6),'r'+str(i%6))
        collapse('r'+str(s),'a')
        assert len(left)==7
    return count

def trace():
    x=((1,Q(1,2)),(0,-1))
    y=((1,0),(1,-1))
    assert mul(x,x)==mul(y,y)==I
    z=mul(x,y)
    assert z[0][0]+z[1][1]==Q(5,2)
    return '5/2'

if __name__=='__main__':
    print(json.dumps(dict(signed_products=gate(),adjacent_cycle_tests=cycles(),
                     proper_subfamilies=helly(),triangle_collapse_pairs=triangle(),
                     mixed_product_trace=trace()),indent=2))
