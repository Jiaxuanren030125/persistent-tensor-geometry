"""Check the fixed-delay matching formula by direct linear combinations over F2.
Lengths and delays are measured on an integer grid. All pairs of barcodes have
at most two bars on either side in the main enumeration.
"""
from itertools import combinations_with_replacement, product
from collections import Counter
from math import comb
import json

def maps(A,B,e):
    # Bits at i*len(B)+j encode the component A_i -> B_j[e].
    I=[1<<(i*len(B)+j) for i,(a,b) in enumerate(A) for j,(c,d) in enumerate(B)
       if c<=a+e<d<=b+e]
    return [sum(x for bit,x in enumerate(I) if (t>>bit)&1) for t in range(1<<len(I))]

def defect(A,B,e,F,G):
    # Direct returns at each source cell. No numerical rank-pivot argument used.
    mass=0
    for p in range(max([b for a,b in A]+[0])):
        basis={}
        for i,(a,b) in enumerate(A):
            if not a<=p<b:continue
            col=(1<<i) if p+2*e<b else 0
            for j,(c,d) in enumerate(B):
                if not ((F>>(i*len(B)+j))&1 and c<=p+e<d):continue
                for r,(x,y) in enumerate(A):
                    if ((G>>(j*len(A)+r))&1 and x<=p+2*e<y):col^=1<<r
            while col:
                first=col&-col
                if first not in basis:
                    basis[first]=col
                    break
                col^=basis[first]
        mass+=len(basis)
    return mass

def dist(A,B,e):
    return Counter(defect(A,B,e,F,G)+defect(B,A,e,G,F) for F,G in product(maps(A,B,e),maps(B,A,e)))

def weight(A,B,e):
    if not A:return sum(max(0,d-c-2*e) for c,d in B)
    (a,b),tail=A[0],A[1:]
    return min([max(0,b-a-2*e)+weight(tail,B,e)]+[weight(tail,B[:i]+B[i+1:],e)
          for i,(c,d) in enumerate(B) if max(abs(a-c),abs(b-d))<=e])

def test():
    I=[(a,b) for b in range(1,6) for a in range(b)]
    bars=[x for k in range(3) for x in combinations_with_replacement(I,k)]
    pairs=maps_seen=0
    for A,B in combinations_with_replacement(bars,2):
        prev=10**6
        for e in range(4):
            counts=dist(A,B,e)
            assert min(counts)==weight(A,B,e)<=prev
            prev=min(counts)
            pairs+=1
            maps_seen+=sum(counts.values())
    sample=dist(((0,4),(2,6)),((1,5),),1)
    assert min(sample)==2
    return dict(barcodes=len(bars),cases=pairs,ordered_comparison_pairs=maps_seen,example_histogram=sample)

def moments():
    out=[]
    for k in range(1,11):
        vals=[[j+1 for j in range(k+2) if j%2==parity for _ in range(comb(k+1,j))]
             for parity in range(2)]
        signature=[[sum(d**a for d in sizes) for a in range(k+2)] for sizes in vals]
        assert signature[0][:-1]==signature[1][:-1]
        assert signature[0][-1]!=signature[1][-1]
        assert abs(max(vals[0])-max(vals[1]))==1
        out.append(dict(order=k,early=sum(vals[0]),targets=len(vals[0]),
                largest=[max(x) for x in vals],differing_counts=[x[-1] for x in signature]))
    return out

if __name__=='__main__':
    print(json.dumps(dict(loss=test(),witness_patterns=moments()),sort_keys=True,indent=2))
