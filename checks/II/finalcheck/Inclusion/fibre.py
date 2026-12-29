"""Independent finite regression for Inclusion.tex §§2–3 and a rank-threshold check.
No sampling. Uses F2^6 as an anchor, one external coordinate and scalar Fourier modes.
"""
from itertools import combinations
from collections import Counter
from math import comb, gcd
from functools import reduce
import json

def check_lifts():
    # r=3, s=2, d=1, k=2. A=F2^6, H=F2. Exterior graph maps are vectors in A.
    # For a fixed B in A*, J=0 and J a line, c_{0,0}=-3 and c_{0,1}=1.
    # In characteristic 3 this gives a pure top-level relation.
    vec=range(64);pts=range(1,64)
    planes=sorted({tuple(sorted((j,l,j^l))) for j,l in combinations(pts,2)})
    assert len(planes)==651
    # The lift at the zero-map F0 determines all translates after multiplying by chi_B(F0).
    tests=0
    for B in vec:
        chi=[(-1)**((B&v).bit_count()) for v in vec]
        # Sum over all graphs in the particular linear subspace.
        z=[-3]+[chi[0]+chi[j] for j in pts]
        for j in pts:
            assert z[j]==2*int((B&j).bit_count()%2==0)
        for a,b,c in planes:
            E=(0,a,b,c)
            outer=sum(z[0]*chi[u] for u in E)
            inner=0
            for j in (a,b,c):
                U=next(u for u in E if u and u!=j)
                inner+=z[j]*(1+chi[U])
            assert outer+inner==0,(B,E,outer,inner)
            tests+=1
    # Old one-graph argument: let z_J(F)=1 if the graph lift contains H.
    # For F in E minus 0, precisely one of the three J contains F.
    F=3; E=(0,1,2,3)
    wrong=sum(F in (0,j) for j in E[1:])
    right=sum((F^u) in (0,j) for j in E[1:] for u in [0,next(x for x in E if x and x!=j)])
    assert wrong==1 and right==3
    return dict(binary_anchor_modes=64,planes=651,exact_fibre_equations=tests,
                old_sum_mod_three=wrong%3,correct_sum_mod_three=right%3)

def determinant(A):
    # Bareiss recurrence, small square integer data only.
    a=list(map(list,A))
    sign=1; den=1
    for i in range(len(a)-1):
        p=next((j for j in range(i,len(a)) if a[j][i]),None)
        if p is None:return 0
        if p!=i:
            sign*=-1
            a[i],a[p]=a[p],a[i]
        pivot=a[i][i]
        for j in range(i+1,len(a)):
            for l in range(i+1,len(a)):
                num=pivot*a[j][l]-a[j][i]*a[i][l]
                assert num%den==0
                a[j][l]=num//den
        den=pivot
    return sign*a[-1][-1]

def graph_case():
    # n=5,r=2,s=1. The full row lattice is the index-two even-sum lattice.
    # Count every subset at every size by coverage and integral generation.
    n=5
    edges=[tuple(int(k in pair) for k in range(n)) for pair in combinations(range(n),2)]
    minors={sum(1<<i for i in S):abs(determinant([edges[i] for i in S]))
            for S in combinations(range(len(edges)),n)}
    all_gcd=reduce(gcd,minors.values())
    assert all_gcd==2
    sizes=Counter();misses=0
    for mask in range(1<<len(edges)):
        sample=[e for i,e in enumerate(edges) if mask>>i &1]
        covered=all(any(e[j] for e in sample) for j in range(n))
        full=reduce(gcd,(d for S,d in minors.items() if S&mask==S),0)==all_gcd
        assert covered or not full
        sizes[f'{len(sample)} {int(covered)} {int(full)}']+=1
        misses+=int(covered and not full)
    assert sum(sizes.values())==1024 and misses>0
    return dict(index=all_gcd,samples=sum(sizes.values()),covered_but_lattice_incomplete=misses,
                by_size_covered_complete=dict(sorted(sizes.items())))

if __name__=="__main__":
    print(json.dumps(dict(fibres=check_lifts(),lattice=graph_case()),indent=2))
