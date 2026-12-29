"""Independent checks of diameter, one-step stars, and unrestricted covers.

The small-tree solver uses explicit star types and exhaustive recursive
selection, to test the structural lemma independently of the path DP.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
import json
from caterpillar import exact_layout,exact as exact_tree,validate
from exact_line import candidates,widths,check,exact

def layouts(n):
    if n==1:
        yield [(0,0)];return
    for p in range(1,n):
        def counts(size,t):
            if size==0:
                if t==0:yield ()
                return
            for j in range(t+1):
                for rest in counts(size-1,t-j):yield (j,)+rest
        for a in counts(p-1,n-p-1):
            if a>a[::-1]:continue
            yield [(x,0) for x in range(p+1)]+[(x,1) for x,z in enumerate(a,1) for _ in range(z)]

def matrix(A):
    return [[0 if i==j else abs(x-y)+a+b for j,(y,b) in enumerate(A)] for i,(x,a) in enumerate(A)]

def exact_cover(A,B,stars):
    X=matrix(A);Y=matrix(B)
    n,m=len(X),len(Y)
    atoms=list(product(range(n),range(m)))
    blocks=[(e,) for e in atoms]
    if stars:
        blocks.extend((e,f) for e,f in combinations(atoms,2) if e[0]==f[0] and Y[e[1]][f[1]]==1
                       or e[1]==f[1] and X[e[0]][f[0]]==1)
        blocks=[E for E in blocks if all(abs(A[i][0]-B[j][0])<=6 for i,j in E)]
    cover=[sum({1<<i for i,j in E}|{1<<(n+j) for i,j in E}) for E in blocks]
    support=[sum(1<<k for k,p in enumerate(cover) if p&(1<<j)) for j in range(n+m)]
    ok=[0 for _ in blocks]
    for k,E in enumerate(blocks):
        for l in range(k):
            if stars and cover[k]&cover[l]:continue
            if all(abs(X[i][a]-Y[j][b])<=1 for i,j in E for a,b in blocks[l]):
                ok[k]|=1<<l;ok[l]|=1<<k
    @lru_cache(None)
    def find(mask,R):
        if not mask:return True
        C=min((P&R for j,P in enumerate(support) if (mask>>j)&1),key=int.bit_count)
        while C:
            L=C&-C;C^=L;j=L.bit_length()-1
            if find(mask&~cover[j],R&ok[j]):return True
        return False
    return find((1<<(n+m))-1,(1<<len(blocks))-1)

def diam(A,B):
    P=max(x for x,a in A);Q=max(y for y,b in B)
    if P<Q:return diam(B,A)
    D=max(2,P-Q)
    R={(i,min(x,Q)) for i,(x,a) in enumerate(A) if not a}
    for i,(x,a) in enumerate(A):
        if a:R.add((i,min(x-1,Q)))
    for j,(y,b) in enumerate(B):
        if b:R.add((y+1,j))
    X=matrix(A);Y=matrix(B)
    assert {i for i,j in R}==set(range(len(A)))
    assert {j for i,j in R}==set(range(len(B)))
    assert all(abs(X[i][a]-Y[j][b])<=D for (i,j),(a,b) in combinations(R,2))
    return P-Q

def run(end=8):
    trees=[a for n in range(1,end+1) for a in layouts(n)]
    stats=Counter()
    for k,A in enumerate(trees):
        for B in trees[:k+1]:
            gap=diam(A,B)
            def edges(T):
                return [(x-1,x) for x,a in T if x and not a]+[(x,i) for i,(x,a) in enumerate(T) if a]
            gh,witness=exact_tree(edges(A),edges(B))
            validate(A,B,witness,2*gh)
            assert gh==exact_layout(A,B)[0]
            if gap>=2:assert 2*gh==gap
            stats['diameter_witness']+=1
            if gap>1:continue
            q=max(x for x,a in B)
            answer=exact_cover(A,B,False)
            actual=exact_cover(A,B,True) or exact_cover(A,[(q-x,a) for x,a in B],True)
            assert answer==actual==(gh<=0.5),(A,B)
            stats['unit_yes' if answer else 'unit_no']+=1
    # Explicit example falsifying an attempted removal of the exterior cases.
    X={-1000,-20,0,5,115,1200};Y={-1100,1100,85,101,*range(0,76,5)}
    assert widths(X,Y,100) is None
    witness={(-1000,1100),(1200,-1100),(-20,20),(115,85),(5,101),(5,75)}|{(0,j) for j in range(0,71,5)}
    assert check(witness,X,Y,100)
    assert check(candidates(X,Y,115,85,100,Counter()),X,Y,100)
    assert exact(X,Y)[0]==50
    return dict(stats=stats,trees=len(trees),max_order=end,large_group_example_GH=50)
if __name__=='__main__':print(json.dumps(run(),indent=2))
