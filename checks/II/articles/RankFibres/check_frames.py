"""Finite arithmetic checks on the five-dimensional clustering transfer.
The frame experiment uses an exact prime-field rank check. Every nonzero
minor modulo p gives a nonzero integer minor for its chosen lift, so generic
upper-rank requirements checked in this way also hold in characteristic 0.
"""
from itertools import combinations, product
from random import Random

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

p=1000000007
rng=Random(9483)

def rref(rows):
    A=[list(v) for v in rows]
    i=0
    for j in range(5):
        h=next((a for a in range(i,len(A)) if A[a][j]%p),None)
        if h is None:continue
        A[i],A[h]=A[h],A[i]
        w=pow(A[i][j],-1,p)
        A[i]=[x*w%p for x in A[i]]
        for h,row in enumerate(A):
            if h!=i and row[j]:
                A[h]=[(x-row[j]*y)%p for x,y in zip(row,A[i])]
        i+=1
    return tuple(tuple(v) for v in A[:i])

def ann(rows):
    A=rref(rows)
    piv=[next(i for i,x in enumerate(row) if x) for row in A]
    U=[]
    for j in range(5):
        if j in piv:continue
        v=[0]*5;v[j]=1
        for i,k in enumerate(piv):v[k]=-A[i][j]%p
        U.append(v)
    return rref(U)

def subspaces():
    A=[tuple(rng.randrange(20000) for _ in range(5)) for _ in range(5)]
    assert len(rref(A))==5
    B=A[1:]
    P=[ann([A[0]])]+[ann([tuple(x+y for x,y in zip(A[0],b))]) for b in B]
    P.extend(ann(C) for i in range(1,5) for C in combinations(B,i))
    # W_*, W_0,..., W_3 are the line markers.
    # For each root state u use permutation along the path 0,..,u.
    fixed=[A[0]]+[tuple(x+y for x,y in zip(A[0],b)) for b in B[1:]]
    for u in range(4):
        sigma=[u]+[j-1 if j<=u else j for j in range(1,4)]
        for t in range(4):
            moving=[b for j,b in enumerate(B) if sigma[j]<=t]
            assert len(rref(fixed+moving))==4+int(u<=t)
    return P

def test_frames(m):
    As={()}
    checks=0
    for h in range(m):
        spaces=subspaces()
        additions=set()
        for U in As:
            for W in spaces:
                Z=rref(U+W)
                assert len(Z)==min(len(U)+len(W),5)
                checks+=1
                if len(Z)<5:additions.add(Z)
        As.update(additions)
    return checks

def test_metric():
    # Verify the full 3-by-3 coverage family, all nonempty choices of facilities.
    cases=0
    for edges in product([1,3],repeat=9):
        A=[[0 if i==j else 2 for j in range(6)] for i in range(6)]
        for i,j in product(range(3),repeat=2):
            A[i][3+j]=A[3+j][i]=edges[i*3+j]
        for i,j in product(range(6),repeat=2):
            assert max(abs(A[i][a]-A[j][a]) for a in range(6))==A[i][j]
        for n in range(1,4):
            for F in combinations(range(3,6),n):
                reached=sum(any(A[i][j]==1 for j in F) for i in range(3))
                assert sum(min(A[i][j] for j in F) for i in range(3))==9-2*reached
                cases+=1
    return cases

if __name__=='__main__':
    print("Generic frame dimension checks",test_frames(6))
    print("Root indicator checks",6*16)
    print("Facility choices over the full three-by-three coverage family",test_metric())
    print("PASS. These finite tests do not prove hardness.")
