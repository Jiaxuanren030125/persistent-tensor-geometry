"""Seeded regression of the alternating-window construction and splitting masks."""
from pathlib import Path
from random import Random
from itertools import product
from functools import lru_cache
from collections import Counter
from math import gcd
import json
rng=Random(20261229)
def shift(p,t):
    return (p[0]+t,p[1]+t)
def inside(p,x):
    if x is None:return False
    return all(lo<=v<hi for v,lo,hi in zip(p,x[0],x[1]))
def random_pair(r):
    M=[]
    N=[]
    for i in range(r):
        p=tuple(rng.randrange(-5,8) for j in range(2))
        q=tuple(a+rng.randrange(3,30)for a in p)
        M.append((p,q))
        N.append(tuple(tuple(a+rng.randrange(-1,2)for a in v) for v in [p,q]))
    for _ in range(2):
        p=tuple(rng.randrange(-5,8)for j in range(2))
        M.append(None)
        N.append((p,(p[0]+rng.randrange(1,3),p[1]+rng.randrange(3,20))))
    return M,N
def single(r,rep):
    X=random_pair(r)
    @lru_cache(None)
    def fibre(d,p):
        return frozenset(i for i,u in enumerate(X[d])if inside(p,u))
    def arrow(d,p,q):
        return fibre(d,p)&fibre(d,q)
    A=[2*((r+1)//2),2*(r//2)+1]
    B=max(A[0],A[1]-1)
    E=sum(A)+B
    assert E==3*r+1+r%2
    count=Counter()
    @lru_cache(None)
    def window(p):
        arr=[arrow(j%2,shift(p,-j),shift(p,j))for j in range(r+2)]
        assert all(b<=a for a,b in zip(arr,arr[1:]))
        j=next(j for j in range(r+1) if arr[j]==arr[j+1])
        radii=[j+(j%2!=d)for d in range(2)]
        count['windows']+=1
        if j:count['noninitial']+=1
        if arr[j]:count['nonzero']+=1
        return radii,arr[j]
    def observe(d,p,t,v):
        radius,slots=window(p)
        assert all(a<=b for a,b in zip(t,shift(p,-radius[d])))
        assert all(a<=b for a,b in zip(shift(p,radius[1-d]),v))
        return slots&fibre(d,t)&fibre(1-d,v)
    for _ in range(rep):
        t=tuple(rng.randrange(-10,15) for j in range(2))
        u=tuple(a+rng.randrange(6)for a in t)
        for d in range(2):
            p,q=shift(t,A[d]),shift(u,A[d])
            z=shift(q,B)
            assert observe(d,p,t,shift(u,E))==observe(d,z,t,shift(u,E))==observe(d,q,t,shift(u,E))
            f=observe(d,p,t,shift(t,E))
            g=observe(1-d,shift(t,E+A[1-d]),shift(t,E),shift(t,2*E))
            assert f&g==arrow(d,t,shift(t,2*E))
            count['naturality_and_return']+=1
            if f&g:count['positive_return']+=1
    return count
def cyclic_masks(h,c):
    # Exponent d_j in the j-th split factor, sigma(E_j)=E_{j-1}.
    # If only u factors are visible, each orbit repeats with period u.
    count=Counter()
    for u in range(1,h+1):
        if h%u:continue
        for a in range(h):
            for d in (-1,1):
                seq=[(a+j*d)%h for j in range(u)]
                success=all((seq[(i+1)%u]-seq[i]-d)%h==0 for i in range(u))
                assert success==(u==h)
                count['twisted_tests']+=1
        P=(4*c+1)*h
        D=(h-1)*c
        assert len({k%P for k in range(-2*D,2*D+1)})==4*D+1
        count['injections']+=1
    return count
def partitions(n,b=1):
    if not n:yield ()
    else:
        for i in range(b,n+1):
            for p in partitions(n-i,i):yield (i,)+p
def mask_cost(part):
    n=sum(part)
    # Dijkstra on the cyclic residues with letters ±r_j, cost r_j.
    best=[0]+[10**6]*(n-1)
    for _ in range(n):
        for j in range(n):
            for r in part:
                for d in (-1,1):
                    z=(j+d*r)%n
                    best[z]=min(best[z],best[j]+r)
    assert (best[1]<10**6)==(gcd(*part)==1)
    assert (best[1]==1)==(1 in part)
    if part==(2,3):assert best[1]==4
    return best[1]
if __name__=='__main__':
    stats=Counter()
    for r in range(6):
        for _ in range(30):stats.update(single(r,135))
    for h,c in product(range(2,28),(1,3,5,13)):
        stats.update(cyclic_masks(h,c))
    for n in range(2,15):
        for partition in partitions(n):
            mask_cost(partition);stats['partitions']+=1
    txt=json.dumps(stats,sort_keys=True,indent=2)+'\n'
    dest=Path(__file__).with_name('windows.json')
    if dest.exists():assert dest.read_text(encoding='utf8')==txt
    else:dest.write_text(txt,encoding='utf8')
    print(txt)
