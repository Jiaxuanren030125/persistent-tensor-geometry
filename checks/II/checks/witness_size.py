"""Independent small finite tests for the common-generator construction (stdlib).

All F2 linear maps are tuples of images of the ordered bit basis.
No random sampling. The product tests are finite checks, not proofs.
"""
from collections import deque
from heapq import heappop, heappush
from itertools import product
from pathlib import Path
import json

def apply(T,x):
    z=0
    while x:
        i=x & -x
        z ^= T[i.bit_length()-1]
        x ^= i
    return z

def paircost(A,B):
    """Lexicographically least partial matching at minimal integer cost."""
    possible=[]
    def extend(j,used,lst,cost):
        if j==len(A):
            c=max([cost]+[d-b for i,(b,d) in enumerate(B) if i not in used])
            possible.append((c,tuple(lst)))
            return
        b,d=A[j]
        extend(j+1,used,lst+[-1],max(cost,d-b))
        for i,(p,q) in enumerate(B):
            if i not in used:
                extend(j+1,used|{i},lst+[i],max(cost,2*abs(p-b),2*abs(q-d)))
    extend(0,set(),[],0)
    return min(possible)

def full_group(r):
    eye=tuple(1<<i for i in range(r))
    rot=tuple(1<<((i+1)%r) for i in range(r))
    add=list(eye);add[1]^=1;add=tuple(add)
    nxt={eye}; queue=deque(nxt)
    while queue:
        t=queue.popleft()
        for u in (rot,add):
            v=tuple(apply(t,i) for i in u)
            if v not in nxt:
                queue.append(v);nxt.add(v)
    expected=1
    for j in range(r):expected*=2**r-2**j
    assert len(nxt)==expected
    if r==4:
        subspaces=[(0,1,2,3),(0,4,8,12),(0,5,10,15),
                   (0,9,2,11),(0,1,6,7)]
        stabilizer=[t for t in nxt if all({apply(t,b) for b in sp}==set(sp) for sp in subspaces)]
        assert stabilizer==[eye]
    return len(nxt)

def lift(family):
    """Double all grades and match costs, so all comparisons are integral."""
    n=len(family)
    bas=[(v,j,2*b,2*d) for v,X in enumerate(family) for j,(b,d) in enumerate(X)]
    D=len(bas)
    idx={(v,j):h for h,(v,j,_,_) in enumerate(bas)}
    eye=tuple(1<<i for i in range(D)); allvec=range(1<<D)
    dist=[[0]*n for _ in family]
    maps={};real={};records=[]
    for i in range(n):
        for j in range(i):
            e,match=paircost(family[i],family[j])
            dist[i][j]=dist[j][i]=e
            F=[0]*D;G=[0]*D
            for a,b in enumerate(match):
                if b<0:continue
                x,y=idx[i,a],idx[j,b]
                if bas[y][2]<=bas[x][2]+e<bas[y][3]:F[x]=1<<y
                if bas[x][2]<=bas[y][2]+e<bas[x][3]:G[y]=1<<x
            # The endpoint matrices need not be invertible.
            def shear(F,G):
                return tuple(b ^ f ^ g ^ apply(F,g) for b,f,g in zip(eye,F,G,strict=True))
            T,R=shear(F,G),shear(G,F)
            assert all(apply(R,apply(T,x))==x and apply(T,apply(R,x))==x for x in allvec)
            maps[i,j]=T;maps[j,i]=R;real[i,j]=F;real[j,i]=G
            records.append([i,j,e,match])
    assert all(dist[i][k]<=dist[i][j]+dist[j][k] for i,j,k in product(range(n),repeat=3))
    B=[[a+dist[v][i] for i,j,a,d in bas] for v in range(n)]
    R=[[d if i==v else B[v][x] for x,(i,j,a,d) in enumerate(bas)] for v in range(n)]
    def grade(v,x,table):
        return max((table[v][l] for l in range(D) if (x>>l)&1),default=-1)
    def active(v,t):
        return sum(1<<l for l in range(D) if B[v][l]<=t<R[v][l])
    vector_tests=additions=0
    for (i,j),T in maps.items():
        e=dist[i][j]
        for x in allvec:
            y=apply(T,x)
            assert abs(grade(i,x,B)-grade(j,y,B))<=e
            assert abs(grade(i,x,R)-grade(j,y,R))<=e
            for t in range(grade(i,x,B),max(R[i])+2):
                assert (y & active(j,t+e))==(apply(real[i,j],x&active(i,t)) & active(j,t+e))
                a=apply(real[i,j],x&active(i,t)) & active(j,t+e)
                assert (apply(real[j,i],a)&active(i,t+2*e))==(x&active(i,t)&active(i,t+2*e))
                vector_tests+=1
        table=[apply(T,x) for x in allvec]
        grades1=[grade(i,x,B) for x in allvec]
        grades2=[grade(j,x,B) for x in allvec]
        for u,v in product(allvec,repeat=2):
            assert table[u]^table[v]==table[u^v]
            assert abs(max(grades1[u],grades1[v])-max(grades2[table[u]],grades2[table[v]]))<=e
            additions+=1
    kill_count=0
    # Transport every local death and auxiliary relation by all possible walks.
    for i in range(n):
        for j,b in enumerate(R[i]):
            root=(i,1<<j)
            d={root:0};q=[(0,root)]
            while q:
                k,(v,x)=heappop(q)
                if d[v,x]!=k:continue
                assert grade(v,x,R)<=b+k
                for w in range(n):
                    if w==v:continue
                    y=apply(maps[v,w],x);new=k+dist[v][w]
                    if new<d.get((w,y),10**20):
                        d[w,y]=new
                        heappush(q,(new,(w,y)))
            count=[0]*n
            for (v,x),k in d.items():
                count[v]+=1
                for w in range(n):
                    if w!=v:assert abs(d[w,apply(maps[v,w],x)]-k)<=dist[v][w]
            assert min(count)==max(count)
            kill_count+=len(d)
    return dict(modules=family,generators=D,pair_data_twice_distance=records,
                vector_checks=vector_tests,addition_columns_checked=additions,states_for_killing_columns=kill_count)

if __name__=='__main__':
    results=[lift(x) for x in (
        [[(0,9),(2,7)],[(1,8),(2,4)],[(2,10),(1,6)],[]],
        [[(0,5),(1,6)],[(1,6),(2,7)],[(0,7),(3,5)],[(1,9),(0,2)]],
        [[(0,6)],[(2,8)],[(1,2),(3,9)],[(0,5),(0,8)]],
        [[(1,6)],[(1,6)],[(1,4)],[(0,5)]])]
    out=dict(examples=results,full_linear_group_orders_F2=[full_group(r) for r in (2,3,4)],
             stabilizer_of_five_markers_rank4=1)
    print(json.dumps(out,indent=2))
