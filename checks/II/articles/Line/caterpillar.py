"""Exact Gromov–Hausdorff for unweighted caterpillar vertex sets.

Public entry point exact(X,Y) accepts two edge-list trees with vertices
numbered consecutively starting at zero. [] encodes a single vertex.
Input families and certificates are finite. No external dependencies.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import sys

def layout(edges):
    n=len(edges)+1
    adj=[[] for _ in range(n)]
    for x,y in edges:
        if min(x,y)<0 or max(x,y)>=n:raise ValueError('vertex outside 0..n-1')
        adj[x].append(y);adj[y].append(x)
    def far(x):
        q=deque([x]);seen={x:None}
        while q:
            v=q.popleft()
            for w in adj[v]:
                if w not in seen:
                    seen[w]=v;q.append(w)
        if len(seen)!=n:raise ValueError('disconnected tree')
        return v,seen
    f,_=far(0);g,parent=far(f);path=[]
    while g is not None:
        path.append(g);g=parent[g]
    labels=[None]*n
    for j,v in enumerate(path):labels[v]=(j,0)
    for v in range(n):
        if labels[v] is not None:continue
        if len(adj[v])!=1 or labels[adj[v][0]] is None or labels[adj[v][0]][1]:
            raise ValueError('not a caterpillar')
        labels[v]=(labels[adj[v][0]][0],1)
    return labels

def compatible(e,f):
    x,a,y,b=e
    z,c,t,d=f
    return abs(abs(x-z)+a+c-abs(y-t)-b-d)<=1

def summary(e):
    x,a,y,b=e
    return (y-x,a-b)

def vertices(pattern):
    return {(x,0,a) for x,a,y,b in pattern}|{(y,1,b) for x,a,y,b in pattern}

def one_direction(A,B):
    """Partition the two lists into admissible stars, with the target oriented."""
    P=max(x for x,a in A);Q=max(y for y,b in B)
    # Path position comes first in each vertex type.
    avail=defaultdict(list)
    for j,(x,a) in enumerate(A):avail[x,0,a].append(j)
    for j,(y,b) in enumerate(B):avail[y,1,b].append(j)
    classes=sorted(avail); index={u:j for j,u in enumerate(classes)}
    blocks=defaultdict(list); usage={}
    def register(pattern):
        ids={index[v] for v in vertices(pattern)}
        for k in ids:blocks[k].append(pattern)
        usage[pattern]=tuple(sorted(ids))
    atoms=[]
    at=defaultdict(list)
    for x,a in sorted(set(A)):
        for y,b in sorted(set(B)):
            if abs(x-y)>6:continue
            # Eccentricities differ by at most the distortion of a correspondence.
            if abs(max(x,P-x)+a-max(y,Q-y)-b)>1:continue
            e=(x,a,y,b)
            register((e,))
            at[x,0,a].append(e);at[y,1,b].append(e)
    for (u,side,w),E in at.items():
        for e,f in combinations(E,2):
            i=0 if side else 2
            if abs(e[i]-f[i])+e[i+1]+f[i+1]==1:register((e,f))
    counts=tuple(len(avail[v]) for v in classes)
    before=sys.getrecursionlimit()
    @lru_cache(None)
    def dp(outstanding,recent,old):
        h=next((k for k,z in enumerate(outstanding) if z>0),None)
        if h is None:return ()
        pos=classes[h][0]
        previous=set(old); live=set()
        for e in recent:
            if min(e[0],e[2])<pos-7:previous.add(summary(e))
            else:live.add(e)
        for T in blocks[h]:
            if not all(outstanding[z]>0 for z in usage[T]):continue
            if any(not compatible(e,f) for e in T for f in live):continue
            if any(abs(d-d2+w+w2)>1 for d,w in previous for d2,w2 in map(summary,T)):continue
            rem=list(outstanding)
            for z in usage[T]:rem[z]-=1
            nxt=dp(tuple(rem),frozenset(live|set(T)),frozenset(previous))
            if nxt is not None:return (T,)+nxt
        return None
    try:
        sys.setrecursionlimit(max(before,4*(len(A)+len(B))+100))
        sol=dp(counts,frozenset(),frozenset())
    finally:
        sys.setrecursionlimit(before)
    if sol is None:return None
    E=set()
    for pattern in sol:
        assignment={z:avail[z].pop() for z in sorted(vertices(pattern))}
        for x,a,y,b in pattern:E.add((assignment[x,0,a],assignment[y,1,b]))
    return E

def distance(A,i,j):
    if i==j:return 0
    x,a=A[i];y,b=A[j]
    return abs(x-y)+a+b

def validate(A,B,R,budget):
    assert {x for x,y in R}==set(range(len(A))) and {y for x,y in R}==set(range(len(B)))
    assert all(abs(distance(A,x,z)-distance(B,y,t))<=budget for (x,y),(z,t) in combinations(R,2))

def exact_layout(A,B):
    P=max(x for x,a in A);Q=max(y for y,b in B)
    if P<Q:
        val,E=exact_layout(B,A)
        return val,{(y,x) for x,y in E}
    oriented=(B,[(Q-y,b) for y,b in B])
    for C in oriented:
        if Counter(A)==Counter(C):
            X=sorted(range(len(A)),key=A.__getitem__);Y=sorted(range(len(B)),key=C.__getitem__)
            return Fraction(0),set(zip(X,Y))
    if P-Q<=1:
        for C in oriented:
            R=one_direction(A,C)
            if R is not None:
                validate(A,B,R,1)
                return Fraction(1,2),R
    U={x:i for i,(x,a) in enumerate(A) if a==0}
    V={y:j for j,(y,b) in enumerate(B) if b==0}
    R={(i,V[min(x-a,Q)]) for i,(x,a) in enumerate(A)}
    R|={(U[y+1],j) for j,(y,b) in enumerate(B) if b}
    D=max(P-Q,2)
    validate(A,B,R,D)
    return Fraction(D,2),R

def exact(X,Y):
    return exact_layout(layout(X),layout(Y))
