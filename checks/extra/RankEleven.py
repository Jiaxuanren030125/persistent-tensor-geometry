from itertools import product, permutations, combinations
from collections import Counter
from functools import cache
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
V, A = range(12), range(3)
B = V[:6]
par = (V[::2], V[1::2])
pairs = tuple(product(*par))
C = Counter()

def around(w):
    return tuple(zip(w, w[1:]+w[:1]))

def labels(v, w):
    assert len(v)==len(w)+1 and all((i+j)%2 for i,j in zip(v,v[1:]))
    return [(a,i,j,-9 if t==a else 5)
            for i,j,t in zip(v,v[1:],w) for a in A]

def six(v,w=(0,0,1,1,2,2)):
    return labels(tuple(v)+(v[0],),w)
words = [tuple(q[(k+p)%6//2] for k in B) for q in permutations(A) for p in (0,1)]
# D[axis][i][j] bounds point[j] minus point[i], in fifths.
free = [[[0 if i==j else 99999 for j in V] for i in V] for a in A]

def add(D,req):
    if D is None: return
    E = D[:]
    for a in A:
        x = [(i,j,k) for t,i,j,k in req if t in (a,-1)]
        if not x: continue
        H = [r[:] for r in D[a]]
        for i,j,k in x: H[i][j]=min(H[i][j],k)
        for q in V:
            for r in H:
                b=r[q]
                if b>=99999: continue
                for j,d in enumerate(H[q]):
                    if d<99999 and b+d<r[j]: r[j]=b+d
            if H[q][q]<0: return
        if any(H[v][v]<0 for v in V): return
        E[a]=H
    if all(any(h[i][j]>=9 or h[j][i]>=9 for h in E) for i,j in pairs):
        return E

def rel(D,k):
    return frozenset((i,j) for i,j in product(V,repeat=2) if (i-j-k)%2==0
                     and all(h[j][i]>=-5*k for h in D))

def dag(edges):
    while edges:
        start={i for i,j in edges}
        smaller={(i,j) for i,j in edges if j in start}
        if len(smaller)==len(edges): return False
        edges=smaller
    return True

@cache
def positive(P,s):
    # R is the set of sources. L is the union of target components missing R.
    out={i:{j for u,j in P if u==i} for i in par[s]}
    ans=set()
    for bits in range(64):
        R={i for i in out if bits >> (i//2) & 1}
        links=[out[i]&out[j] for i in R for j in out.keys()-R]
        bad=R.copy()
        while True:
            n=len(bad)
            for z in links:
                if bad & z: bad.update(z)
            if len(bad)==n: break
        ans.update((i,j) for i in R for j in out[i]-bad)
    assert not any(i==j for i,j in ans)
    return ans
# ordered = 0 for one block, 1 or 2 to identify the earlier six-cycle.

def cert(D,ordered):
    def b(i): return int(i//6!=ordered-1) if ordered else 0
    P=frozenset((i,j) for i,j in rel(D,2) if b(i)>=b(j))
    E={(i,j) for i,j in rel(D,1) if b(i)==b(j)}
    T=P & {(i,k) for i,j in E for h,k in E if j==h}
    for s in (0,1):
        K=frozenset(e for e in P if e[0]%2==s)
        if dag((K&T)-positive(K,s)): return 'cut'
    Z=rel(D,3)
    solo=[(i,j) for i,j in T if i!=j and not any(
        x!=i and y!=j and (i,y) in P and (x,j) in P for x,y in P)]
    for q,r in combinations(solo,2):
        if (q[0]-r[0])%2==0: continue
        def safe(i,j,h,l,source):
            if (i,h) in E and (h,j) in E and (j,l) in E: return False
            if b(i)<b(l) or (i,l) not in Z: return True
            if source:
                return not any(a==h and y!=l and (i,y) in Z for a,y in P)
            return not any(y==j and a!=i and (a,l) in Z for a,y in P)
        if not any(safe(*q,*r,d) and safe(*r,*q,d) for d in (0,1)): continue
        if dag({((i,j),(j,k)) for i,j in E for h,k in E
                if j==h and (i,k) not in (q,r)}): return 'erase'

def twelve():
    for w in product(A,repeat=12):
        if any(w.count(a)!=4 for a in A): continue
        if any(len({w[i-2],w[i-1],w[i]})==3 for i in V): continue
        D=add(free,labels(tuple(V)+(0,),w))
        assert D
        z=cert(D,False)
        assert z,w
        C['twelve '+z]+=1

def ordered(D):
    if D is None: return
    dirs={i//6 for i,j in rel(D,1) if i//6!=j//6} or {0}
    verdicts=[cert(D,t+1) for t in dirs]
    if all(verdicts):
        C['ordered nodes']+=1
        for z in verdicts: C['ordered '+z]+=1
        return
    pending=[]
    for i,j in pairs:
        if any(h[i][j]<=-9 or h[j][i]<=-9 for h in D): continue
        pending.append([(a,u,v,-9) for u,v in ((i,j),(j,i)) for a in A
                        if D[a][v][u]>=9])
    assert pending
    for t in min(pending,key=len): ordered(add(D,[t]))

def disjoint():
    X=[(i,j) for i in B for j in V[6:] if (i-j)%2]
    for w in words:
        if w[0]!=0: continue
        D=add(free,six(B)+six(V[6:],w))
        assert D
        ordered(D)
        for (i,j),(v,u) in product(X,repeat=2):
            if (u-j)%6+(i-v)%6!=4: continue
            for a,b in product(A,repeat=2):
                F=add(D,labels((i,j),(a,))+labels((u,v),(b,)))
                if F is not None:
                    z=cert(F,False)
                    assert z,(w,i,j,u,v,a,b)
                    C['both '+z]+=1

def projection(D,s,K):
    C['projection calls']+=1
    good=positive(K,s)
    for t in permutations(par[s],3):
        if t[0]!=min(t): continue
        if any((i,j) not in K or (i,j) in good or
               max(h[j][i] for h in D)<18 for i,j in around(t)): continue
        C['potential bad triple']+=1
        for mid in permutations(par[1-s],3):
            v=tuple(y for pair in zip(t,mid) for y in pair)
            for perm in permutations(A):
                assert not add(D,six(v,tuple(p for p in perm for _ in (0,1))))

def project_full(D,s):
    projection(D,s,frozenset(e for e in rel(D,2) if e[0]%2==s))

def last(D,x,m):
    s=x%2
    E=rel(D,1)
    assert m in (10,11) and x>=m
    # Paths with x on a cycle.
    for a,b in permutations(set(par[s])-{x},2):
        for c,d,e in permutations(par[1-s],3):
            v=(x,c,a,d,b,e)
            if not set(around(v))<=E: continue
            for w in words:
                F=add(D,six(v,w))
                if F:
                    C['extra cycle']+=1
                    project_full(F,s)
    anchors=(0,2,4) if s==0 else (1,7,9)
    both=[]
    for src in (0,1):
        req=[(x,j) if src else (j,x) for j in anchors]
        force=[(-1,i,j,10) for i,j in req]
        both+=force
        F=add(D,force)
        if F:
            for n in range(1,13-m):
                for y in range((s+n)%2,m,2):
                    v=((x,y) if n==1 else (x,21-x,y))
                    if src: v=v[::-1]
                    for w in product(A,repeat=n):
                        assert not add(F,labels(v,w))
        for miss in req:
            K={e for e in rel(D,2) if e[0]%2==s and e[src]!=x and e!=miss}
            projection(D,s,frozenset(K|{(x,x)}))
    assert not add(D,both)

def irregular():
    D=add(free,six(B))
    for r in range(7):
        for t in par[r%2][:3]:
            v=tuple(range(6,6+r))+(t,)
            x=v[0]
            req=[(a,1,x,(5,8,8)[a]) for a in A]
            for w in product(A,repeat=r):
                F=add(D,labels(v,w)+req)
                for bad,far in product((1,2),A):
                    C['path tried']+=1
                    J=add(F,[(bad,1,x,1),(far,1,x,-9)])
                    if J:
                        C['path '+str(r)]+=1
                        assert 4<=r<=6
                        for s in (0,1):
                            if 10+s<6+r: project_full(J,s)
                            else: last(J,10+s,6+r)

twelve()
disjoint()
irregular()
for name in sorted(C): print(name, C[name])
print("PASS")
