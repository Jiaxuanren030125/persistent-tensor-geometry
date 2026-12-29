"""Exact reference witness algorithm for the factor-28 planar bound in REPORT.md.

Coordinates are distinct integer pairs. For rational coordinates multiply by a common
denominator on both sides. Use mode "corr", "bij", or "mass". For "mass" include two
lists of positive integer masses of equal sum. Rational probabilities can be converted
by clearing a common denominator. Witnesses are dictionaries {(i,j): integer flow};
in "corr" only the support matters. Return also the successful threshold (a,b) meaning
sqrt(a)-sqrt(b), whose half is the conventional distance threshold.

No floating point and no external packages. This is a reference implementation
with deliberately simple graph algorithms and exhaustive small-instance tests.
"""
from collections import defaultdict, deque, Counter
from functools import cmp_to_key, lru_cache
from itertools import combinations, product
from math import isqrt


def sign(n):
    return (n > 0) - (n < 0)


def sr(a,b,c):
    """Sign of a + b * sqrt(c), c nonnegative."""
    if not c or not b:
        return sign(a)
    if not a or sign(a)==sign(b):
        return sign(b)
    return sign(a) * sign(a*a-b*b*c)


def sr2(a,b,c,d,e):
    """Sign of a + b * sqrt(c) + d * sqrt(e)."""
    s=sr(a,b,c)
    if not d or not e:
        return s
    if not s or s==sign(d):
        return sign(d)
    return s*sr(a*a+b*b*c-d*d*e,2*a*b,c)


def rootgap(x,y):
    return max(x,y),min(x,y)


@lru_cache(maxsize=200000)
def compare(x,y,k=1,l=1):
    """Compare k*rootgap(x) with l*rootgap(y), k,l nonnegative integers."""
    a,b=x
    c,d=y
    return sr2(k*k*(a+b)-l*l*(c+d),-2*k*k,a*b,2*l*l,c*d)


def leq_form(u,v,P,scale,t,k=1,l=1):
    """|u+v*sqrt(P)| <= (k/l) * sqrt(scale) * t, t a nonnegative rootgap."""
    c,d=t
    h=k*k*scale
    return sr2(l*l*(u*u+v*v*P)-h*(c+d),2*l*l*u*v,P,2*h,c*d) <= 0


def table(x):
    return [[(a-c)**2+(b-d)**2 for c,d in x] for a,b in x]


def worst(dx,dy,R):
    """Exact distortion in rootgap form."""
    v=(0,0)
    for (i,j),(k,l) in combinations(R,2):
        w=rootgap(dx[i][k],dy[j][l])
        if compare(v,w)<0:
            v=w
    return v


def covered(nx,ny,edges):
    edges=sorted(edges)
    a=set()
    b=set()
    ans={}
    for i,j in edges:
        if i not in a or j not in b:
            a.add(i)
            b.add(j)
            ans[i,j]=1
    if len(a)==nx and len(b)==ny:
        return ans


def transport(rows,cols,edges):
    """Integral max flow. rows and cols are maps from original indices to masses."""
    n=sum(rows.values())
    if n!=sum(cols.values()):
        return None
    start,end=(-1,-1),(-2,-2)
    adj=defaultdict(list)
    cap=defaultdict(int)
    def arc(x,y,c):
        adj[x].append(y)
        adj[y].append(x)
        cap[x,y]=c
    for i,h in rows.items():
        arc(start,(0,i),h)
    for j,h in cols.items():
        arc((1,j),end,h)
    pairs=sorted(set(edges))
    for i,j in pairs:
        arc((0,i),(1,j),n)
    total=0
    while total<n:
        prev={start:None}
        queue=deque([start])
        while queue and end not in prev:
            u=queue.popleft()
            for v in adj[u]:
                if v not in prev and cap[u,v]>0:
                    prev[v]=u
                    queue.append(v)
        if end not in prev:
            return None
        path=[]
        v=end
        while v!=start:
            u=prev[v]
            path.append((u,v))
            v=u
        d=min(cap[u,v] for u,v in path)
        for u,v in path:
            cap[u,v]-=d
            cap[v,u]+=d
        total+=d
    return {(i,j):cap[(1,j),(0,i)] for i,j in pairs if cap[(1,j),(0,i)]}


def pick_plans(options,compatible):
    """One support per block or directed source. Pairwise conflicts by exact 2-SAT."""
    candidates=[p for pair in options for p in pair]
    n=len(candidates)
    g=[[] for _ in range(n)]
    rev=[[] for _ in range(n)]
    def arc(x,y):
        g[x].append(y)
        rev[y].append(x)
    def forbid(x,y):
        arc(x,y^1)
        arc(y,x^1)
    for k,S in enumerate(candidates):
        if not S or any(not compatible(x,y) for x,y in combinations(S,2)):
            forbid(k,k)
            continue
        for l in range(k-k%2):
            T=candidates[l]
            if T and any(not compatible(x,y) for x in S for y in T):
                forbid(k,l)
    # Iterative Kosaraju.
    done=set()
    order=[]
    for i in range(n):
        if i in done:
            continue
        stack=[i]
        while stack:
            v=stack.pop()
            if v<0:
                order.append(~v)
            elif v not in done:
                done.add(v)
                stack.append(~v)
                stack.extend(w for w in g[v] if w not in done)
    comp=[-1]*n
    c=0
    for u in reversed(order):
        if comp[u]>=0:
            continue
        stack=[u]
        while stack:
            v=stack.pop()
            if comp[v]<0:
                comp[v]=c
                stack.extend(rev[v])
        c+=1
    ans={}
    for k in range(0,n,2):
        if comp[k]==comp[k+1]:
            return None
        p=candidates[k+int(comp[k+1]>comp[k])]
        assert p is not None
        ans.update(p)
    return ans


def frame(points,dists,a,b,Y2,target):
    """Coordinates use common factor 2*D*D'^2. Each height is (u,v) in Q[sqrt(P)]."""
    dx=points[b][0]-points[a][0]
    dy=points[b][1]-points[a][1]
    q,h=[],[]
    for i,(x,y) in enumerate(points):
        q.append((dists[i][a]-dists[i][b])*Y2)
        cross=dx*(y-points[a][1])-dy*(x-points[a][0])
        h.append((0,2*cross) if target else (2*cross*Y2,0))
    return q,h


def endpoint_data(z,P):
    q,h=z
    def envelope(s,c):
        best=None
        for p,(u,v) in zip(q,h):
            a,b=s*u-abs(p-c),s*v
            if best is None or sr(a-best[0],b-best[1],P)>0:
                best=a,b
        return best
    return envelope


def predictions(z,w,P,scale,t):
    q,h=z
    r,k=w
    A=endpoint_data(z,P)
    B=endpoint_data(w,P)
    gates=[]
    allowed=[]
    for p,(u,v) in zip(q,h):
        gate=[j for j,y in enumerate(r) if leq_form(p-y,0,P,scale,t,27,20)]
        gates.append(gate)
        top,topr=B(1,p)
        choices=[]
        for s in [-1,1]:
            a,b=A(s,p)
            t0,t1=top-a+s*u,topr-b+s*v
            choices.append([j for j in gate if leq_form(k[j][0]-t0,k[j][1]-t1,P,scale,t,33,5)])
        allowed.append(choices)
    return gates,allowed


def quotas(gates,rows,cols,q,r,h,P,scale,t,counts):
    """Sorted quotas and orientation-independent central targets."""
    xs=sorted(range(len(rows)),key=q.__getitem__)
    ys=sorted(range(len(cols)),key=r.__getitem__)
    rank={j:k for k,j in enumerate(ys)}
    end=list(range(len(cols)))
    central={}
    for i,G in enumerate(gates):
        lo,hi=min(G,key=h.__getitem__),max(G,key=h.__getitem__)
        def close(j,k,b,c):
            return leq_form(h[j][0]-h[k][0],h[j][1]-h[k][1],P,scale,t,b,c)
        if close(lo,hi,66,5):
            counts["narrow"]+=1
            continue
        counts["wide"]+=1
        a,b=min(rank[j] for j in G),max(rank[j] for j in G)
        end[a]=max(end[a],b)
        central[i]={j for j in G if close(lo,j,159,20) and close(hi,j,159,20)}
        counts["central_edges"]+=len(central[i])
    blocks=[]
    start=0
    while start<len(end):
        k=start
        last=end[start]
        while k<=last:
            last=max(last,end[k])
            k+=1
        blocks.append(ys[start:last+1])
        start=last+1
    counts["blocks"]+=len(blocks)
    x=0
    remaining=rows[xs[x]]
    out=[]
    for block in blocks:
        need=sum(cols[j] for j in block)
        quota={}
        while need:
            i=xs[x]
            delta=min(remaining,need)
            quota[i]=delta
            need-=delta
            remaining-=delta
            if not remaining:
                x+=1
                if x<len(xs):
                    remaining=rows[xs[x]]
        out.append((quota,{j:cols[j] for j in block}))
    assert x==len(xs)
    return out,central
def solve(X,Y,mode="bij",rows=None,cols=None,counts=None):
    """Return (successful threshold, explicitly checked witness), reversing inputs if needed."""
    if counts is None:
        counts=Counter()
    assert all(len(Z)==len(set(Z)) and len(Z) and all(type(a)==int and type(b)==int for a,b in Z) for Z in [X,Y])
    assert mode in ("corr","bij","mass")
    nx,ny=len(X),len(Y)
    if mode=="mass":
        assert all(type(v)==int and v>0 for v in list(rows)+list(cols))
        assert nx==len(rows) and ny==len(cols) and sum(rows)==sum(cols)
    else:
        assert mode=="corr" or nx==ny
        rows=[1]*nx
        cols=[1]*ny
    dx,dy=table(X),table(Y)
    D2=max(map(max,dx))
    if max(map(max,dy))>D2:
        t,R=solve(Y,X,mode,cols,rows,counts)
        return t,{(j,i):h for (i,j),h in R.items()}
    def cover(edges):
        if mode=="corr":
            return covered(nx,ny,edges)
        return transport(dict(enumerate(rows)),dict(enumerate(cols)),edges)
    if D2==0:
        return (0,0),cover([(0,0)])
    ia,ib=next((i,j) for i in range(nx) for j in range(i) if dx[i][j]==D2)

    def attempt(t):
        counts["trials"]+=1
        if compare((D2,0),t,1,28)<=0:
            counts["large"]+=1
            return cover(product(range(nx),range(ny)))
        def compatible(x,y):
            i,j=x
            k,l=y
            return compare(rootgap(dx[i][k],dy[j][l]),t,1,28)<=0
        for ja,jb in product(range(ny),repeat=2):
            E2=dy[ja][jb]
            if E2==0 or compare(rootgap(D2,E2),t)>0:
                continue
            counts["frames"]+=1
            z=frame(X,dx,ia,ib,E2,False)
            w=frame(Y,dy,ja,jb,E2,True)
            P=D2*E2
            scale=4*D2*E2*E2
            if t[0]==t[1]:
                counts["zero"]+=1
                assert E2==D2
                for s in [1,-1]:
                    edges=[(i,j) for i,j in product(range(nx),range(ny)) if
                           z[0][i]==w[0][j] and z[1][i][0]==s*w[1][j][1]*D2]
                    R=cover(edges)
                    if R:
                        assert compare(worst(dx,dy,R),t)==0
                        return R
                continue

            high=None
            for side,F in enumerate((z,w)):
                for idx,(u,v) in enumerate(F[1]):
                    assert not u*v
                    if (u*u+v*v*P)*100**2>=31**2*D2*scale:
                        high=(side,idx)
            if high is not None:
                side,k=high
                counts["tall"]+=1
                ds,do=(dy,dx) if side else (dx,dy)
                src,tgt=((ja,jb),(ia,ib)) if side else ((ia,ib),(ja,jb))
                net=[]
                for j in range(len(do)):
                    if any(compare(rootgap(ds[k][a],do[j][b]),t)>0 for a,b in zip(src,tgt)):
                        continue
                    if all(compare((do[j][l],0),t,256,1)>0 for l in net):
                        net.append(j)
                for j in net:
                    anchors=[*zip(src,tgt),(k,j)]
                    edges=[(b,a) if side else (a,b)
                          for a,b in product(range(len(ds)),range(len(do))) if
                          all(compare(rootgap(ds[a][c],do[b][d]),t,256,257)<=0 for c,d in anchors)]
                    R=cover(edges)
                    if R and compare(worst(dx,dy,R),t,1,28)<=0:
                        counts["tall_success"]+=1
                        return R
                continue

            counts["thin"]+=1
            gates,ok=predictions(z,w,P,scale,t)
            if any(not G for G in gates):
                continue
            options=[]
            if mode=="corr":
                gates2,ok2=predictions(w,z,P,scale,t)
                for i,L in enumerate(ok):
                    options.append([{(i,C[0]):1} if C else None for C in L])
                for j,L in enumerate(ok2):
                    options.append([{(C[0],j):1} if C else None for C in L])
            else:
                blocks,central=quotas(gates,rows,cols,z[0],w[0],w[1],P,scale,t,counts)
                for a,b in blocks:
                    plans=[]
                    for s in range(2):
                        edges=((i,j) for i in a for j in gates[i] if j in b and
                               (i not in central or j in central[i] or j in ok[i][s]))
                        plans.append(transport(a,b,edges))
                    options.append(plans)
            if any(not any(opts) for opts in options):
                continue
            counts["sat"]+=1
            R=pick_plans(options,compatible)
            if R is not None:
                assert compare(worst(dx,dy,R),t,1,28)<=0
                counts["thin_success"]+=1
                return R

    candidates=sorted({rootgap(a,b) for u in dx for v in dy for a in u for b in v},key=cmp_to_key(compare))
    lo,hi=-1,len(candidates)-1
    witness=attempt(candidates[hi])
    assert witness
    while lo+1<hi:
        mid=(lo+hi)//2
        R=attempt(candidates[mid])
        if R:
            witness=R
            hi=mid
        else:
            lo=mid
    return candidates[hi],witness
