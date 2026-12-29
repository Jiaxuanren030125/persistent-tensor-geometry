"""Internal tests of the canonical witness, compression, and decoupling.
This is a falsification test, not a complete polynomial solver. Exact integers.
"""
from itertools import combinations,product
from random import Random
from collections import Counter
import json
def pair_ok(e,f,D):
    return abs(abs(e[0]-f[0])-abs(e[1]-f[1]))<=D
def feasible(E,D):
    return all(pair_ok(e,f,D) for e,f in combinations(E,2))
def proj(E):
    return {x for x,y in E},{y for x,y in E}
def widthone(X,Y,D):
    for sign in [1,-1]:
        offsets={(x,y):x+sign*y for x in X for y in Y}
        for a in set(offsets.values()):
            if proj([e for e,s in offsets.items() if a<=s<=a+D])==(X,Y):return True
    return False
def onegap(X,Y,D):
    gaps=lambda Z:sum(y-x>D for x,y in zip(sorted(Z),sorted(Z)[1:]))
    if gaps(X)<=1 and gaps(Y)==0:
        assert widthone(X,Y,D)
        return True
    return False
def test(X,Y,D,q,p,R,C):
    assert D<q+p<=2*D and q>=p
    R=set(R)
    W=q+p
    b=q-D
    delta=W-D
    E0=set(product(X,Y))
    A=(0,0)
    B=(q,p)
    Z={A,B}
    allowed=lambda e:0<=sum(e)<=W and all(pair_ok(e,f,D) for f in Z)
    assert all(allowed(e) for e in R)
    free={e for e in E0 if delta<=sum(e)<=D}
    FX,FY=proj(free)
    X0={x for x in X if 0<=x<=q}
    Y0={y for y in Y if 0<=y<=p}
    P=set()
    ref=lambda E:{(q-u,p-v) for u,v in E}
    # Compress extreme first-axis rows in both orientations.
    for h in range(2):
        R-=free
        X1=proj(R)[0]
        rows={u for u in X1-FX if u<0}
        if rows:
            k=min(rows)
            v1=next(v for u,v in R if u==k)
            P|={(u,v1) for u in rows}
        R={(max(0,u),v) for u,v in R}|P
        R,P,free=ref(R),ref(P),ref(free)
        FX,FY=proj(free)
        assert feasible(R|free,D)
    assert proj(R|free)==(X,Y)
    if q<=D:
        C['short_both']+=1
        return
    C['long_first']+=1
    R-=free
    # Compress the large vertical outliers. Track both orientations.
    info=[]
    for h in range(2):
        out={(u,v) for u,v in R if u>=0 and u<=q and v>D}
        if out:
            C['large_groups']+=1
            f=min(v for u,v in out)
            a=max(v for u,v in out)
            t=next(u for u,v in out if v==a)
            J=proj(out)[0]
            sig=f-D
            assert all(sig<=u<=delta-sig for u in J)
            info.append((sig,a,t,min(J),max(J)))
            R=(R-out)|{(u,f) for u in J}|{(t,v) for u,v in out}
        else:
            info.append(None)
        R=ref(R)
        assert feasible(R,D)
    assert proj(R|free)==(X,Y)
    assert Z<=R and P<=R
    # Canonical paths and their sign reflections
    U={v:max(u1-abs(v-v1) for u1,v1 in R if v1 in Y0) for v in Y0}
    V={u:sorted((p,max(v1-abs(u-u1) for u1,v1 in R if u1 in X0),
                     min(v1+D+abs(u-u1) for u1,v1 in R if u1 in X0)))[1] for u in X0}
    def safeH(u,v):
        return all(abs(u-x)<=D+abs(v-y) for x,y in P)
    def safe(u,v):
        if (u,v) in free|P:return True
        if not allowed((u,v)) or u not in V or not v<=V[u]<=v+D:return False
        if v not in U:return True
        if b<=u<=D:return safeH(u,v)
        return u<=U[v]<=u+D
    union={e for e in E0 if safe(*e)}
    assert R<=union and feasible(union,D) and proj(union)==(X,Y)
    assert all(any(safe(u,v) for v in Y) for u in X)
    for inf in info:
        F={u:max(0,V[u]-D) for u in X0}
        assert all(p<=V[u] for u in X0 if u<=b)
        assert all(V[u]<=D for u in X0 if u>=D)
        assert all(V[u]>=min(p,D-u) for u in X0 if u<=D)
        I=set()
        if inf:
            sig,a,t,j1,j2=inf
            I={u for u in X0 if sig<=u<=delta-sig}
            for u in X0:
                z=max(0,a-D-abs(u-t))
                if u not in I:assert F[u]==max(z,sig-abs(u-j1),sig-abs(u-j2))
                else:assert z<=F[u]<=max(z,sig)
            m=min(V[u] for u in I)
            for v in Y0:
                if v>=sig:continue
                C['special_checks']+=1
                assert (m<=D+v)==any(safe(u,v) for u in I)
            w=min((U[v] for v in Y0 if v>=sig),default=float('inf'))
        else:assert max(F.values())==0
        for u in X0-FX:
            if u>=b:continue
            C['low_checks']+=1
            if F[u]==0:assert safe(u,0)
            elif u not in I:
                ext=any(safe(u,v) for v in Y-Y0)
                assert ext or min((U[v] for v in Y0 if v>=F[u]),default=float('inf'))<=D+u
            elif V[u]>=D+sig:assert safe(u,D+sig)
            else:
                ext=any(safe(u,v) for v in Y-Y0)
                assert ext or w<=D+u or any(V[u]<=D+v for v in Y0 if v<sig)
        for v in Y-FY:
            if not p-D<=v<0:continue
            C['near_checks']+=1
            r=-v
            assert min((V[u] for u in X0 if r<=u<=D+r),default=float('inf'))<=D-r
            assert all(safe(u,v)==(r<=u<=D+r and V[u]<=D-r) for u in X0)
        X,Y={q-u for u in X},{p-v for v in Y}
        X0,Y0={q-u for u in X0},{p-v for v in Y0}
        free,P=ref(free),ref(P)
        FX,FY=proj(free)
        U,V={p-v:q+D-z for v,z in U.items()},{q-u:p+D-z for u,z in V.items()}
def run():
    C=Counter()
    rng=Random(1991)
    for _ in range(8500):
        D=rng.randint(2,24)
        p=rng.randint(1,D)
        q=rng.randint(max(p,D+1-p),min(2*D-p,p+D))
        R={(0,0),(q,p)}
        for t in range(36):
            e=(rng.randint(-D,q+D),rng.randint(-D,p+D))
            if 0<=sum(e)<=q+p and all(pair_ok(e,f,D) for f in R):R.add(e)
        X,Y=proj(R)
        test(X,Y,D,q,p,R,C)
        if onegap(X,Y,D):C['one_gap']+=1
        if _%3==0:
            R|={(-3*D,3*D+q+p-D),(6*D,D-6*D)}
            X,Y=proj(R)
            test(X,Y,D,q,p,R,C)
            C['free_tails']+=1
            if not widthone(X,Y,D):C['beyond_strip']+=1
    # Deliberately include nonempty pairs of outlier groups and simultaneous
    # depletion from all small domains. Enumerate every compatible extension
    # of each prescribed pair of anchors on a tiny lattice.
    for D in [1,2,3]:
        for p in range(1,D+1):
            for q in range(max(D+1-p,p),min(2*D-p,p+D)+1):
                A,B=(0,0),(q,p)
                E=[e for e in product(range(-D,q+D+1),range(-D,p+D+1))
                      if e not in (A,B) and 0<=sum(e)<=q+p and pair_ok(e,A,D) and pair_ok(e,B,D)]
                E=[e for e in E if sum(e)<q+p-D or sum(e)>D]
                for k in range(min(4,len(E))+1):
                    for T in combinations(E,k):
                        R={A,B,*T}
                        if not feasible(R,D):continue
                        X,Y=proj(R)
                        test(X,Y,D,q,p,R,C)
                        C['tiny_lattice']+=1
    # Exact witness with no width-one strip, normalized from the 4 by 4
    # instance of verify.py, budget D=6 and displaced span W=12.
    # These coordinates are recomputed directly so the extremal labels
    # are selected from the actual relation before normalization.
    Z={(0,0),(12,18),(20,15),(20,16),(21,15)}
    R={(21-x,y-15) for x,y in Z}
    X,Y=proj(R)
    assert not widthone(X,Y,6)
    test(X,Y,6,9,3,R,C)
    C['beyond_strip']+=1
    for z in range(2000):
        W={(a*4,b*4) for a,b in R}
        for j in range(rng.randrange(1,9)):
            x=rng.randint(0,36)
            y=rng.randint(-32,37)
            if 0<=x+y<=48 and all(pair_ok(f,(x,y),24) for f in W):
                W.add((x,y))
        A,B=proj(W)
        if widthone(A,B,24):continue
        test(A,B,24,36,12,W,C)
        C['beyond_strip']+=1
        if any(y>24 or -60<y<-12 for x,y in W):C['beyond_strip_large_group']+=1
    return C
if __name__=='__main__':
    if not __debug__:raise ValueError("assertions must be enabled")
    print(json.dumps(run(),indent=2))

