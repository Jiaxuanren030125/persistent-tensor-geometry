"""Check the proposed decomposition of ordinary line GH on actual feasible witnesses.
A witness-guided test of reductions, not a polynomial-time implementation of the search."""
from itertools import combinations,chain
from random import Random
from collections import Counter
from json import dumps
rng=Random(967)
tally=Counter()
def ck(R,D):
    return all(abs(abs(x-a)-abs(y-b))<=D for (x,y),(a,b) in combinations(R,2))
def trial(R,D):
    if D==0:return
    assert R and ck(R,D)
    d=lambda p:p[0]+p[1]
    s=lambda p:p[1]-p[0]
    span=lambda C:max(C)-min(C)
    if span([d(e) for e in R])>span([s(e) for e in R]):R={(x,-y) for x,y in R}
    W=span([d(e) for e in R]);H=span([s(e) for e in R])
    assert W<=H and W<=3*D
    if W<=D:tally['A strip']+=1;return
    a=min(R,key=d);b=max(R,key=d)
    q=b[0]-a[0];p=b[1]-a[1]
    R={(x-a[0],y-a[1])for x,y in R}
    if q<p:R={(y,x) for x,y in R};q,p=p,q
    g=q-p;delta=W-D;c=min(delta,D)
    assert 0<=g<=D and 0<p<=D and q<=2*D
    X={x for x,y in R};Y={y for x,y in R}
    C={(x,y)for x in X for y in Y if 0<=x+y<=W and(x+y<=D or abs(y-x)<=D)and(x+y>=delta or abs(y-x+g)<=D)}
    assert R<=C
    A={(0,0),(q,p)}
    F={(x,y) for x,y in C if delta<=x+y<=D}
    if W>2*D:
        assert max(b-a for a,b in zip(sorted(Y),sorted(Y)[1:]))<=D
        assert max(X)-min(X)<=2*D
        def covers(t,sign):
            return (all(any(t<=sign*y-x<=t+D for y in Y)for x in X) and all(any(t<=sign*y-x<=t+D for x in X)for y in Y))
        assert any(covers(sign*y-x,sign) for x in X for y in Y for sign in (-1,1))
        tally['B gap']+=1;return
    nonfree=R-F
    fx={x for x,y in F};fy={y for x,y in F}
    for x,y in nonfree:
        assert (0<=x<=q or 0<=y<=p)
        assert -D<=y<=D+p
        if y>D and 0<=x<=q:assert y-D<=x<=c+D-y
    P=set()
    for sel,u0,cmp in [(lambda x:x<0,0,min),(lambda x:x>q,q,max)]:
        need={x for x in X-fx if sel(x)}
        if need:
            u=cmp(need);v=next(y for x,y in nonfree if x==u)
            P.update((x,v) for x in need)
        nonfree={(u0 if sel(x) else x,y)for x,y in nonfree}
    R=nonfree|P|F
    assert R<=C and ck(R,D) and {x for x,y in R}==X and {y for x,y in R}==Y
    if q<=D:tally['C small']+=1;return
    tally['D paths']+=1
    b=q-D;X0={x for x in X if 0<=x<=q};Y0={y for y in Y if 0<=y<=p}
    R=nonfree-F
    refl=lambda S:{(q-x,p-y)for x,y in S}
    sides=[]
    fixed=set()
    for i in range(2):
        G={(x,y)for x,y in R if y>D}
        if G:
            tally['large groups']+=1
            if len({y for x,y in G})>=2:tally['nontrivial large groups']+=1
            v0=min(y for x,y in G);v1=max(y for x,y in G)
            x1=next(x for x,y in G if y==v1)
            J={x for x,y in G}
            fixed.update([(x1,v0),(x1,v1),(min(J),v0),(max(J),v0)])
            R=R-G|{(x,v0)for x,y in G}|{(x1,y)for x,y in G}
            sides.append((v0-D,v1-D,x1,J))
        else:sides.append(None)
        R=refl(R);fixed=refl(fixed)
    assert (R|P|F)<=C and ck(R|P|F,D)
    assert {x for x,y in R|P|F}==X and {y for x,y in R|P|F}==Y
    assert fixed<=R
    U={y:max(x1-abs(y-y1)for x1,y1 in R|P if y1 in Y0)for y in Y0}
    V={x:sorted((p,max(y1-abs(x-x1)for x1,y1 in R),min(y1+D+abs(x-x1)for x1,y1 in R)))[1]for x in X0}
    assert all(y<=V[x]<=y+D for x,y in R)
    assert all(x<=U[y]<=x+D for x,y in R|P if y in Y0)
    assert all(0<=v<=D+p for v in V.values())
    assert all(abs(V[x]-V[z])<=abs(x-z)for x,z in combinations(X0,2))
    assert all(abs(U[y]-U[z])<=abs(y-z)for y,z in combinations(Y0,2))
    for i in range(2):
        group=sides[i]
        W0={x:max(0,V[x]-D)for x in X0}
        special=set();I=set()
        assert all(W0[x]==0 for x in X0 if x>=D)
        assert all(V[x]>=p for x in X0 if x<=b)
        assert all(V[x]>=min(p,D-x)for x in X0 if x<=D)
        if group:
            sigma,tau,x1,J=group
            I={x for x in X0 if sigma<=x<=c-sigma}
            assert J<=I and I
            mV=min(V[x]for x in I);mU=min((U[y]for y in Y0 if y>=sigma),default=10**12)
            for x in X0:
                f0=max(0,tau-abs(x-x1))
                assert W0[x]==max(f0,max(sigma-abs(x-j)for j in J))
                if x in I:assert f0<=W0[x]<=max(f0,sigma)
                else:assert W0[x]==max(f0,sigma-abs(x-min(J)),sigma-abs(x-max(J)))
            for y in Y0:
                if y<sigma:
                    assert (mV<=D+y)==any(y<=V[x]<=y+D for x in I)
                    for x in I:
                        special.add((x,y))
                        assert V[x]>=y
                        assert all(abs(x-u)<=abs(y-v)+D for u,v in C)
        else:assert max(W0.values())==0
        for x in X0-fx:
            if x>=b:continue
            if W0[x]==0:
                assert 0<=V[x]<=D and x<=U[0]<=x+D
                continue
            ext=any(y not in Y0 for u,y in R if u==x)
            if x not in I:
                assert ext or min((U[y]for y in Y0 if y>=W0[x]),default=10**12)<=D+x
            else:
                if V[x]>=D+sigma:
                    assert (x,D+sigma) in C and D+sigma<=V[x]<=2*D+sigma
                else:
                    assert ext or D+x>=mU or any(y<sigma and y<=V[x]<=y+D for y in Y0)
        for y in Y-fy:
            if p-D<=y<0:
                tally['exterior demands']+=1
                assert min((V[x] for x in X0 if -y<=x<=D-y),default=10**12)<=D+y
        R=refl(R);C=refl(C);F=refl(F);P=refl(P)
        X={q-x for x in X};Y={p-y for y in Y}
        X0={q-x for x in X0};Y0={p-y for y in Y0}
        fx={x for x,y in F};fy={y for x,y in F}
        V={q-x:p+D-v for x,v in V.items()};U={p-y:q+D-u for y,u in U.items()}
    # Check simultaneous admissibility of the union of all directly permitted edges.
    S=F|P
    def is_special(x,y,i):
        if sides[i] is None:return False
        s0=sides[i][0]
        return s0<=x<=c-s0 and y<s0
    for x,y in C:
        if x not in X0 or not y<=V[x]<=y+D:continue
        if y not in Y0 or is_special(x,y,0) or is_special(q-x,p-y,1):S.add((x,y))
        elif b<=x<=D and all(abs(x-u)<=D+abs(y-v) for u,v in P):S.add((x,y))
        elif x<=U[y]<=x+D:S.add((x,y))
    assert ck(S,D)
    assert {x for x,y in S}==X and {y for x,y in S}==Y

for i in range(18000):
    R={(rng.randrange(-22,24),rng.randrange(-16,25))for _ in range(rng.randrange(2,11))}
    D=max((abs(abs(x-a)-abs(y-b)) for (x,y),(a,b) in combinations(R,2)),default=0)
    trial(R,D)
for i in range(7500):
    D=rng.randrange(4,70)
    q=rng.randrange(D+1,2*D+1)
    p=rng.randrange(q-D,min(D,3*D-q)+1)
    R={(0,0),(q,p)}
    for _ in range(18):
        x=rng.randrange(-D,q+D+1);y=rng.randrange(-D,p+D+1)
        if 0<=x+y<=q+p and ck(R|{(x,y)},D):R.add((x,y))
    trial(R,D)
print(dumps(tally,sort_keys=True,indent=2))
