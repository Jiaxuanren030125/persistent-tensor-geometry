"""Exact rational-line correspondence decision.
Reference implementation with the one-path sweep for near exterior columns.
Coordinates and D may be integers or fractions.Fraction. Multiplicities ignored.
Returns a covering relation of distortion <= D or None. Python standard library.
"""
from itertools import product, combinations
from collections import defaultdict, Counter
from bisect import bisect_left,bisect_right

COUNTS=Counter()

def ok(e,f,D):
    return abs(abs(e[0]-f[0])-abs(e[1]-f[1]))<=D

def feasible(R,D):
    return all(ok(e,f,D) for e,f in combinations(R,2))

def projection(R):
    return {x for x,y in R},{y for x,y in R}

def strip(X,Y,D):
    for sign in (-1,1):
        C={(x,y):x+sign*y for x in X for y in Y}
        for d in set(C.values()):
            R={e for e in C if d<=C[e]<=d+D}
            if projection(R)==(X,Y):
                return R

def solve_paths(dom,forward,backward,f0,b_end,b_values,f_end,b0,observables=()):
    """Chain DP with a deterministic left and a deterministic right sweep.
    The right value at the current state is a guessed result of scanning
    the unprocessed suffix. Check the recurrence when its first item is read.
    Records are shared by all paths with the same terminal summaries."""
    start=(None,f0,b_end,(None,)*len(observables))
    states={start:()}
    previous=None
    for x in sorted(dom):
        if not dom[x]:return {}
        nxt={}
        for v in dom[x]:
            inv=defaultdict(list)
            for b in b_values:
                t=backward(x,v,b)
                if t is not None:inv[t].append(b)
            for (prev,f,expect,meta),prefix in states.items():
                if prev is not None and abs(v-prev)>x-previous:continue
                f1=forward(x,v,f)
                if f1 is None:continue
                meta1=[]
                for val,measure in zip(meta,observables):
                    a=measure(x,v)
                    meta1.append(val if a is None else a if val is None else min(val,a))
                for b in inv.get(expect,()):
                    nxt.setdefault((v,f1,b,tuple(meta1)),prefix+(v,))
        states=nxt; previous=x
        if not states:return {}
    out={}
    for (_,f,b,meta),seq in states.items():
        if f_end(f) and b==b0:
            out.setdefault(meta,dict(zip(sorted(dom),seq)))
    return out

def vertical(V,near1,near2,q,p,D,meta):
    # Increasing r query requires x-D <= r <= min(x,D-V(x)).
    # For reflected r use the same recurrence in reversed coordinates.
    def sweep(needed,rev):
        needed=sorted(needed)
        def step(x,v,i):
            if rev:x,v=q-x,p+D-v
            if i<len(needed) and needed[i]<x-D:return None
            while i<len(needed) and needed[i]<=min(x,D-v): i+=1
            return i
        return step
    return solve_paths(V,sweep(near1,False),sweep(near2,True),0,len(near2),
                       range(len(near2)+1),lambda j:j==len(near1),0,meta)

def horizontal(U,suffix_min,prefix_max,meta):
    # Prefix max, suffix min on sampled coordinates only.
    A=sorted(U)
    if any(not U[a] for a in A):return {}
    LO,HI=-float('inf'),float('inf')
    upper=defaultdict(lambda:HI)
    lower=defaultdict(lambda:LO)
    for low,cap in suffix_min:
        i=bisect_left(A,low)
        if i==len(A):return {}
        upper[A[i]]=min(upper[A[i]],cap)
    for high,cap in prefix_max:
        i=bisect_right(A,high)-1
        if i<0:return {}
        lower[A[i]]=max(lower[A[i]],cap)
    def front(x,v,f):
        z=max(v,f)
        return z if z>=lower[x] else None
    def back(x,v,b):
        z=min(v,b)
        return z if z<=upper[x] else None
    vals={a for xy in U.values() for a in xy}|{HI}
    out={}
    for end in vals:
        out.update(solve_paths(U,front,back,LO,end,vals,lambda _:True,HI,meta))
    return out

def fixed_side(X,Y,q,p,C,F,D):
    # Pairs used on exterior rows after compression.
    XF,_=projection(F)
    def choices(rows):
        if not rows:return [set()]
        out=[]
        for y in Y:
            if 0<=y<=p and all((x,y) in C for x in rows):
                out.append({(x,y)for x in rows})
        return out
    for A,B in product(choices({x for x in X-XF if x<0}),choices({x for x in X-XF if x>q})):
        if feasible(A|B,D):yield A|B

def groups(X,Y,C,F,q,p,D):
    """Yield (sigma, tau, u1, minJ, maxJ, fixed) or None."""
    X0={x for x in X if 0<=x<=q}
    E={y for y in Y if y>D}
    need=E-projection(F)[1]
    if not need:yield None
    delta=q+p-D
    for v0,v1 in product(E,E):
        if v1<v0 or any(y<v0 or y>v1 for y in need):continue
        s,t=v0-D,v1-D
        if t>p:continue
        I={x for x in X0 if s<=x<=delta-s}
        for z in I:
            required={(z,y)for y in need|{v0,v1}}
            if not required<=C:continue
            for j0,j1 in product(I,I):
                if not j0<=z<=j1:continue
                fixed=required|{(j0,v0),(j1,v0)}
                if fixed<=C:yield (s,t,z,j0,j1,fixed)

def controlled(X,Y,q,p,D,C,F,P,group1,group2):
    delta=q+p-D;b=q-D
    X0={x for x in X if 0<=x<=q};Y0={y for y in Y if 0<=y<=p}
    A={(0,0),(q,p)}
    def ref(E):return {(q-x,p-y)for x,y in E}
    def ex(g):
        if g is None:return set()
        s,t,z,j0,j1,S=g
        return S
    fixed=A|P|F|ex(group1)|ref(ex(group2))
    if not feasible(fixed,D):return
    covered1,covered2=projection(fixed)
    def region(g,u):return g is not None and g[0]<=u<=delta-g[0]
    def unusual(g,u,v):return region(g,u) and v<g[0]
    def extra(g,u,v):
        if v<=D:return True
        if g is None:return False
        return (u,v)in g[5] or region(g,u)and v==D+g[0]
    exterior={(u,v)for u,v in C if u in X0 and v not in Y0
               and extra(group1,u,v) and extra(group2,q-u,p-v)}
    def vbound(g,x,V):
        if x<=b and V<p:return False
        if x>=D and V>D:return False
        if x<=D and V<min(p,D-x):return False
        f=max(0,V-D)
        if g is None:return f==0
        s,t,z,l,r,_=g
        peak=max(0,t-abs(x-z))
        if region(g,x):return peak<=f<=max(peak,s)
        return f==max(peak,s-abs(x-l),s-abs(x-r))
    nonfree=C-F
    V={}
    for x in X0:
        vals={p}
        for a,v in nonfree:
            if a in X0:vals.update((v-abs(a-x),v+D+abs(a-x)))
        vals={v for v in vals if 0<=v<=p+D and vbound(group1,x,v)
              and vbound(group2,q-x,p+D-v)
              and all(y<=v<=D+y for xx,y in fixed-F if xx==x)}
        if not vals:return
        V[x]=vals
    U={}
    for y in Y0:
        vals={a-abs(c-y)for a,c in nonfree if c in Y0}
        vals={u for u in vals if all(x<=u<=D+x for x,yy in A|P if yy==y)}
        if not vals:return
        U[y]=vals
    def special(x,y):
        return unusual(group1,x,y) or unusual(group2,q-x,p-y)
    def hsafe(x,y,u):
        if special(x,y):return True
        if b<=x<=D:return all(abs(x-a)<=D+abs(y-c)for a,c in P)
        return x<=u<=x+D
    def ext(x,v):
        return any(a==x and y<=v<=D+y for a,y in exterior)
    suf=[];pre=[]
    for x in X0-covered1:
        if b<=x<=D:
            V[x]={v for v in V[x] if ext(x,v) or
                  any((x,y)in C and y<=v<=D+y and hsafe(x,y,None) for y in Y0)}
            if not V[x]:return
        else:
            reverse=x>D
            xi=q-x if reverse else x
            g=group2 if reverse else group1
            if region(g,xi):continue
            vals={max(0,p-v)if reverse else max(0,v-D) for v in V[x]}
            assert len(vals)==1
            f=next(iter(vals))
            if f==0:continue
            assert len(V[x])==1
            if ext(x,next(iter(V[x]))):continue
            if reverse:pre.append((p-f,q-xi))
            else:suf.append((f,D+xi))
    low=[-v for v in Y-covered2 if p-D<=v<0]
    high=[v-p for v in Y-covered2 if p<v<=D]
    Vm=(lambda u,v:v if region(group1,u) else None,
        lambda u,v:p+D-v if region(group2,q-u) else None)
    Um=(lambda y,u:u if group1 is not None and y>=group1[0]else None,
        lambda y,u:q+D-u if group2 is not None and p-y>=group2[0]else None)
    # Each path can be computed independently for fixed mV. Candidate mV
    # values are initially obtained by ignoring the low / high row tests.
    for m1,m2 in vertical(V,low,high,q,p,D,Vm):
        local=U.copy()
        for y in Y0-covered2:
            if m1 is not None and y<group1[0] and m1<=D+y:continue
            if m2 is not None and p-y<group2[0] and m2<=D+p-y:continue
            possible=[]
            for x in X0:
                if (x,y)not in C or special(x,y):continue
                yes={y<=v<=D+y for v in V[x]}
                assert len(yes)==1
                if True in yes:possible.append(x)
            local[y]={u for u in U[y] if any(hsafe(x,y,u)for x in possible)}
        for (a1,a2),uval in horizontal(local,suf,pre,Um).items():
            test=V.copy()
            for x in X0-covered1:
                if b<=x<=D:continue
                reverse=x>D
                xi=q-x if reverse else x
                g=group2 if reverse else group1
                if not region(g,xi):continue
                m=a2 if reverse else a1
                if m is not None and m<=D+xi:continue
                test[x]={v for v in V[x] if ext(x,v) or
                         any((x,y)in C and special(x,y)and y<=v<=D+y for y in Y0)}
            vval=vertical(test,low,high,q,p,D,Vm).get((m1,m2))
            if vval is None:continue
            R=fixed|{(x,y)for x,y in C if x in X0 and y<=vval[x]<=D+y and
                     ((x,y)in exterior or y in Y0 and hsafe(x,y,uval[y]))}
            assert projection(R)==(X,Y)and feasible(R,D)
            return R
    return

def oriented(X,Y,q,p,D):
    W=q+p
    A={(0,0),(q,p)}
    C={e for e in product(X,Y) if 0<=sum(e)<=W and all(ok(e,a,D)for a in A)}
    if projection(C)!=(X,Y):return
    F={e for e in C if W-D<=sum(e)<=D}
    def ref(S):return {(q-x,p-y)for x,y in S}
    def swap(S):return {(y,x)for x,y in S}
    for P in fixed_side(X,Y,q,p,C,F,D):
        if q<=D:
            for Q in fixed_side(Y,X,p,q,swap(C),swap(F),D):
                fixed=A|F|P|swap(Q)
                if not feasible(fixed,D):continue
                R=fixed|{e for e in C if 0<=e[0]<=q and 0<=e[1]<=p and all(ok(e,f,D)for f in fixed)}
                if projection(R)==(X,Y) and feasible(R,D):
                    COUNTS['small']+=1
                    return R
            continue
        for g1 in groups(X,Y,C,F,q,p,D):
            for g2 in groups({q-x for x in X},{p-y for y in Y},ref(C),ref(F),q,p,D):
                COUNTS['coupled sweeps']+=1
                R=controlled(X,Y,q,p,D,C,F,P,g1,g2)
                if R:
                    COUNTS['sweep successes']+=1
                    if g1 or g2: COUNTS['with outlier group']+=1
                    return R

def decide(X,Y,D,use_strip=True):
    X=set(X);Y=set(Y)
    assert X and Y and D>=0
    if abs(max(X)-min(X)-max(Y)+min(Y))>D:return
    if use_strip or D==0:
        R=strip(X,Y,D)
        if R:
            COUNTS['strip']+=1
            return R
    for swap in (False,True):
        X1,Y1=(Y,X) if swap else (X,Y)
        for sign in (-1,1):
            Y2={sign*y for y in Y1}
            for x1,x2 in combinations(sorted(X1),2):
                q=x2-x1
                if q>2*D:continue
                for y1,y2 in combinations(sorted(Y2),2):
                    p=y2-y1
                    if not(p<=q and D<p+q<=2*D and q-p<=D):continue
                    R=oriented({x-x1 for x in X1},{y-y1 for y in Y2},q,p,D)
                    if R:
                        S={(x+x1,sign*(y+y1))for x,y in R}
                        S={(y,x)for x,y in S}if swap else S
                        assert projection(S)==(X,Y)and feasible(S,D)
                        return S
    return None
def distance(X,Y):
    """Return exact GH and an optimal relation on nonempty sets of ints/Fractions."""
    from fractions import Fraction
    X=set(X);Y=set(Y)
    if not X or not Y:raise ValueError('expected nonempty sets')
    A={abs(x-z)for x in X for z in X};B={abs(y-w)for y in Y for w in Y}
    values=sorted({abs(x-y)for x in A for y in B})
    lo,hi=-1,len(values)-1
    best=None
    while hi-lo>1:
        m=(lo+hi)//2
        witness=decide(X,Y,values[m])
        if witness:
            hi=m
            best=witness
        else:
            lo=m
    if best is None:best=decide(X,Y,values[hi])
    assert best and feasible(best,values[hi])
    return Fraction(values[hi])/2,best
