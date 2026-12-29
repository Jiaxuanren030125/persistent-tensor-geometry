"""Exact, witness-returning decision and optimization for line GH.

Research implementation, no packages needed. The exponent of the path solver
is intentionally not optimized. Input rationals should be passed as ints,
fractions.Fraction, or strings in Fraction syntax. Values are never rounded.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import inf, lcm

def ok(e,f,D):
    return abs(abs(e[0]-f[0])-abs(e[1]-f[1])) <= D

def project(E):
    return {x for x,y in E},{y for x,y in E}

def check(E,X,Y,D):
    return project(E)==(set(X),set(Y)) and all(ok(e,f,D) for e,f in combinations(E,2))

def widths(X,Y,D):
    for s in [1,-1]:
        choices={(x,y):s*y-x for x in X for y in Y}
        for lo in sorted(set(choices.values())):
            E={e for e,z in choices.items() if lo<=z<=lo+D}
            if project(E)==(set(X),set(Y)):
                return E

def paths(dom,tests,split=None):
    """Return a Lipschitz path from unary lists and range tests.

    With split=D a test means [z,z+D] on the input axis; without it,
    test[3] is whether the test is a prefix (otherwise suffix).
    test[1] is +1 for a minimum <= h or -1 for a maximum >= h.
    The construction scans x and x-D together, reading one list of
    precomputed suffix states backwards and a list of prefix states forwards.
    """
    if not dom or any(not d for d in dom.values()): return None
    if not tests:
        paths={None:{}}
        last=None
        for x in sorted(dom):
            new={}
            for z in sorted(dom[x]):
                for prev,path in paths.items():
                    if last is None or abs(prev-z)<=x-last:
                        new[z]=dict(path);new[z][x]=z
                        break
            if not new:return None
            last=x;paths=new
        return next(iter(paths.values()))
    A={x:d for x,d in dom.items() if split is None or x<=split}
    B={} if split is None else {x-split:d for x,d in dom.items() if x>split}
    queries=defaultdict(list)
    for a,s,h,*pref in tests:
        if split is None:
            queries[a].append((s,h,'prefix' if pref[0] else 'suffix'))
        elif a<0: # whole interval lies on the left
            queries[a+split].append((s,h,'prefix'))
        else:
            assert a<=split
            queries[a].append((s,h,'together'))
    keys=sorted(A.keys()|B.keys()|queries.keys())
    none=(None,inf,-inf)
    nxt={none};left={};future=None
    for k in reversed(keys):
        if k not in A:
            left[k]={s:{s} for s in nxt}
            continue
        edge=defaultdict(set)
        for w in sorted(A[k]):
            for state in nxt:
                z,l,h=state
                if z is not None and abs(w-z)>future-k:continue
                edge[w,min(l,w),max(h,w)].add(state)
        future=k;left[k]=edge;nxt=set(edge.keys())
    # A state includes one path only as a backpointer substitute.
    states={(s,none,none,None):{} for s in nxt}
    prevR=None
    for k in keys:
        new={}
        for (s,al,br,first),path in states.items():
            l,lo,hi=s
            al2=(l,min(l,al[1]),max(l,al[2])) if k in A else al
            for v in (sorted(B[k]) if k in B else [None]):
                if v is not None and prevR is not None and abs(br[0]-v)>k-prevR:continue
                br2=(v,min(br[1],v),max(br[2],v)) if v is not None else br
                first2=first if first is not None else v
                passed=True
                for sign,h,mode in queries[k]:
                    if mode=='prefix': mn,mx=al2[1:]
                    elif mode=='suffix':mn,mx=lo,hi
                    else:mn,mx=min(lo,br2[1]),max(hi,br2[2])
                    if (sign==1 and mn>h) or (sign==-1 and mx<h):
                        passed=False;break
                if not passed:continue
                for sn in left[k][s]:
                    state=(sn,al2,br2,first2)
                    if state in new:continue
                    p=path.copy()
                    if k in A:p[k]=l
                    if k in B:p[k+split]=v
                    new[state]=p
        states=new
        if not states:return None
        if k in B:prevR=k
    for (_,a,_,b),path in states.items():
        if b is None or abs(a[0]-b)<=min(B)+split-max(A):
            return path
    return None

def external_fix(X,Y,q,p,F,allowed,D):
    """Compress rows outside [0,q]."""
    covered=project(F)[0]
    choices=[]
    for rows in (sorted(u for u in X-covered if u<0), sorted(u for u in X-covered if u>q)):
        if not rows:
            choices.append([set()]);continue
        opts=[]
        for v in sorted(Y):
            if not 0<=v<=p:continue
            P={(u,v) for u in rows}
            if P<=allowed and max(rows)-min(rows)<=D:opts.append(P)
        if not opts:return
        choices.append(opts)
    for left,right in product(*choices):
        if all(ok(e,f,D) for e in left for f in right):
            yield left|right

def far_options(X0,Y,Yfree,W,D):
    """A far option is None or (sigma,tau,u1,min J,max J,I,required edges)."""
    high={v for v in Y if v>D}
    needed=high-Yfree
    if not needed:yield None
    if not high:return
    # For normalized witnesses one can always use the least far value and
    # shrink the maximum to the largest mandatory value if there is one.
    v0=min(high)
    v1=max(needed,default=v0)
    s,t=v0-D,v1-D
    J=sorted(u for u in X0 if s<=u<=W-D-s)
    for u1 in J:
        if not t<=u1<=W-D-t:continue
        for j in J:
            if j>u1:break
            for k in J:
                if k<u1:continue
                yield (s,t,u1,j,k,set(J),
                       {(u1,v) for v in needed|{v0,v1}}|{(j,v0),(k,v0)})
def support(z,a,G,D):
    """Vertical unary condition in the coordinates of one end."""
    val=max(0,a-D)
    if G is None:return val==0
    s,t,c,l,r,I,E=G
    f0=max(0,t-abs(z-c))
    if z not in I:
        return val==max(f0,s-abs(z-l),s-abs(z-r))
    return f0<=val<=max(f0,s)

def repchoices(domain,indices,transform):
    """One representative achieves the claimed upper bound on a minimum."""
    witness={}
    for x in sorted(indices):
        for a in sorted(domain[x]):
            z=transform(a)
            witness.setdefault(z,[]).append((x,a))
    # It suffices to guess one actual witness of a minimum. Different
    # indices with the same value may have different Lipschitz constraints.
    for z,X in sorted(witness.items()):
        for x,a in X:
            yield z,x,a

def reps(dom,options):
    for left,right in product(*options):
        d={x:set(values) for x,values in dom.items()}
        for value,x,a in (left,right):
            if x is not None:d[x]&={a}
        if all(d.values()):yield (left[0],right[0]),d
def candidates(X,Y,q,p,D,stats):
    """X,Y normalized and sorted only when traversals require an order."""
    X0={u for u in X if 0<=u<=q}; Y0={v for v in Y if 0<=v<=p}
    A,B=(0,0),(q,p)
    W=q+p; b=q-D
    good={e for e in product(X,Y) if 0<=sum(e)<=W and ok(e,A,D) and ok(e,B,D)}
    if project(good)!=(X,Y):return None
    free={e for e in good if W-D<=sum(e)<=D}
    fx,fy=project(free)
    for P in external_fix(X,Y,q,p,free,good,D):
        if q<=D:
            dual={(v,u) for u,v in good}
            for Q in external_fix(Y,X,p,q,{(v,u) for u,v in free},dual,D):
                Z=P|{(u,v) for v,u in Q}|{A,B}
                if any(not ok(e,f,D) for e,f in combinations(Z,2)):continue
                E=free|Z|{e for e in product(X0,Y0) if e in good and all(ok(e,z,D) for z in Z)}
                if project(E)==(X,Y):
                    stats['two_short']+=1
                    return E
            continue
        fixed=P|free|{A,B}
        rx,ry=project(fixed)
        left=list(far_options(X0,Y,fy,W,D))
        right=list(far_options({q-u for u in X0},{p-v for v in Y},{p-v for v in fy},W,D))
        # Candidate values of U can be taken from the lower envelope.
        Ud={v:{x-abs(v-y) for x,y in good if y in Y0} for v in Y0}
        for v in Y0:
            Ud[v]={a for a in Ud[v] if q-p+v<=a<=D+v and
                     all(x<=a<=x+D for x,y in P|{A,B} if y==v)}
        if not all(Ud.values()):continue
        Vd={u:{p}|{v-abs(u-x) for x,v in good if x in X0}|
              {v+D+abs(u-x) for x,v in good if x in X0} for u in X0}
        def vert_base(u,a):
            if not 0<=a<=p+D:return False
            if u==0 and a>D:return False
            if u==q and a<p:return False
            if u<=b and a<p:return False
            if u>=D and a>D:return False
            return a>=min(p,D-u) and p+D-a>=min(p,D-(q-u))
        Vd={u:{a for a in Vd[u] if vert_base(u,a)} for u in Vd}
        if not all(Vd.values()):continue
        def midok(u,v):
            return all(abs(u-x)<=D+abs(v-y) for x,y in P)
        for l,r in product(left,right):
            groups=(l,r)
            stats['groups_tested']+=1
            obligation=set()
            if l:obligation|=l[-1]
            if r:obligation|={(q-u,p-v) for u,v in r[-1]}
            if not obligation<=good:continue
            V={u:{a for a in Vd[u] if support(u,a,l,D) and support(q-u,p+D-a,r,D)
                  and all(v<=a<=v+D for x,v in obligation if u==x)} for u in X0}
            if not all(V.values()):continue
            # Relieving exterior assignments are added only if they pass
            # both anchor tests, so they carry no horizontal condition.
            def ext(u,a):
                return any((u,v) in good and v<=a<=v+D for v in Y-Y0)
            def special(u,v,G):
                return G is not None and u in G[5] and v<G[0]
            def spec(u,v):
                return special(u,v,l) or special(q-u,p-v,r)
            def joint(u,v):
                return (u,v) in good and (b<=u<=D and midok(u,v) or not b<=u<=D)
            # Vertical coverage queries for near exterior target coordinates.
            Vtests=[(-v,1,D+v) for v in Y-ry if p-D<=v<0]
            Vtests.extend((b-(v-p),-1,v) for v in Y-ry if p<v<=D)
            # Central rows require only local vertical choices.
            for u in X0-rx:
                if b<=u<=D:
                    V[u]={a for a in V[u] if ext(u,a) or
                          any(joint(u,v) and v<=a<=v+D for v in Y0)}
            if not all(V.values()):continue
            Uopts=[];Vopts=[]
            for side,G in enumerate(groups):
                nil=[(inf,None,None)]
                if G is None:
                    Vopts.append(nil); Uopts.append(nil)
                    continue
                # Representatives are needed only where they can be used.
                if any((v if side==0 else p-v)<G[0] for v in Y0-ry):
                    I=G[5] if side==0 else {q-u for u in G[5]}
                    Vopts.append(list(repchoices(V,I,(lambda a:a) if side==0 else (lambda a:p+D-a))))
                else:Vopts.append(nil)
                if any((u if side==0 else q-u) in G[5] and
                       (u if side==0 else q-u)<b for u in X0-rx):
                    J={v for v in Y0 if (v if side==0 else p-v)>=G[0]}
                    Uopts.append(list(repchoices(Ud,J,(lambda z:z) if side==0 else (lambda z:q+D-z))) or nil)
                else:Uopts.append(nil)
            for mv,valuesV in reps(V,Vopts):
                # An interior target must be covered by the guessed special
                # partner, or by a pair whose vertical condition is known.
                Ubase={v:set(Ud[v]) for v in Y0}
                for v in Y0-ry:
                    if l and v<l[0] and mv[0]<=D+v:continue
                    if r and p-v<r[0] and mv[1]<=D+p-v:continue
                    rows=[]
                    for u in X0:
                        if spec(u,v) or not joint(u,v):continue
                        statuses={v<=a<=v+D for a in valuesV[u]}
                        assert len(statuses)==1,(u,v,l,r,valuesV[u])
                        if True in statuses:rows.append(u)
                    Ubase[v]={z for z in Ubase[v] if
                              any(b<=u<=D or u<=z<=u+D for u in rows)}
                if not all(Ubase.values()):continue
                for mu,valuesU in reps(Ubase,Uopts):
                    Vfinal={u:set(valuesV[u]) for u in X0}
                    Utests=[]
                    for u in X0-rx:
                        if b<=u<=D:continue
                        side=0 if u<b else 1
                        z=u if side==0 else q-u
                        G=groups[side]
                        feasible=set()
                        for a in Vfinal[u]:
                            h=a if side==0 else p+D-a
                            if h<=D or ext(u,a):
                                feasible.add(a);continue
                            if G and z in G[5]:
                                if h>=D+G[0]:raise AssertionError('far column should qualify')
                                if mu[side]<=D+z or any(special(z,v,G) and v<=h<=v+D
                                      for v in (Y0 if side==0 else (p-vv for vv in Y0))):
                                    feasible.add(a)
                            else:
                                assert len(Vfinal[u])==1,(u,a,Vfinal[u])
                                Utests.append((h-D,1,D+z,False) if side==0 else
                                              (p+D-h,-1,q-z,True))
                                feasible.add(a)
                        Vfinal[u]=feasible
                    if not all(Vfinal.values()):continue
                    stats['path_instances']+=1
                    Vsol=paths(Vfinal,Vtests,D)
                    if Vsol is None:continue
                    Usol=paths(valuesU,Utests)
                    if Usol is None:continue
                    E=fixed|obligation
                    for u,v in good:
                        if u not in X0 or not v<=Vsol[u]<=v+D:continue
                        if v not in Y0 or spec(u,v) or (b<=u<=D and midok(u,v)) or u<=Usol[v]<=u+D:
                            E.add((u,v))
                    assert check(E,X,Y,D),(X,Y,D,E,groups,Vsol,Usol)
                    stats['two_paths']+=1
                    stats['solved_large_groups']+=int(bool(l))+int(bool(r))
                    stats['solved_sweep_tests']+=len(Vtests)+len(Utests)
                    return E
    return None

def decide_int(X,Y,D,stats=None,force_boxes=False):
    from collections import Counter
    if stats is None:stats=Counter()
    X,Y=set(X),set(Y)
    if not X or not Y:raise ValueError("two nonempty sets required")
    if D<0:return None
    if abs(max(X)-min(X)-max(Y)+min(Y))>D:return None
    strip=widths(X,Y,D)
    if not force_boxes and strip:
        stats['strip']+=1;return strip
    if D==0:return strip
    for swap in [False,True]:
        for sign in [1,-1]:
            A,B=(Y,X) if swap else (X,Y)
            C={sign*y for y in B}
            for x0,y0 in product(sorted(A),sorted(C)):
                U={x-x0 for x in A}
                V={z-y0 for z in C}
                for q,p in product(sorted(U),sorted(V)):
                    if not (D<q+p<=2*D and q>=p>0 and q-p<=D):continue
                    E=candidates(U,V,q,p,D,stats)
                    if E is None:continue
                    E={(x+x0,sign*(y+y0)) for x,y in E}
                    if swap:E={(y,x) for x,y in E}
                    assert check(E,X,Y,D)
                    return E
    return strip

def decide(X,Y,D):
    X,Y,B=set(map(Fraction,X)),set(map(Fraction,Y)),Fraction(D)
    scale=lcm(*(x.denominator for x in X|Y|{B}))
    E=decide_int({int(x*scale) for x in X},{int(y*scale) for y in Y},int(scale*B))
    if E is None:return None
    return {(Fraction(x,scale),Fraction(y,scale)) for x,y in E}

def exact(X,Y):
    X,Y=set(map(Fraction,X)),set(map(Fraction,Y))
    if not X or not Y:raise ValueError("two nonempty sets required")
    dx={abs(x-z) for x,z in product(X,repeat=2)}
    dy={abs(y-z) for y,z in product(Y,repeat=2)}
    budget=sorted({abs(a-b) for a,b in product(dx,dy)})
    lo,hi=0,len(budget)-1
    while lo<hi:
        mid=(lo+hi)//2
        if decide(X,Y,budget[mid]) is None:lo=mid+1
        else:hi=mid
    return budget[lo]/2,decide(X,Y,budget[lo])

if __name__=='__main__':
    print(exact([0,12,20,21],[0,15,16,18]))
