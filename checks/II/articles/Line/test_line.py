"""Finite reproducibility suite for exact_line.py. Python standard library only."""
import itertools as it, math, random, json, sys
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from exact_line import decide_int,exact,candidates,check,widths,paths

def brute(X,Y,D):
    """Exact relation search from pair incompatibilities, without geometry."""
    X=tuple(sorted(X));Y=tuple(sorted(Y))
    n=len(X);m=len(Y)
    E=list(it.product(range(n),range(m)))
    covers=[(1<<i)|(1<<(n+j)) for i,j in E]
    available=[sum(1<<idx for idx,mask in enumerate(covers) if (mask>>z)&1) for z in range(n+m)]
    compat=[0]*len(E)
    for a,(i,j) in enumerate(E):
        for b in range(a):
            k,l=E[b]
            dx=abs(X[i]-X[k]);dy=abs(Y[j]-Y[l])
            if dx<=dy+D and dy<=dx+D:
                compat[a]|=(1<<b);compat[b]|=(1<<a)
    @lru_cache(None)
    def go(need,cand):
        if need==0:return True
        best=min((allowed&cand for j,allowed in enumerate(available) if (need>>j)&1),key=int.bit_count)
        while best:
            edge=best&-best;best^=edge;idx=edge.bit_length()-1
            if go(need&~covers[idx],cand&compat[idx]):return True
        return False
    return go((1<<(n+m))-1,(1<<len(E))-1)

def check_pair(X,Y,D,stats,force=False):
    b=brute(X,Y,D)
    E=decide_int(X,Y,D,stats,force_boxes=force)
    assert (E is not None)==b,(X,Y,D,b,E)
    if E:assert check(E,X,Y,D)
    stats['yes' if b else 'no']+=1
    return b

def check_paths(rng,total):
    for h in range(total):
        D=5
        split=D if h%2 else None
        end=10 if split else 5
        keys=sorted(rng.sample(range(end+1),rng.randint(1,min(7,end+1))))
        if split and not any(x<=D for x in keys):keys=[0]+keys
        domain={x:set(rng.sample(range(9),rng.randint(1,3))) for x in keys}
        checks=[]
        for j in range(rng.randint(0,6)):
            a,s,v=rng.randint(-5,5),rng.choice([1,-1]),rng.randint(-1,9)
            checks.append((a,s,v) if split else (a,s,v,rng.choice([True,False])))
        def valid(sol):
            if any(abs(sol[x]-sol[y])>y-x for x,y in zip(keys,keys[1:])):return False
            for a,s,v,*extra in checks:
                if not any(s*(sol[x]-v)<=0 and
                    ((a<=x<=a+D) if split else (x<=a if extra[0] else x>=a)) for x in keys):return False
            return True
        expected=any(valid(dict(zip(keys,V))) for V in it.product(*(domain[k] for k in keys)))
        sol=paths(domain,checks,split)
        assert (sol is not None)==expected,(domain,checks,split,expected,sol)
        if sol:assert valid(sol)
    return total

def trial(seed=271828,nt=5000,grid=6):
    rng=random.Random(seed)
    cache={}
    S=[(0,)+t for k in range(4) for t in it.combinations(range(1,grid+1),k)]
    stats=Counter()
    for X,Y in it.combinations_with_replacement(S,2):
        for d in range(grid+1):check_pair(X,Y,d,stats,True)
    cache["normalized_grid"]={"grid_max":grid,"size_at_most":4,"counts":dict(stats)}
    stats=Counter()
    for _ in range(nt):
        D=rng.randrange(1,16)
        n,m=rng.randint(1,7),rng.randint(1,7)
        z=D*rng.randint(2,10)+10
        X=rng.sample(range(-z,z),n)
        Y=rng.sample(range(-z,z),m)
        check_pair(X,Y,D,stats,True)
    cache["random_full_search"]=dict(stats)
    stats=Counter()
    for _ in range(nt):
        D=rng.randrange(3,26)
        q=rng.randrange(D+1,D+D//2+1)
        p=rng.randrange(q-D,2*D-q+1)
        R={(0,0),(q,p)}
        if rng.randrange(4):
            r=rng.randint(1,(q+p-D)//2)
            a=(rng.randint(r,q+p-D-r),D+r)
            if rng.randrange(2):a=(q-a[0],p-a[1])
            R.add(a)
        for j in range(32):
            e=(rng.randint(-D,q+D),rng.randint(-D,p+D))
            if 0<=sum(e)<=q+p and all(abs(abs(e[0]-x)-abs(e[1]-y))<=D for x,y in R):
                R.add(e)
        if rng.randrange(2):
            R.add((-3*D,3*D+rng.randint(q+p-D,D)))
        X={x for x,y in R};Y={y for x,y in R}
        assert check(R,X,Y,D)
        if not widths(X,Y,D):stats['non_strip']+=1
        sol=candidates(X,Y,q,p,D,stats)
        assert sol and check(sol,X,Y,D),(X,Y,q,p,D,R)
    cache["known_witness_anchor_search"]=dict(stats)
    cache["paths_against_exhaustion"]=check_paths(rng,nt)
    stats=Counter()
    for _ in range(nt):
        t=rng.randint(1,20)
        X={0,12*t,20*t,21*t};Y={0,15*t,16*t,18*t}
        for k in range(rng.randint(0,3)):
            rng.choice([X,Y]).add(rng.randint(-3*t,23*t))
        check_pair(X,Y,6*t+rng.randint(-max(t//3,1),max(t//3,1)),stats)
    cache["perturbed_beyond_strip"]=dict(stats)
    assert exact([0,12,20,21],[0,15,16,18])[0]==3
    a=Fraction(3,10**28+3)
    dist,E=exact([a*x-2 for x in (0,12,20,21)],[a*y+7 for y in (0,15,16,18)])
    assert dist==3*a and E
    cache["rational_scale_test"]=True
    cache["seed"]=seed
    return cache
if __name__=='__main__':print(json.dumps(trial(**json.loads(sys.argv[1] if len(sys.argv)>1 else '{}')),indent=2))
