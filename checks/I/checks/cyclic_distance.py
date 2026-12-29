"""Exact integral distance on the horizontal cyclic models of section 14.
Input lists of (height, cycle_length) with the same multiset of lengths.
The code implements the integral test in section 15, not its LP relaxation.
Heights may be integers or Fraction. The values used by the test suite are integers.
No external library required. The subset test takes exponential time per layer.
"""
from itertools import permutations,product
from collections import defaultdict
from math import isqrt
import json,sys
from pathlib import Path
from functools import lru_cache

@lru_cache(None)
def divisors(v):
    a={x for x in range(1,isqrt(v)+1) if v%x==0}
    return tuple(sorted(a|{v//x for x in a}))
def valuation(v,p):
    j=0
    while v%p==0:
        v//=p
        j+=1
    return j
def ordered(rows):
    if any(type(n) is not int or n<=0 for _,n in rows):
        raise ValueError('Cycle lengths must be positive integers')
    return sorted(rows,key=lambda x:x[0])
def prepare(X,Y):
    X=ordered(X);Y=ordered(Y)
    if sorted(n for x,n in X)!=sorted(n for y,n in Y):
        raise ValueError('The two cycle-length multisets must agree')
    divs=sorted({s for x,n in X for s in divisors(n)})
    primes=[p for p in divs if len(divisors(p))==2]
    radii={p:0 for p in [0]+primes}
    layers=[]
    for s in divs:
        A=[(x,n) for x,n in X if n%s==0]
        B=[(y,n) for y,n in Y if n%s==0]
        n=len(A);unique=[]
        row0=tuple(range(n))
        for p in [0]+primes:
            targets=defaultdict(list)
            for j,(y,l) in reversed(list(enumerate(B))):
                targets[valuation(l,p) if p else 0].append(j)
            pi=tuple(targets[valuation(l,p) if p else 0].pop() for x,l in A)
            radii[p]=max(radii[p],max(abs(A[i][0]-B[j][0]) for i,j in enumerate(pi)))
            if pi not in unique:unique.append(pi)
        # minimum upper bound, row count i, column count j with j=number of assigned slots
        U=[[min(sum(d<i for d in pi[:j]) for pi in unique) for i in range(n+1)] for j in range(n+1)]
        cost=[[abs(x-y) for y,l in B] for x,k in A]
        layers.append((s,A,B,cost,U,unique))
    return layers,radii

def layer_distance(layer):
    s,A,B,cost,U,perms=layer
    n=len(A)
    previous={0:0}
    parent={}
    for k in range(n):
        current={}
        for subset,old in previous.items():
            for j in range(n):
                bit=1<<j
                if subset&bit:continue
                nxt=subset|bit
                trial=max(old,cost[k][j])
                if nxt in current and current[nxt]<=trial:continue
                if not all((nxt&((1<<i)-1)).bit_count()<=U[k+1][i] for i in range(1,n)):continue
                current[nxt]=trial;parent[nxt]=(subset,j)
        previous=current
    mask=(1<<n)-1;distance=previous[mask]
    path=[]
    while mask:
        mask,j=parent[mask];path.append(j)
    return distance,tuple(reversed(path))

def brute(layer):
    s,A,B,cost,U,perms=layer
    n=len(A);best=None
    for w in permutations(range(n)):
        if all(sum(d<i for d in w[:j])<=U[j][i] for i in range(n) for j in range(n)):
            c=max(cost[i][j] for i,j in enumerate(w))
            if best is None or best>c:best=c
    return best

def compare(X,Y,validate=False):
    layers,radii=prepare(X,Y)
    plans={s:layer_distance(L) for L in layers for s in [L[0]]}
    if validate:
        for L in layers:
            assert brute(L)==plans[L[0]][0]
    val=max([0]+[c for c,w in plans.values()])
    lower=max(radii.values())
    assert lower<=val<=3*lower
    return val,lower,radii,plans

def report():
    parts=[(5,11,6),(10,11,1),(15,6,1)]
    rows=lambda blocks:[(t,l) for t,ls in enumerate(blocks) for l in ls]
    a,b=rows(parts),rows(parts[1:]+parts[:1])
    value,delta,by_p,plans=compare(a,b)
    assert (value,delta)==(2,1)
    count=0;defects=0;rat=0
    worst=None
    for n in (2,3,4):
        # Four sites if n=4, all ordered cycle lists on each side for a six-element alphabet.
        lhs=defaultdict(list)
        for seq in product((1,2,3,4,6,12),repeat=n):
            lhs[tuple(sorted(seq))].append(seq)
        for group in lhs.values():
            for i,l in enumerate(group):
                for r in group[i:]:
                    value,low,_,_=compare(list(enumerate(l)),list(enumerate(r)),True)
                    count+=1
                    if low<value:defects+=1
                    if low>0 and value/low>rat:
                        rat=value/low;worst=(l,r,value,low)
    return dict(section13=dict(integer=2,local=1,by_characteristic=by_p,plans=plans),
                exhaustive=dict(pairs=count,strict_gap=defects,max_observed_ratio=rat,
                                witness=worst,n_slots=[2,3,4],lengths=[1,2,3,4,6,12]))
if __name__=='__main__':
    r=json.dumps(report(),indent=2)+chr(10)
    f=Path(__file__).with_suffix('.json')
    if '--verify' in sys.argv:
        assert json.loads(f.read_text())==json.loads(r)
    else:f.write_text(r)
    print(r)
