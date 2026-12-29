"""Check the extremal generator criterion on small complete flag systems.

The calculation uses sets of actual vectors, intersections and sums of
subspaces. Permuting whole flags leaves the measured quantities unchanged.
The first flag is fixed in a standard basis by simultaneous base change.
"""
from itertools import combinations_with_replacement, product
from math import comb
from functools import lru_cache

def check(q,n,s):
    points=list(product(range(q),repeat=n))
    index={x:i for i,x in enumerate(points)}
    def bits(vs):
        return sum(1<<index[x] for x in set(vs))
    def members(p):
        while p:
            w=p&-p
            yield points[w.bit_length()-1]
            p-=w
    def dim(p):
        return powers[p.bit_count()]
    powers={q**i:i for i in range(n+1)}
    one=1
    full=(1<<len(points))-1
    @lru_cache(None)
    def plus(a,b):
        if a&b==a:return b
        if a&b==b:return a
        return bits(tuple((y+z)%q for y,z in zip(u,v)) for u in members(a) for v in members(b))
    lines=sorted({bits(tuple((r*a)%q for a in v) for r in range(q)) for v in points[1:]})
    if n==2:
        flags=[(one,p,full) for p in lines]
    elif n==3:
        planes=sorted({bits(x for x in points if sum(y*z for y,z in zip(x,v))%q==0) for v in points[1:]})
        flags=[(one,p,r,full) for p in lines for r in planes if r&p==p]
    else:raise ValueError
    first=tuple(bits(x for x in points if not any(x[j:])) for j in range(n+1))
    assert first in flags
    # Every potential generator comes from a strictly positive index tuple.
    cells=list(product(range(1,n+1),repeat=s))
    lower=[[tuple(z-int(i==j) for j,z in enumerate(a)) for i in range(s)] for a in cells]
    expected=[max(0,sum(a)-(s-1)*n) for a in cells]
    bound=comb(n+s-2,s-1)
    dist={}
    for rest in combinations_with_replacement(flags,s-1):
        local={};mu=0;generic=True
        for a,pred,e in zip(cells,lower,expected):
            val=first[a[0]]
            for i,F in enumerate(rest,1):
                val&=F[a[i]]
            if val==one:
                if e:generic=False
                continue
            local[a]=val
            total=one
            for v in pred:total=plus(total,local.get(v,one))
            assert total&val==total
            actual=dim(val)
            mu+=actual-dim(total)
            if actual!=e:generic=False
        assert mu<=bound
        assert (mu==bound)==generic
        dist[mu]=dist.get(mu,0)+1
    assert (bound in dist)==(s<=q+1)
    print('q,n,s',q,n,s,'cases',sum(dist.values()),'generator distribution',dict(sorted(dist.items())))
    return sum(dist.values())
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    total=0
    for q in [2,3,5]:
        for s in [3,4,5]:total+=check(q,2,s)
    for q in [2,3]:
        for s in [3,4]:total+=check(q,3,s)
    total+=check(2,3,5)
    print('PASS complete flag checks',total)
