"""Independent finite checks of the six-cell groupoid example and clock lemmas.
Run python -B review/homotopy/extra.py from the R2 root. Standard library only.
"""
from itertools import product, combinations_with_replacement
from fractions import Fraction as F
from collections import Counter
from bisect import bisect_right
from math import floor
import json
from check import N0, N1, N2, N3, M0, M1, M2, M3, identity, py, px, mx, twist, allowed

# Indices 0,...,5 stand for half-unit cells, and lane 0 means M.
nodes = tuple(product((0, 1), range(6)))
stages = ((M0,M1,M1,M2,M2,M3), (N0,N1,N1,N2,N2,N3))
lane = ((identity,identity,identity,identity,px),
        (identity,identity,identity,identity,py))
cross = ((identity,identity,identity,py),
         (identity,twist,twist,mx))

def le(p,q):
    return q[1] >= p[1] + 2*(p[0] != q[0])

def phi(p,q,v):
    a,t = p
    b,u = q
    assert le(p,q)
    if a != b:
        v = cross[a][t](v)
        t += 2
    for i in range(t,u):
        v = lane[b][i](v)
    return v

def compositor(p,q,r):
    return int((p[0],q[0],r[0]) == (0,1,0))

def test_compositors():
    arrows, triples, quadruples, quintuples = 0,0,0,0
    marked = 0
    for p in nodes:
        data = stages[p[0]][p[1]]
        for q in nodes:
            if not le(p,q): continue
            assert allowed(data, stages[q[0]][q[1]], lambda z:phi(p,q,z))
            arrows += 1
            for r in nodes:
                if not le(q,r): continue
                l = compositor(p,q,r)
                marked += l
                triples += 1
                for v in data.space:
                    raw = phi(q,r,phi(p,q,v))
                    signed = tuple(((-1)**l * a) % 3 for a in raw)
                    assert signed == phi(p,r,v)
                for u in nodes:
                    if not le(u,p): continue
                    quadruples += 1
                    assert (compositor(u,q,r)+compositor(u,p,q)) % 2 == (
                        compositor(u,p,r)+compositor(p,q,r)) % 2
                    for v in nodes:
                        if not le(v,p): continue
                        quintuples += 1
                        # A morphism u->v in E_p, then transport along two arrows.
                        # The exponent difference on either side is the same
                        # correction stemming from the twofold transport.
                        left = (compositor(v,q,r) + compositor(v,p,q) + compositor(v,p,r))
                        right = (compositor(u,q,r) + compositor(u,p,q) + compositor(u,p,r))
                        assert (left-right) % 2 == 0 and left%2 == l
    # The same compositor choice fails if three switches are available.
    u,p,q,r = ((0,0),(1,2),(0,4),(1,6))
    assert (compositor(u,q,r)+compositor(u,p,q))%2 != (
        compositor(u,p,r)+compositor(p,q,r))%2
    return dict(arrows=arrows, triples=triples, nontrivial=marked, quadruples=quadruples,
                quintuples=quintuples)

def test_periodic():
    count=0
    for cuts in ((-5,0,4,7),(3,7,10),(0,),(0,2,4,6),(0,1,2,3,4)):
        for s in (F(1,2),F(2,3),F(7,3),F(2),F(5),F(17,2)):
            T=cuts[0]-2
            xi=F(1,10000)
            def select(t):
                u=max(a+s*floor((t-a)/s) for a in cuts)
                return T+(1+xi/s)*(u-T)
            for k in range(-200,201):
                t=F(k,8)
                assert select(t+s)==select(t)+s+xi
                assert bisect_right(cuts,t)==bisect_right(cuts,select(t))
                count+=1
    return count

def test_metrics():
    # A nonexpanding quotient example with a common 3 by 3 grid and
    # different coordinate-forgetting schedules with simultaneous cost 1.
    # Indices 1..4 encode radius cells, terminal simplex at 5.
    pts=tuple(product(range(3),repeat=2))
    sf=( (0,1),(0,),(0,),() )
    sg=( (0,1),(0,1),(0,),(0,) )
    def d(x,y,seq):
        if x==y: return 0
        ret=1
        for i,coords in enumerate(seq, 1):
            sup=max((abs(x[j]-y[j]) for j in coords),default=0)
            ret=max(ret,min(i+1,F(5,2)*sup))
        return ret
    errors=[]
    pairs=0
    for x,y in product(pts, repeat=2):
        errors.append(abs(d(x,y,sf)-d(x,y,sg)))
        for seq in (sf,sg):
            for z in pts: assert d(x,y,seq)<=d(x,z,seq)+d(z,y,seq)
            for j in range(8):
                t=1+F(j,2)
                sup=max((abs(x[u]-y[u]) for u in seq[floor(t)-1]),default=0)
                assert (d(x,y,seq)<=t)==(F(5,2)*sup<=t)
                pairs+=1
    assert max(errors)==1
    return {"threshold_checks":pairs,"max_half_distortion":1}

if __name__=="__main__":
    print(json.dumps(dict(groupoids=test_compositors(), periodic_checks=test_periodic(),
                          metrics=test_metrics()),indent=2))
