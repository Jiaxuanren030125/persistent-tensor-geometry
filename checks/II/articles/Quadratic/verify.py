"""Independent finite checks of the marker correction and barcode claims.

Requires Python 3.10+ with assertions enabled. This is not a verification
of the global Hom calculation of the planar modules.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import random


def marker_checks(stats):
    """Compute all allowed public matrices on the left cap over three fields.

    Units are twice the half coordinate, so the midpoint between consecutive
    integer thresholds can be tested exactly by integer arithmetic.
    """
    d, w = 8, 800
    L = 3*d
    starts = [(-4*w, 2*d), (-3*w, d), (-2*w, 0)]
    vectors = [(1, 0), (0, 1), (1, 1)]
    def space(x, y):
        if max(x, y) >= L:
            return 0
        if x >= -L and y >= -8*w:
            return 4
        chosen = [i+1 for i, (a,b) in enumerate(starts) if x>=a and y>=b]
        if not chosen:
            return 0
        return chosen[0] if len(chosen)==1 else 4
    for t in range(L):
        # Captures every combinatorial cell of the old and translated cap.
        xs = {a+h for a in [-4*w,-3*w,-2*w,-L,L] for h in [-t-1,-t,-1,0]}
        ys = {a+h for a in [-8*w,0,d,2*d,L] for h in [-t-1,-t,-1,0]}
        for prime in [2,3,5]:
            def image(M,v):
                a,b,c,e=M
                x,y=v
                return ((a*x+b*y)%prime, (c*x+e*y)%prime)
            def contains(k,v):
                x,y=v
                return k==4 or (x==0 and y==0) or (
                    k==1 and y==0 or k==2 and x==0 or k==3 and x==y)
            def admissible(M):
                for (x,y),u in zip(starts,vectors):
                    y2=space(x+t,y+t)
                    if y2 and not contains(y2,image(M,u)):
                        return False
                return True
            operators=[M for M in product(range(prime),repeat=4) if admissible(M)]
            assert len(operators)==(prime if t<d else prime**4)
            old_lines={k:all(contains(k,image(M,vectors[k-1])) for M in operators)
                       for k in range(1,4)}
            stats['public_operator_families']+=1
            for x,y in product(xs,ys):
                old,shifted=space(x,y),space(x+t,y+t)
                if not shifted or not old:
                    continue
                survives=old==4 or old_lines[old]
                expected=old==4 or t<d
                assert survives==expected,(x,y,t,old,shifted)
                if t>=d and old!=4:
                    assert shifted==4
                    stats['discarded_solo_marker_samples']+=1
                stats['marker_cells']+=1
    # A concrete failure of the uncorrected rule. At t=d the third line
    # becomes a full space and a projection onto the first coordinate acts.
    assert space(-2*w,0)==3 and space(-2*w+d,d)==4


def core(bars,p,t):
    """Actual two coordinate-set iterations for a barcode at one point."""
    alive = {i for i,(a,b) in enumerate(bars) if a<=p<b}
    post = {j for j,(c,d) in enumerate(bars) if c<=p+t<d}
    edges={i:{j for j in post if bars[j][0]<=bars[i][0]+t and
                                bars[j][1]<=bars[i][1]+t} for i in alive}
    I=alive.copy()
    while True:
        change={i for i in I if edges[i]<=I}
        if change==I:
            break
        I=change
    K=I-post
    while True:
        change=K.union(*(edges[i] for i in K))
        if change==K:
            break
        K=change
    return I-K


def barcode_checks(stats):
    rng=random.Random(290126)
    for trial in range(750):
        bars=[]
        for _ in range(rng.randint(1,10)):
            a=rng.randint(-50,70)
            bars.append((a,a+rng.randint(1,60)))
        endpoints=sum(([a,b] for a,b in bars),[])
        for t in (2,3,5,9,13):
            for p in (rng.randint(-80,130) for _ in range(20)):
                y2=2*p+t
                pre={i for i,(a,b) in enumerate(bars) if 2*a<=y2<2*b}
                now=core(bars,p,t)
                assert now<=pre
                if pre-now:
                    assert any(abs(2*x-y2)<=t for x in endpoints)
                    stats['endpoint_loss_events']+=1
                stats['clock_tests']+=1
    for r in range(1,11):
        # Scale the half coordinates by 4r to avoid any rounding.
        scale=4*r
        bars=[(2*(i-1),i*scale) for i in range(1,r+1)]
        ends=[x for a,b in bars for x in (a,b)]
        critical={0,scale,scale-1,scale+1}
        critical.update(x-y for x in ends for y in ends if x>=y)
        # All critical points and an interior of each open critical interval.
        critical=sorted(critical|{(x+y)//2 for x,y in zip(sorted(critical),
                                       sorted(critical)[1:]) if x+1<y})
        for t in critical:
            probes={a+h for a in ends for h in (-1,0,-t,-1-t)}
            present=False
            for p in probes:
                present |= bool(core(bars,p,t))
                stats['proper_family_cells']+=1
            assert present==(t<scale),(r,t,present)
            stats['proper_family_scales']+=1


if __name__=='__main__':
    stats=Counter()
    marker_checks(stats)
    barcode_checks(stats)
    data=json.dumps(dict(stats),sort_keys=True,indent=2)+'\n'
    print(data,end='')
    record=Path(__file__).with_name('checks.json')
    if record.exists():
        assert record.read_text(encoding='utf8')==data
    else:
        record.write_text(data,encoding='utf8')
