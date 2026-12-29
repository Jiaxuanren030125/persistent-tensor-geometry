"""Exhaustive finite check of the exact total-count theorem.

On the half-coordinate grid with integer births and deaths the possible
uncentred boundaries at scale t are x and x-t for original endpoints x.
The graph and their order are constant between integer t. After centring,
every nonempty slot endpoint has form x+t/2 or x-t/2 on each such piece.
For the comparison from t+1 to t, endpoint order can therefore change at
half-integers. Testing the quarter mesh checks both endpoints and interiors.
This observation is only used for the finite code below.
"""
from itertools import combinations_with_replacement
from functools import lru_cache
from verify import core
from pathlib import Path
import json
import sys


def bottleneck(A,B):
    # Ordinary physical cost, from bars in quarter half-units.
    if not A:
        return max((d-c for c,d in B),default=0)
    a,b=A[0]
    best=max(b-a,bottleneck(A[1:],B))
    for j,(c,d) in enumerate(B):
        cost=2*max(abs(a-c),abs(b-d))
        if cost<best:
            best=min(best,max(cost,bottleneck(A[1:],B[:j]+B[j+1:])))
    return best


@lru_cache(None)
def pruning(X,t):
    cuts=sorted({z for a,b in X for z in (a,b,a-t,b-t)})
    st={}
    for p,q in zip(cuts,cuts[1:]):
        for i in core(X,p,t):
            if i not in st:
                st[i]=[p,p]
            assert st[i][1]==p
            st[i][1]=q
    # Endpoints in doubled quarter units.
    return tuple(sorted((2*b+t,2*d+t) for b,d in st.values()))


@lru_cache(None)
def inject(A,B):
    if len(A)>len(B):
        return False
    if not A:
        return True
    x,y=A[0]
    return any(a<=x and y<=b and inject(A[1:],B[:j]+B[j+1:])
               for j,(a,b) in enumerate(B))


def run():
    bound=7
    intervals=[(4*i,4*j) for i in range(bound) for j in range(i+1,bound+1)]
    four=("--four" in sys.argv)
    diagrams=[list(combinations_with_replacement(intervals,m)) for m in range(5 if four else 4)]
    results={}
    for n in ([4] if four else [1,2,3]):
        best0=best=seen=zero=allscales=0
        for a in range(n//2+1):
            for X in diagrams[a]:
                for Y in diagrams[n-a]:
                    if a==n-a and X>Y:
                        continue
                    seen+=1
                    if not (inject(pruning(X,4),pruning(Y,0)) and
                            inject(pruning(Y,4),pruning(X,0))):
                        continue
                    zero+=1
                    dist=bottleneck(X,Y)
                    best0=max(best0,dist)
                    if all(inject(pruning(X,t+4),pruning(Y,t)) and
                           inject(pruning(Y,t+4),pruning(X,t))
                           for t in range(1,4*bound+1)):
                        allscales+=1
                        best=max(best,dist)
        assert best0==4*(2*n-1) and best==4*max(1,2*n-2)
        results[str(n)]=dict(pairs=seen,zero_comparison=zero,all_scales=allscales,
                              max_zero=best0//4,max_all=best//4)
    counter=0
    for m in range(1,21):
        X=((0,4*m),)+tuple((2*j,2*j+2*m) for j in range(m))
        for t in range(2,4*m+1):
            for p in range(0,4*m-t):
                assert not core(X,p,t)
                counter+=1
    results['sharp_family_cells']=counter
    return results


if __name__=='__main__':
    report=json.dumps(run(),indent=2,sort_keys=True)+'\n'
    print(report,end='')
    out=Path(__file__).with_name('count-four.json' if '--four' in sys.argv else 'count.json')
    if out.exists():
        assert out.read_text(encoding='utf8')==report
    else:
        out.write_text(report,encoding='utf8')
