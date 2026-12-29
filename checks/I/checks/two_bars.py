"""Recompute C_t from the defining linear relations on a finite set of test scales.
No use of the five cases inside the computation. For a direct sum of intervals all
matrix units are available on overlapping labels and the core is coordinatewise.
"""
import itertools,json,sys
from pathlib import Path
S=8
T=4*S
B=16*S

def require(b,*d):
    if not b:raise ValueError(*d)
def actual(l,h):
    bars=[(0,B),(T,T+l)]
    A=[(i,j) for i,(a,b) in enumerate(bars) for j,(c,d) in enumerate(bars)
            if c-h<=a<d-h<=b]
    def point(p):
        src={i for i,(a,b) in enumerate(bars) if a<=p<b}
        tgt={i for i,(a,b) in enumerate(bars) if a<=p+h<b}
        maps=[(i,j) for i,j in A if i in src and j in tgt]
        I=src
        while True:
            new={x for x in I if all(j in I & tgt for i,j in maps if i==x)}
            if new==I:break
            I=new
        K=I-tgt
        while True:
            new=K|{j for i,j in maps if i in K}
            if new==K:break
            K=new
        require(K<=I)
        return tuple(sorted(I-K))
    return [point(p) for p in range(0,B+1)]
def prediction(l,h):
    lo= T+l-h if T<=h<T+l else 0
    hi= T if B-T-l<=h<B-T else B-h
    return [tuple(i for i,(a,b) in enumerate(((lo,hi),(T,T+l-h))) if a<=p<b) for p in range(B+1)]
def intervals(l,h):
    points=actual(l,h);require(points==prediction(l,h),l,h)
    return [(min(pts),max(pts)+1) for k in (0,1) if (pts:=[p for p,m in enumerate(points) if k in m])]
def fits(s,t,b):
    if len(s)>len(t):return False
    return any(all(x<=a+b and c+b<=y for (a,c),(x,y) in zip(s,z)) for z in itertools.permutations(t,len(s)))
def test():
    Q=range(S,2*S+1)
    res={(l,h):intervals(l,h) for l in Q for h in range(B+4*S+1)}
    trials=0
    for m in Q:
        for l in Q:
            for b in range(2*S+1):
                trials+=1
                ok=all(fits(res[a,h+2*b],res[c,h],b) for a,c in ((l,m),(m,l)) for h in range(B+1))
                require(ok==(b>=max(l,m) or b==0 and m==l),l,m,b,ok)
    return dict(denominator=S,fibre_tests=len(res)*(B+1),delay_tests=trials,
                use='half-open integer steps scaled by 1/8, h=2t')
if __name__=='__main__':
    r=test();path=Path(__file__).with_suffix('.json')
    if '--write'in sys.argv:path.write_text(json.dumps(r,indent=2)+'\n',encoding='utf8')
    else:require(r==json.loads(path.read_text(encoding='utf8')))
    print(r)
