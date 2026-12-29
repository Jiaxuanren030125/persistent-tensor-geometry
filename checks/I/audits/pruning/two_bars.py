"""Check two bars directly by the coordinate iteration from Definition 4.15.

Units are 1/16 on the real line. All tests are exact for the listed integer
birth grades and shifted grades, including the end point conventions.
"""
from functools import cache
from itertools import permutations
from pathlib import Path
import argparse
import json

S=16
long=12*S


@cache
def intervals(b, t):
    h=2*t
    B=((0,long),(b,b+2*S))
    A=[[j for j,(c,d) in enumerate(B) if c<=a+h<d<=u+h] for a,u in B]
    result=[[],[]]
    for p in range(0,long):
        I={i for i,(a,u) in enumerate(B) if a<=p<u}
        T={i for i,(a,u) in enumerate(B) if a<=p+h<u}
        while True:
            next_I={i for i in I if all(j in I for j in A[i] if j in T)}
            if next_I==I:
                break
            I=next_I
        K=I-T
        while True:
            next_K=K|{j for i in K for j in A[i] if j in T}
            if K==next_K:
                break
            K=next_K
        for i in I-K:
            result[i].append(p+t)
    out=[]
    for v in result:
        if v:
            assert list(range(v[0],v[-1]+1))==v
            out.append((v[0],v[-1]+1))
    return tuple(out)


def predicted(b,t):
    h=2*t
    a=b+2*S-h if b<=h<b+2*S else 0
    u=b if 10*S-b<=h<long-b else long-h
    return tuple((x+t,y+t) for x,y in [(a,u),(b,b+2*S-h)] if x<y)


@cache
def refines(X,Y):
    return any(all(y[0]<=x[0] and x[1]<=y[1] for x,y in zip(X,perm))
               for perm in permutations(Y,len(X)))


def run():
    formula=0
    for b in range(2*S,3*S+1,2):
        for t in range(long+1):
            assert intervals(b,t)==predicted(b,t)
            formula+=1
    pairs=0
    table=[]
    for b in range(2*S,3*S+1,2):
        for c in range(b,3*S+1,2):
            allowed=[]
            for beta in range(0,4*S+1):
                if all(refines(intervals(b,delta+beta),intervals(c,delta))
                       and refines(intervals(c,delta+beta),intervals(b,delta))
                       for delta in range(long//2+1)):
                    allowed.append(beta)
                pairs+=1
            assert allowed==([0] if b==c else [])+list(range(2*S,4*S+1)), (b,c,allowed)
            table.append([b,c,min(allowed)])
    return dict(denominator=S,forms=formula,thresholds=pairs,
                delta_grid=[0,long//2],distance_by_pair=table)


if __name__=="__main__":
    ag=argparse.ArgumentParser(description=__doc__)
    ag.add_argument("--write",action="store_true")
    ns=ag.parse_args()
    out=run()
    path=Path(__file__).with_name("two_bars.json")
    if ns.write:
        path.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n",encoding="utf8")
    else:
        assert json.loads(path.read_text(encoding="utf8"))==out
    print(json.dumps(out,sort_keys=True))
