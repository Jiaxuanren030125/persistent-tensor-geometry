from random import Random
from itertools import product
from collections import deque
from fractions import Fraction as F
from pathlib import Path
import sys
rng=Random(34731)
def formula(bars,h):
    # h=2t, all interval endpoints are ordinary
    g = [[] for b in bars]
    for i,(a,b) in enumerate(bars):
        for j,(c,d) in enumerate(bars):
            if c<=a and d<=b+h:g[i].append(j)
    L = [None]*len(bars)
    for i in sorted(range(len(bars)),key=lambda i:bars[i][1]):
        if L[i] is not None:continue
        L[i]=bars[i][1]
        q = deque([i])
        while q:
            v=q.popleft()
            for j in g[v]:
                if L[j] is None:
                    L[j]=L[v];q.append(j)
    return [(a,max(a,d-h)) for (a,b),d in zip(bars,L)]
def actual(bars,h):
    # count all actual maps; test on every event
    g = [[] for b in bars]
    for i,(a,b) in enumerate(bars):
        for j,(c,d) in enumerate(bars):
            if c<=a+h<d<=b+h:g[i].append(j)
    ans = [(a,a) for a,d in bars]
    events=sorted({x-y for b in bars for x in b for y in [0,h]})
    for p,nxt in zip(events,events[1:]):
        act={i for i,(a,d) in enumerate(bars) if a<=p<d}
        live={i for i,(a,d) in enumerate(bars) if a<=p+h<d}
        assert all(j in act for i in act for j in g[i] if j in live)
        K=act-live
        while True:
            K2=K|{j for i in K for j in g[i] if j in live}
            if K2==K:break
            K=K2
        for i in act-K:
            assert ans[i][1]==p
            ans[i]=ans[i][0],nxt
    return ans
if __name__=='__main__':
    n=0
    for T in range(2,11):
        for rep in range(20):
            bars=[]
            for i in range(13):
                a=rng.randrange(0,5)*T
                b=rng.randrange(1,7*T) if not a else rng.randrange(a+T,a+6*T)
                bars.append((a,b))
            for h in range(3*T):
                v=F(h,3)
                x,y=actual(bars,v),formula(bars,v)
                assert x==y,(bars,v,x,y)
                n+=1
    print('Random checks',n)
