"""Finite checks for the two extensions in Section 6 of Staircase.tex."""
import sys
from itertools import product
from random import Random
from pathlib import Path
import json
assert __debug__

def le(u,v): return all(a<=b for a,b in zip(u,v))
def shift(a,t): return tuple((u+t,v+t) for u,v in a)
def upper_subset(a,b): return all(any(le(v,u) for v in b) for u in a)
def upinter(a,b):
    return tuple(sorted(set((max(u,x),max(v,y)) for u,v in a for x,y in b)))
def supports(I,z):
    a,e=I
    return le(a,z) and not any(le(p,z) for p in e)

def order(I,J,t):
    return upper_subset(shift([I[0]],t),[J[0]]) and upper_subset(shift(I[1],t),J[1])

def principal(rng,a):
    u=(rng.randrange(4)*a,rng.randrange(4)*a)
    exit=tuple((u[0]+x*a,u[1]+y*a) for x,y in ((rng.randrange(7),rng.randrange(7)) for _ in range(4)) if x+y)
    return u,exit

def interpol(I,J,t,a):
    u=tuple(x+(y-x)*t//a for x,y in zip(I[0],J[0]))
    e=upinter([u],upinter(shift(I[1],-t),shift(J[1],t-a)))
    return u,e

def run():
    rng=Random(4032031)
    ans=dict(pairs=0,order_checks=0,nonempty_witnesses=0,metric_pairs=0,metric_entries=0)
    a=4
    for it in range(25000):
        I=principal(rng,a)
        J=principal(rng,a)
        if not order(I,J,a) or not order(J,I,a):continue
        if not supports(I,tuple(z+2*a for z in I[0])) and not supports(J,tuple(z+2*a for z in J[0])):continue
        P=[interpol(I,J,t,a) for t in range(a+1)]
        for X,Y in [(P[0],I),(P[-1],J)]:
            assert order(X,Y,0) and order(Y,X,0)
        for t,s in product(range(a+1),repeat=2):
            assert order(P[t],P[s],abs(t-s))
            ans['order_checks']+=1
        for t,K in enumerate(P):
            for k in range(16):
                z=tuple(rng.randint(0,44) for _ in range(2))
                if supports(K,z):
                    assert supports(I,tuple(x+t for x in z)) or supports(J,tuple(x+a-t for x in z))
                    ans['nonempty_witnesses']+=1
        ans['pairs']+=1
    def ultrametric(n):
        d=[[0]*n for _ in range(n)]
        sets=[[i] for i in range(n)]
        for r in range(1,n):
            rng.shuffle(sets)
            p,q=sets.pop(),sets.pop()
            for u,v in product(p,q):
                d[u][v]=d[v][u]=r
            sets.append(p+q)
        return d
    for _ in range(420):
        n=rng.randint(2,16)
        d=ultrametric(n)
        f=ultrametric(n)
        e=[[max(d[i][j],f[i][j]) for j in range(n)] for i in range(n)]
        cuts=[]
        for i in range(n):
            for j in range(i+1,n):
                for g,w in ((d,d[i][j]),(e,1)):
                    col=tuple(int(g[i][l]<g[i][j]) for l in range(n))
                    cuts.append((col,w,g[i][j]))
        for i in range(n):
            for j in range(i+1,n):
                diff=[(a,b) for col,a,b in cuts if col[i]!=col[j]]
                assert max(a for a,b in diff)==d[i][j]
                assert max(b for a,b in diff)==e[i][j]
                ans['metric_entries']+=1
        ans['metric_pairs']+=1
    return ans

if __name__=="__main__":
    ans=run()
    path=Path(__file__).with_name("geometry.json")
    print(ans)
    if "--write" in sys.argv:path.write_text(json.dumps(ans,sort_keys=True,indent=2)+"\n",encoding="utf8")
    else:assert json.loads(path.read_text(encoding='utf8'))==ans
