"""Test the independent line solver with both anchors forced, ignoring strips.
Check by direct feasibility on every extension of a small forced instance.
"""
from itertools import combinations,product
from random import Random
from collections import Counter
from line_decide import oriented,decide,projection,feasible,COUNTS,ok
from json import dumps
rng=Random(2338)
def brute(X,Y,D,q,p):
    anchor={(0,0),(q,p)}
    C={e for e in product(X,Y) if 0<=sum(e)<=p+q and all(ok(e,a,D)for a in anchor)}
    def rec(C,X,Y):
        if not X and not Y:return set()
        options=[[e for e in C if e[0]==x]for x in X]+[[e for e in C if e[1]==y]for y in Y]
        for e in min(options,key=len):
            S=rec([f for f in C if e!=f and ok(e,f,D)], X-{e[0]},Y-{e[1]})
            if S is not None:return S|{e}
        return None
    ans=rec(C,X-{0,q},Y-{0,p})
    return None if ans is None else ans|anchor

def trial(X,Y,D,q,p):
    a=brute(X,Y,D,q,p)
    b=oriented(X,Y,q,p,D)
    assert bool(a)==bool(b),(X,Y,D,q,p,a,b)
    if b:
        cnt['yes']+=1
        assert projection(b)==(X,Y) and feasible(b,D)
    else:cnt['no']+=1
cnt=Counter()
def extra(n):
    for i in range(n):
        D=rng.randint(2,25)
        q=rng.randint(D//2+1,D*3//2)
        p=rng.randint(max(1,D+1-q,q-D),min(q,2*D-q))
        X={0,q};Y={0,p}
        C={(x,y)for x in range(-D,q+D+1)for y in range(-D,p+D+1)if
            0<=x+y<=q+p and ok((x,y),(0,0),D) and ok((x,y),(q,p),D)}
        narrow=[e for e in C if not (q+p-D<=sum(e)<=D)]
        for _ in range(rng.randint(0,5)):
            x,y=rng.choice(narrow)
            X.add(x);Y.add(y)
        if rng.randrange(2):Y.add(rng.randint(-D,p+D))
        if rng.randrange(2):X.add(rng.randint(-D,q+D))
        trial(X,Y,D,q,p)
def grid(m):
    for D in range(2,m+1):
        for q in range(D+1,D*3//2+1):
            for p in range(q-D,2*D-q+1):
                Xset=set(range(-D//2,q+D//2+1))-{0,q}
                Yset=set(range(-D,p+D+1))-{0,p}
                for i,j in combinations(sorted(Xset),2):
                    for a,b in combinations(sorted(Yset),2):
                        trial({0,q,i,j},{0,p,a,b},D,q,p)
if __name__=='__main__':
    grid(4);extra(7000)
    print(dumps(dict(stats=cnt,paths=COUNTS),indent=2))
