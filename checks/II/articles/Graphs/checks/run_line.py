"""Cross-check both signs of the line decision, including calls forced past
the width-one strip test. No third-party software required."""
from line_decide import distance,decide, feasible, projection, COUNTS, ok, oriented, controlled
from itertools import combinations,combinations_with_replacement,product
from random import Random
from collections import Counter
from json import dumps
rng=Random(34231)
def brute(X,Y,D):
    # Independent exact search on arbitrary covers
    def rec(C,X,Y):
        if not X and not Y:return True
        options=[[e for e in C if e[0]==x]for x in X]+[[e for e in C if e[1]==y]for y in Y]
        for e in min(options,key=len):
            if rec([f for f in C if e!=f and ok(e,f,D)], X-{e[0]},Y-{e[1]}):return True
        return False
    return rec(list(product(X,Y)),set(X),set(Y))
stats=Counter()
def trial(X,Y,D):
    yes=brute(X,Y,D)
    got=decide(X,Y,D)
    assert yes==bool(got),(X,Y,D,yes,got)
    assert not got or (feasible(got,D) and projection(got)==(set(X),set(Y)))
    stats["yes"if yes else "no"]+=1
def anchored(iterations):
    for i in range(iterations):
        D=rng.randrange(2,22)
        q=rng.randrange(D+1,3*D//2+1)
        p=rng.randrange(q-D,2*D-q+1)
        W=q+p
        R={(0,0),(q,p)}
        # Bias towards the difficult vertical exterior groups.
        for _ in range(3):
            t=rng.randint(1,(W-D)//2)
            x=rng.randrange(t,W-D-t+1)
            e=(x,D+t)
            if all(ok(e,a,D) for a in R):R.add(e)
        for _ in range(12):
            e=(rng.randrange(-D//2,q+D//2+1),rng.randrange(-D,p+D+1))
            if 0<=sum(e)<=W and all(ok(e,a,D)for a in R):R.add(e)
        X,Y=projection(R)
        got=oriented(X,Y,q,p,D)
        assert got and projection(got)==(X,Y) and feasible(got,D),(R,D,q,p)
        stats['fixed anchors only']+=1
if __name__=='__main__':
    proxy=([0,12,20,21],[0,15,16,18])
    for d in [4,5,6,7]:trial(*proxy,d)
    cases=[(0,)+X for n in range(4)for X in combinations(range(1,9),n)]
    for X,Y in combinations_with_replacement(cases,2):
        for d in range(5):trial(X,Y,d)
    for _ in range(2400):
        X=rng.sample(range(14),rng.randrange(2,7))
        Y=rng.sample(range(15),rng.randrange(2,7))
        trial(X,Y,rng.randrange(0,8))
    for _ in range(700):
        X=set(proxy[0]);Y=set(proxy[1])
        if rng.randrange(2):X.add(rng.randrange(-7,26))
        if rng.randrange(2):Y.add(rng.randrange(-7,26))
        trial(X,Y,rng.randrange(5,7))
    anchored(500)
    from fractions import Fraction
    for _ in range(100):
        X={Fraction(rng.randrange(-14,21),rng.randrange(1,6))for _ in range(rng.randrange(1,6))}
        Y={Fraction(rng.randrange(-16,15),rng.randrange(1,6))for _ in range(rng.randrange(1,6))}
        gh,S=distance(X,Y)
        A={abs(x-z)for x in X for z in X};B={abs(x-z)for x in Y for z in Y}
        prev=max((abs(x-y)for x in A for y in B if abs(x-y)<2*gh),default=-1)
        assert projection(S)==(X,Y)and feasible(S,2*gh)
        if prev>=0: assert not brute(X,Y,prev)
        stats['rational optima']+=1
    print(dumps(dict(stats=stats,paths=COUNTS),indent=2,sort_keys=True))
