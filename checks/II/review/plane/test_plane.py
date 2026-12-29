"""Independent exhaustive and seeded checks of plane.solve, using the Python standard library."""
from collections import Counter
from itertools import permutations, product, combinations
from random import Random
from decimal import Decimal, getcontext
import json
from plane import solve, table, worst, compare, sr2, leq_form

rng=Random(202612290607)
totals=Counter()
events=Counter()


def all_covers(n,m):
    # Every covering relation has a subrelation of this form.
    for targets in product(range(m),repeat=n):
        rest=sorted(set(range(m))-set(targets))
        edges0=list(enumerate(targets))
        for more in product(range(n),repeat=len(rest)):
            yield edges0+list(zip(more,rest))


def all_plans(A,B):
    # A feasible support with integral row/column sums contains an integral flow.
    X=[i for i,a in enumerate(A) for _ in range(a)]
    Y=[j for j,b in enumerate(B) for _ in range(b)]
    assert len(X)==len(Y)
    for t in sorted(set(permutations(Y))):
        yield set(zip(X,t))


def check(X,Y,mode,A=None,B=None,exhaustive=True):
    dx,dy=table(X),table(Y)
    n,m=len(X),len(Y)
    t,R=solve(X,Y,mode,A,B,events)
    totals["instances"]+=1
    totals[mode]+=1
    assert {i for i,j in R}==set(range(n)) and {j for i,j in R}==set(range(m))
    if mode!="corr":
        assert all(sum(h for (k,j),h in R.items() if k==i)==(1 if mode=="bij" else A[i]) for i in range(n))
        assert all(sum(h for (i,k),h in R.items() if k==j)==(1 if mode=="bij" else B[j]) for j in range(m))
    val=worst(dx,dy,R)
    assert compare(val,t,1,28)<=0
    if not exhaustive:
        return
    if mode=="corr":
        candidates=all_covers(n,m)
    elif mode=="mass":
        candidates=all_plans(A,B)
    else:
        candidates=(list(enumerate(t)) for t in permutations(range(n)))
    opt=None
    for Q in candidates:
        totals["brute_force_supports"]+=1
        c=worst(dx,dy,Q)
        if opt is None or compare(c,opt)<0:
            opt=c
    assert compare(t,opt)<=0 and compare(val,opt,1,28)<=0,(X,Y,mode,A,B,t,R,opt,val)
    totals["brute_force_instances"]+=1
    totals["zero_optimum"]+=int(compare(opt,(0,0))==0)
    totals["optimal_witness"]+=int(compare(val,opt)==0)


def arithmetic():
    getcontext().prec=100
    for k in range(5000):
        a,b,d=(rng.randrange(-10**12,10**12) for _ in range(3))
        c,e=(rng.randrange(10**12) for _ in range(2))
        s=Decimal(a)+Decimal(b)*Decimal(c).sqrt()+Decimal(d)*Decimal(e).sqrt()
        assert sr2(a,b,c,d,e)==(1 if s>0 else -1 if s<0 else 0)
        h,j=sorted((rng.randrange(10**9),rng.randrange(10**9)),reverse=True)
        v=abs(Decimal(a)+Decimal(b)*Decimal(c).sqrt())
        u=Decimal(e).sqrt()*(Decimal(h).sqrt()-Decimal(j).sqrt())*Decimal(27)/Decimal(20)
        assert leq_form(a,b,c,e,(h,j),27,20)==(v<=u)
    for k in range(500):
        assert sr2(0,1,k,-1,k)==0
        assert sr2(0,2,k,-1,4*k)==0
        assert leq_form(k,-1,2,1,(max(k*k,2),min(k*k,2)))
        assert not leq_form(k,-1,2,1,(max(k*k,2),min(k*k,2)),1,2)
    totals["arithmetic_tests"]=12000


def small():
    # All ordered pairs from one small universe, including tall, thin and unequal sizes.
    points=[(0,0),(0,14),(2,7),(800,0),(300,550)]
    groups=[c for k in range(1,4) for c in combinations(points,k)]
    for X in groups:
        for Y in groups:
            check(X,Y,"corr")
            if len(X)==len(Y):
                check(X,Y,"bij")
    for k in range(225):
        n=rng.randint(2,6)
        s=rng.choice([0,1,2])
        if s==0:
            X=rng.sample([(i,j) for i in range(6) for j in range(3)],n)
            Y=rng.sample([(5*i+1,5*j-5) for i in range(6) for j in range(3)],n)
        else:
            X=[(0,0),(23000,0)]
            for i in range(2,n):
                X.append((10000+rng.randrange(-3,4),160*i+rng.randrange(0,30)))
            if s==1 and n>=3:
                X[2]=(5000,15300)
            if k%8==0:
                Y=[(500-y,x+6) for x,y in X]
            else:
                Y=[(500-y+rng.randrange(-3,4),x+6+rng.randrange(-3,4)) for x,y in X]
            rng.shuffle(Y)
        check(X,Y,"bij")
        if n<=4:
            check(X,Y,"corr")
            a=[1]*n
            b=[1]*n
            for _ in range(rng.randint(0,6-n)):
                a[rng.randrange(n)]+=1
                b[rng.randrange(n)]+=1
            check(X,Y,"mass",a,b)
            check(X,Y[:-1],"mass",a,b[:-2]+[b[-1]+b[-2]])
            check(Y,X[:-1],"corr")


def bands():
    # Deliberately include central points, connected wide gates and independent signs.
    for k in range(40):
        indices=list(range(4))
        X=[(0,0),(500000,0)]
        Y=[(0,0),(500000,0)]
        for j in indices:
            shift=rng.randrange(-25,26)
            flip=1-2*rng.randrange(2)
            # threshold near 10. Vertical spread 140, with a central point.
            for x,h in [(0,0),(0,70),(0,140),(13,35),(25,112),(31,174)]:
                x+=100000*(j+1)
                X.append((x,h))
                Y.append((x,flip*h+shift))
        Y[2]=(Y[2][0],Y[2][1]+10)
        a=[rng.randrange(1,30) for _ in range(len(X))]
        b=list(a)
        # Also vary some masses across points with equal horizontal projection.
        if k%3==1:
            b[2],b[3]=b[3],b[2]
        check(X,Y,"mass",a,b,False)
        if k<10:
            check(X,Y,"bij",exhaustive=False)
            check(X,Y,"corr",exhaustive=False)


if __name__=="__main__":
    arithmetic()
    small()
    bands()
    assert all(events[s] for s in ("tall_success","thin_success","wide","central_edges","sat","zero","large"))
    results={"test_counts":dict(totals),"algorithm_counts":dict(events)}
    expected={'algorithm_counts': {'blocks': 14401, 'central_edges': 566, 'frames': 4022, 'large': 3819, 'narrow': 12386, 'sat': 890, 'tall': 1084, 'tall_success': 220, 'thin': 2555, 'thin_success': 866, 'trials': 7300, 'wide': 6811, 'zero': 383}, 'test_counts': {'arithmetic_tests': 12000, 'bij': 460, 'brute_force_instances': 1591, 'brute_force_supports': 183237, 'corr': 893, 'instances': 1651, 'mass': 298, 'optimal_witness': 928, 'zero_optimum': 131}}
    assert results==expected,results
    print(json.dumps(results,sort_keys=True,indent=2))
