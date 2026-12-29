"""Independent partial matching enumeration for the exact rational command-line tool."""
from return_loss import loss,solve,bars
from fractions import Fraction as F
from random import Random
from itertools import product
from json import dumps

def brute(A,B,d):
    if not A:return sum((max(0,b-a-2*d) for a,b in B),F(0))
    (a,b),tail=A[0],A[1:]
    worst=brute(tail,B,d)+max(0,b-a-2*d)
    for i,(c,t) in enumerate(B):
        if max(abs(a-c),abs(b-t))<=d:worst=min(worst,brute(tail,B[:i]+B[i+1:],d))
    return worst

def main():
    rng=Random(2964)
    test_count=0; pairs=0
    def random_bars():
        return [(F(i,4),F(i+rng.randint(1,18),4)) for i in rng.choices(range(-4,12),k=rng.randrange(5))]
    cases=[([],[]),([(0,4),(2,6)],[(1,5)]),([(0,4)]*3,[(0,4)]*2),([],[(2,4)]),([(1,2)],[])]
    cases+= [(random_bars(),random_bars()) for _ in range(310)]
    for X,Y in cases:
        A=bars(X);B=bars(Y)
        grid={F(0)}|{(b-a)/2 for a,b in A+B}|{max(abs(a-c),abs(b-t)) for (a,b),(c,t) in product(A,B)}
        oracle={d:brute(A,B,d) for d in grid}
        for d,v in oracle.items():
            assert loss(A,B,d)[0]==loss(B,A,d)[0]==v
            test_count+=1
        bottleneck=min(d for d,v in oracle.items() if v==0)
        for weight in (F(1,20),F(1,5),F(1,2),F(7,2)):
            result=solve(dict(M=X,N=Y,weight=weight,delay=1))
            assert F(result['penalized_distance'])==min(d+weight*v for d,v in oracle.items())
            assert F(result['bottleneck'])==bottleneck
            if weight>=F(1,2):assert F(result['penalized_distance'])==bottleneck
        pairs+=1
    print(dumps(dict(pairs=pairs,delays=test_count,weights=4,example=solve(dict(M=[[0,4],[2,6]],N=[[1,5]]))),indent=2))

if __name__=='__main__':main()
