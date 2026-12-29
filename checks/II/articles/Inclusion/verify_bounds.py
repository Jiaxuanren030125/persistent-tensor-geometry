"""Exact rational checks of the finitely many small bounds in Section 8.
No numerical simulation or graph enumeration is used in these inequalities.
"""
from fractions import Fraction as F
from math import prod

def gaussian(n,k,q):
    """Direct count via ordered independent vectors divided by bases."""
    num=prod(q**n-q**j for j in range(k))
    den=prod(q**k-q**j for j in range(k))
    assert num%den==0
    return num//den

def G(q, r, s, t, y):
    y = F(y)
    m = y*(y-1)/q**s
    ratio=prod((y-q**j)/m for j in range(1,t+1))*prod(
        F(q**(2*r-1-j)-1,q**(r-j)-1) for j in range(s,t+1))

    # Independently compare the capacity of the tuple count (24).
    lower=gaussian(2*r-1-s,r-s,q)
    upper=gaussian(2*r-2-t,r-1-t,q)
    assert ratio==F(lower*prod(y-q**i for i in range(1,t+1)),upper*m**t)
    return ratio

def tail_checks():
    # Scalar starting inequalities used in the analytic estimates.
    assert F(1,2)*F(3,4)*F(7,8)*F(7,8)>F(28,100)
    assert F(4,9)*F(13,18)*F(31,36)**2*F(10,9)**15 > 1
    assert F(22,27)*F(10,9)**2>1
    assert 4*F(28,100)*(1-F(80,1024))>1
    assert 2*F(50,47)**12*F(22,47)*F(69,94)**2>1
    assert F(9,2)*F(28,100)*(1-F(78,8192))>1
    for z in (F(4,5),F(1)):
        # exp(x) <= 1/(1-x) for 0 <= x < 1.
        assert F(5,8)+F(9,32)/(1-F(22,4094))*z**11+F(28,4096)<z
    print("Analytic tail starting estimates passed.")

def transition_checks():
    counts = {}
    def ok(name, predicate):
        assert predicate, name
        counts[name] = counts.get(name,0)+1
    for q in range(2,7):
        for s in range(1,10):
            for d in range(1,4):
                r=s+d
                if r==2 or (q,d)==(2,1):
                    continue
                m=max(q**s,(q**r-1)//(q**d-1))
                candidates=(q**s+b for b in (F(1,2),F(1),F(2)))
                ok("lower endpoint",any(y*(y-1)<=m*q**s and
                    G(q,r,s,s,y)>1 for y in candidates))
        for t in range(2,10):
            for s in range(1,t):
                r=t+1
                if q==2 and s==t-1 and r>=5:
                    r+=1
                candidates=(q**t+F(3,2),)
                ok("consecutive overlap",any(
                    min(G(q,r,s,t,y),G(q,r,s,t-1,y))>1 for y in candidates))
                if q==2 and s==t-1 and t in (2,3):
                    ok("consecutive overlap at next r",any(
                       min(G(q,r+1,s,t,y),G(q,r+1,s,t-1,y))>1
                        for y in (q**t+F(3,2),)))
        for r in range(3,16):
            for s in range(1,r):
                if q==2 and r-s==1:
                    continue
                ok("upper endpoint",G(q,r,s,r-1,F(9,10)*q**r)>1)
    for r in range(5,14):
        ok("binary split left",G(2,r,r-2,r-2,F(47,100)*2**r)>1)
        ok("binary split right",G(2,r,r-2,r-1,2**(r-1)+3)>1)
    return counts

def split_upper(r,z):
    T=2**r
    b=F(5*T,32)
    D=F((2*T-1)*(T-1),3)
    proj=F(3*(T-1),2*T-1)*(z*T/(T-2))**(r-1)
    P2=T//2*prod(T//2-2**j for j in range(r-1))
    P3=prod(3*T//4-2**j for j in range(r))
    P4=prod(5*T//8+2-2**j for j in range(r))
    P1=prod(T-2**j for j in range(r))
    c=max((T-1-b)/P1,(F(T,2)-2*b)/P2,(F(3*T,4)-3*b)/P3,
          (T-1-4*b)/P4)
    return 4*b/T+(F(T,2)-1-2*b)*proj/T+c*(z*T)**r/(T*D)

def binary_checks():
    for z in (F(4,5),F(1)):
        values=[split_upper(r,z) for r in range(5,12)]
        mx=max(values)
        print("binary endpoint", z, "maximum",mx,"at r",5+values.index(mx))
        assert mx<z

if __name__=="__main__":
    assert __debug__
    tail_checks()
    print(transition_checks())
    binary_checks()
    print("All rational inequalities passed.")

