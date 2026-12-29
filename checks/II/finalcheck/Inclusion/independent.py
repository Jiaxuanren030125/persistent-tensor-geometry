"""Independent arithmetic of Inclusion.tex §8. Pure Python 3.10+.
Uses the Gaussian-coefficient recursion, no floating-point endpoint tests.
"""
from fractions import Fraction as F
from functools import cache
from math import prod,comb
from itertools import product
from collections import Counter
import json

@cache
def g(q,n,r):
    if r<0 or r>n:return 0
    if r==0:return 1
    return g(q,n-1,r)+q**(n-r)*g(q,n-1,r-1)

C=Counter()
margins={}
def record(tag,inputs,value):
    assert value>1,(tag,inputs,value)
    C[tag]+=1
    if tag not in margins or margins[tag][1]>value:margins[tag]=(inputs,value)

def G(q,r,s,t,y):
    # Evaluate with actual counts at the minimal ambient dimension 2r.
    y=F(y)
    assert s<=t<r and y>q**t
    count=g(q,2*r-1-s,r-s)
    containing=g(q,2*r-t-2,r-t-1)
    m=y*(y-1)/q**s
    return count*prod(y-q**j for j in range(1,t+1))/(containing*m**t)

def first(q,s,d):
    r=s+d
    if r<3 or (q,d)==(2,1):return
    Q=q**s
    m=max(Q,(q**r-1)//(q**d-1))
    candidates=[Q+h for h in [F(1,2),1,2]]
    valid=[G(q,r,s,s,y) for y in candidates if y*(y-1)<=m*Q]
    record('first',[q,s,d],max(valid))

def overlap(q,t,s):
    r=t+1+int(q==2 and t>=4 and s==t-1)
    y=q**t+F(3,2)
    record('overlap',[q,r,s,t],min(G(q,r,s,t-1,y),G(q,r,s,t,y)))

def last(q,r,s):
    if (q,r-s)==(2,1):return
    record('last',[q,r,s],G(q,r,s,r-1,F(9*q**r,10)))

def split(r):
    T=2**r
    record('split',[r],min(G(2,r,r-2,r-2,F(47*T,100)),G(2,r,r-2,r-1,T//2+3)))

def upperF(r,z):
    # Direct formula with the extreme constants on the four support classes.
    T=2**r
    b=5*T//32
    D=g(2,r+1,2)
    H=g(2,r,r-1)*F(g(2,r,1),D)*(z*T/(T-2))**(r-1)
    numbers=[
        (T-1-b,prod(T-2**j for j in range(r))),
        (T//2-2*b,T//2*prod(T//2-2**j for j in range(r-1))),
        (3*T//4-3*b,prod(3*T//4-2**j for j in range(r))),
        (T-1-4*b,prod(5*T//8+2-2**j for j in range(r)))]
    c=max(F(a,b) for a,b in numbers)
    return F(4*b,T)+F(T//2-1-2*b,T)*H+c*(z*T)**r/(T*D)

def critical():
    for q in range(2,7):
        for s,d in product(range(1,10),range(1,4)):first(q,s,d)
        for t in range(2,10):
            for s in range(1,t):overlap(q,t,s)
        for r in range(3,16):
            for s in range(1,r):last(q,r,s)
    for r in range(5,14):split(r)
    for z,expect in [(F(4,5),F(174666335293,230698125000)),(F(1),F(351972493,369117000))]:
        vals={r:upperF(r,z) for r in range(5,12)}
        assert max(vals.values())==expect
        for r,v in vals.items():record("binary",[r,str(z)],z/v)
    assert C['first']==122 and C['overlap']==180 and C['last']==507
    # Replace the exponential estimates by rational lower or upper bounds,
    # respectively exp(-u)>=1-u and exp(u)<=1/(1-u).
    for key,v in [
        ("phi",F(1*3*7,2*4*8)*F(7,8)/F(28,100)),
        ("first-d>=4",F(28,100)*F(8,2)),
        ("first-q>=7",F(5,6)*2/(1+F(2,49))**4),
        ("overlap-t>=10",4*F(28,100)*(1-F(80,1024))),
        ("last-q>=7",F(10,9)**2*(1-F(10,54))),
        ("last-r>=16",F(10,9)**15*F(4,9)*F(13,18)*F(31,36)**2),
        ("split1",2*F(50,47)**12*F(22,47)*F(69,94)**2),
        ("split2",F(9,2)*F(28,100)*(1-F(6*13,2**13))),
        ("Pstar",F(1,5)*F(3,5)**2*14),
        *[("binary_large_"+str(z),z/(F(5,8)+F(9,32)/(1-F(22,4094))*z**11+F(28,4096))) for z in [F(4,5),F(1)]]
    ]:record("analytic",[key],v)

def dual(q,s,d):
    A=[ [g(q,d+i,j) for j in range(s+1)] for i in range(s+1)]
    Cj=[(-1)**(s-j)*F(q)**(-d*s-comb(s,2)+comb(j,2))*g(q,d+s-j-1,s-j) for j in range(s+1)]
    for i,row in enumerate(A):
        assert sum(x*y for x,y in zip(Cj,row))==int(i==s),(q,s,d,i)
    C['dual_systems']+=1

if __name__=="__main__":
    critical()
    for q,s,d in product([2,3,4,5,7,8,9,11,13,16,23,49],range(1,14),range(1,13)):dual(q,s,d)
    print(json.dumps(dict(checks=C,smallest_ratios={k:[inputs,str(x)] for k,(inputs,x) in margins.items()}),indent=2))
