from itertools import product,combinations
from fractions import Fraction
from collections import Counter
from pathlib import Path
import json
def rank2(rows):
    A={}
    for x in rows:
        while x:
            p=x.bit_length()-1
            if p in A:x^=A[p]
            else:A[p]=x;break
    return len(A)
def score(G,type):
    # Evaluate both contractions using all assignments over F2
    def L2(v,u):
        cols=[]
        for row in (v,u):
            for i in range(6 if type=='full' else 3):
                vec=0
                for k,(a,b) in enumerate(G):
                    if ((i==a and (row>>(b+3))&1) or (i==3+b and (row>>a)&1)):vec |= 1<<k
                cols.append(vec)
        return rank2(cols)
    return max(L2(x,y) for x in range(64) for y in range(64))
G=[(i,j)for i in range(3) for j in range(3) if j==0 or j==i+1]
H=[(j,i)for i,j in G]
scores=[score(G,'full'),score(G,'single'),score(H,'single')]
assert scores==[5,5,4]
source=Path('audits/rips-ref')
tables={}
for key,c,want in [('cloud64',64,[724,106,1186]),('distinct',239,None)]:
    rec=json.loads((source/(key+'.json')).read_text(encoding='utf8'))
    a=rec['A_numerators']
    b=a.copy()
    for i,v in rec['B_overwrite'].items():b[int(i)]=v
    assert len(a)==len(b)==c*(c-1)//2
    assert sorted(a)==sorted(b)
    if want:
        assert [Counter(a)[i] for i in sorted(set(a))]==want
    else:
        assert len(set(a))==len(a)
        assert sum(x!=y for x,y in zip(a,b))==2
        assert max(abs(x-y) for x,y in zip(a,b))==rec['denominator']
    tables[key]=dict(den=rec['denominator'],offset=rec['common_offset'],levels=len(set(a)))
# exact size count (small G) using logical lengths in geometric prefix basis
def vertices(groups):
    n=len(groups);K=sum(groups);N=18*K+2
    for k in groups:
        lens=4+(k-1)*8
        # commutator list (5 per block), two lists of three words per block
        N+=3*5*k+10+5*4*lens
        N+=2*(3*3*k+10*k+3*lens)
    assert N<=279*K+10*n+2<=289*n*n+2
    return N
def orientation(k,pos):
    return [int(i==pos) for i in range(k)]
checks=0
for k in range(2,65):
    for pos in range(k):
        order=orientation(k,pos)
        for used in range(k+1):
            value=sum(4 if flag and j<used else 5 for j,flag in enumerate(order))
            assert value==5*k-int(pos<used)
            checks+=1
bound=0
for n in range(2,40):
    bound+=1;vertices([n]*n);vertices([2]*n)
    p=1
    while 2**(47*p)<=4*n:p+=1
    h=2**(247*p);j=2**(200*p+1)
    assert h>2*n*j
    for k in range(2,n+1):assert k*h>(k-1)*h+2*k*j
for n in range(2,6):
    b=n*(n-1)//2
    D=[Fraction(1)+Fraction(1,2**t) for t in range(1,b+1)]
    assert all(sum(x*y for x,y in zip(D,c))!=0 for c in product((-1,0,1),repeat=b) if any(c))
print(dict(scores_F2=scores, tables=tables,slot_checks=checks,bound_and_price_count=bound))
# Probability-polynomial identity. Count all assignments over the two-element field.
def hist(graph):
    counts=[0]*6
    for x,y in product(range(8),repeat=2):
        cols=[sum(1<<j for j,(a,b) in enumerate(graph) if a==i and z&(1<<b)) for i in range(3) for z in (x,y)]
        counts[rank2(cols)]+=1
    return counts
assert hist(G)==[1,6,9,12,24,12]
assert hist(H)==[1,3,12,18,30,0]
f=Fraction
for q in range(2,100):
    for n in range(12):
        t=f(n,11);a=q*q-1;B=q+(q*q-q)*t
        A=(1+a*t)**2+a*t**3*B**2
        C=1+a*t+2*a*t**2*B+a*(q-1)*t**3*B+a*(q*q-q)*q*q*t**4
        assert A-C==a*t*(1-t)*(1-q*t)*(1+q*(q-1)*t+q*(q-1)**2*t**2)
assert f(1515,1000)**5<8 and f(1934,1000)**5>27 and f(1006,1000)**200>3
assert 1+2*f(1515,1000)>(2+f(1934,1000))*f(1006,1000)
print(dict(histograms=[hist(G),hist(H)],rational_factorization_checks=98*12))
