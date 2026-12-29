"""Exact polynomial, merging, and common-frequency tests for Recovery, Section 6."""
from collections import Counter, defaultdict
from itertools import combinations,product
from math import prod
from pathlib import Path
import json,sys
from fractions import Fraction
def req(v,*why):
    if not v:raise AssertionError(why)
edges=[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]
class Pol:
    def __init__(self,vals):
        self.a={e:c for e,c in vals.items() if c}
    def __add__(self,v):
        d=defaultdict(int,self.a)
        for a,b in v.a.items():d[a]+=b
        return Pol(d)
    def __sub__(self,v):
        d=defaultdict(int,self.a)
        for a,b in v.a.items():d[a]-=b
        return Pol(d)
    def __mul__(self,v):
        d=defaultdict(int)
        for a,b in self.a.items():
            for c,k in v.a.items():d[tuple(i+j for i,j in zip(a,c))]+=b*k
        return Pol(d)
    def __neg__(self):return Pol({e:-c for e,c in self.a.items()})
def collect(Q,fn):
    D=defaultdict(int)
    for n,c in Q.a.items():D[fn(n)]+=c
    return {k:v for k,v in D.items() if v}
def build():
    x,y,z,u,v,w=[Pol({tuple(int(i==e) for e in range(6)):1}) for i in range(6)]
    one=Pol({(0,)*6:1})
    f=lambda t:(t-one)*(t-x)*(t-y)*(t-z)
    return (x*y-z)*(x*z-y)*(y*z-x)*(f(u)-f(v))
def merged(t,pair):
    p,q=pair
    keys=sorted(set([p if i==q else i for i in range(4)]))
    D={e:0 for e in combinations(keys,2)}
    for (u,v),r in zip(edges,t):
        a,b=sorted([p if i==q else i for i in (u,v)])
        if a!=b:D[a,b]+=r
    return tuple(D.values())
def profile(Q):
    qual=collect(Q,lambda t:tuple([t[0],t[1],t[2],sum(t[3:])]))
    req(not qual)
    req(all(sum(v!=0 for v in t[3:])==1 and t[-1]==0 for t in Q.a))
    for pair in edges:req(not collect(Q,lambda t:merged(t,pair)))
    for i in range(4):
        req(not collect(Q,lambda t:sum(v for edge,v in zip(edges,t) if i in edge)))
    req(all(Q.a[x,y,z,u,v,w]==-Q.a[x,z,y,v,u,w] for x,y,z,u,v,w in Q.a))
    positive={t:c for t,c in Q.a.items() if c>0}
    dims={}
    for g in (2,3,5):
        dims[str(g)]=[sum(c*g**sum(v for (a,b),v in zip(edges,t) if i in (a,b))
                         for t,c in positive.items()) for i in range(4)]
    weight=collect(Q,lambda t:t[0]+t[1]+t[2]+2*t[3]+t[4])
    # Check the full symbolic polynomial F+ - F- = (a^2 - a)^6 (a^2 - 1)
    diff={0:1}
    for d in [1]*6+[0]:
        nxt=defaultdict(int)
        for i,c in diff.items():
            nxt[i+2]+=c;nxt[i+d]-=c
        diff={i:c for i,c in nxt.items() if c}
    req(weight==diff)
    top=[(t,c) for t,c in Q.a.items() if t[0]+t[1]+t[2]+2*t[3]+t[4]>=14]
    req(len(top)==1 and top[0][1]==1)
    req(sum(abs(c) for c in Q.a.values())<=256)
    # For each line order the three original points have a triangle equality.
    for a in range(3):
        def collapsed(t):
            row=list(t);z=row[a];row[a]=0
            for j in range(3):
                if j!=a:row[j]+=z
            return tuple(row)
        req(not collect(Q,collapsed))
    return dict(signed_support=len(Q.a),positive_units=sum(positive.values()),max_exponent=max(max(k) for k in Q.a),
                dimensions=dims,difference_polynomial={str(k):v for k,v in sorted(weight.items())},mergers=6)
def embedding():
    cnt=pairs=tests=0
    # Exhaust four-point integer metrics of diameter <=4. For half-integer shifts check both
    # the full row-selection inequality and the actual strict thresholds after erosion.
    for a in product(range(1,5),repeat=6):
        D=[[0]*4 for i in range(4)]
        for (i,j),x in zip(edges,a):D[i][j]=D[j][i]=x
        if any(D[i][j]>D[i][k]+D[k][j] for i,j,k in product(range(4),repeat=3)):continue
        cnt+=1
        K=25
        for b,c in edges:
            pairs+=1
            for i in range(4):req(abs(D[i][b]-D[i][c])<=D[b][c])
            for t in range(2*D[b][c]):
                e=Fraction(t,2);eta=(D[b][c]-e)/2
                def count(col,shift):
                    return Counter(j==col for i,j in product(range(4),repeat=2)
                        if eta+shift>abs(i-b)*K and eta+shift>abs(i-b)*K+D[i][j])
                A=count(b,0);B=count(c,e)
                req(A[True]==1 and not B[True] and B[False]<4)
                tests+=1
    return dict(four_point_metrics=cnt,pairs=pairs,windows=tests)
if __name__=='__main__':
    Q=build()
    out=dict(symbolic=profile(Q),metrics=embedding(),
             polynomial=[list(k)+[v] for k,v in sorted(Q.a.items())])
    p=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    else:req(out==json.loads(p.read_text(encoding='utf8')))
    print(out['symbolic'],out['metrics'])
