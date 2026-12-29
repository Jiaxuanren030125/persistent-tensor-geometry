"""Rigorous rational interval certificate for the four explicit sites.
All intervals are scaled by 10**70. Pure Python, no float evaluation of a bound.
"""
import math, sys, json
from pathlib import Path
from itertools import product, combinations_with_replacement
from dataclasses import dataclass

P=70
Q=10**P
def req(condition,*context):
    if not condition:raise RuntimeError(*context)
def ceil(n,d):return -((-n)//d)
@dataclass(frozen=True,slots=True)
class Interval:
    a:int
    b:int
    def __post_init__(self):
        req(self.a<=self.b)
    def __add__(self,y):
        if isinstance(y,int):y=c(y)
        return Interval(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __sub__(self,y):
        return self + (-y)
    def __neg__(self):return Interval(-self.b,-self.a)
    def __mul__(self,y):
        if isinstance(y,int):return Interval(self.a*y,self.b*y) if y>=0 else -self*(-y)
        z=[x*t for x in (self.a,self.b) for t in (y.a,y.b)]
        return Interval(min(z)//Q,ceil(max(z),Q))
    __rmul__=__mul__
    def __truediv__(self,y):
        if isinstance(y,int):
            req(y>0)
            return Interval(self.a//y,ceil(self.b,y))
        req(y.a>0)
        return self*Interval(Q*Q//y.b,ceil(Q*Q,y.a))
    def strings(self):
        return [decimal(self.a),decimal(self.b)]
def c(n):return Interval(Q*n,Q*n)
def root(n,d=1):
    r=math.isqrt(n*Q*Q//d)
    return Interval(r,r+int(d*r*r!=n*Q*Q))
def decimal(x):
    return ('-' if x<0 else '')+str(abs(x)//Q)+'.'+str(abs(x)%Q).zfill(P)
def atan(x):
    req(0<=x.a<=x.b<Q)
    t=x;s=c(0)
    # Alternating series between the partial sums through exponents 1001 and 1003.
    for j in range(501):
        s=s+(-1)**j*(t/(2*j+1));t=t*x*x
    return Interval((s-t/1003).a,s.b)
def log_int(n):
    if n==1:return c(0)
    x=c(n-1)/(n+1)
    req(0<x.a<=x.b<=Q//2)
    t=x;s=c(0)
    for j in range(150):
        s+=t/(2*j+1);t=t*x*x
    # tail <= 2*x^301/(301*(1-x^2)) <= 4*x^301
    return Interval(2*s.a,2*s.b+4*t.b)
def exp(x):
    req(0<=x.a and x.b<=2*Q)
    t=s=c(1)
    for j in range(1,100):
        t=t*x/j;s=s+t
    # all ratios after the first omitted term are <= 2/101
    return Interval(s.a,s.b+2*(t*x/100).b)
def sites():
    pi=16*atan(c(1)/5)-4*atan(c(1)/239)
    a=[pi/2]*3
    for h in (2,5,10):
        a.append(pi/2+atan(root(h,17-h)) if 2*h<17 else pi-atan(root(17-h,h)))
    lengths=[root(t) for t in (1,2,5,3,6,7)]
    W=sum(d*v for d,v in zip(lengths,a))/(2*pi)
    req(W.a>0 and W.b-W.a<10**8)
    return lengths,a,W
def certify():
    lengths,ang,W=sites()
    values=[[exp((r/W)*log_int(j)) for j in range(1,4)] for r in lengths]
    one=[]
    for index,d in enumerate(product(range(1,4),repeat=6)):
        x=math.prod((values[i][v-1] for i,v in enumerate(d)),start=c(1))
        one.append((d,x))
    allvals=[(0,0,())]+[(x.a,x.b,(i,)) for i,(d,x) in enumerate(one)]
    for i,j in combinations_with_replacement(range(len(one)),2):
        x=one[i][1]+one[j][1];allvals.append((x.a,x.b,(i,j)))
    allvals.sort()
    low=None;hi=None;w=None
    for i in range(1,len(allvals)):
        a,b,l=allvals[i-1]
        x,y,h=allvals[i]
        req(x>b,'overlap',l,h)
        if low is None or x-b<low:
            low=x-b
            w=[[list(one[idx][0]) for idx in t] for t in (l,h)]
        if hi is None or y-a<hi:hi=y-a
    require_size=1+3**6+3**6*(3**6+1)//2
    req(len(allvals)==require_size)
    return dict(order=['12','13','14','23','24','34'],cost_formula='sum over atoms of product d_e^(length_e / mean_width)',
        angles=[a.strings() for a in ang],mean_width=W.strings(),edge_sizes=[1,2,3],max_atoms=2,
        graph_blocks=len(one),multisets=len(allvals),certified_min_gap=[decimal(low),decimal(hi)],
        closest_lower_bound_pair=w,admissible_error_strictly_below=decimal(low//2),
        max_interval_width=decimal(max(y-x for x,y,l in allvals)))
if __name__=='__main__':
    o=certify();f=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:f.write_text(json.dumps(o,indent=2)+'\n',encoding='utf8')
    else:req(o==json.loads(f.read_text(encoding='utf8')))
    print(o['multisets'],o['mean_width'],o['certified_min_gap'])
