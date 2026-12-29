"""Finite-scale and limiting auxiliary mass for barcodes.

Command line: python stabilization.py sample.json. Each M and N item is [birth,
death] for a half-open finite interval. The optional step is positive and may be
a fraction string. Dimension 1 also returns the exact mass at the supplied step.
Higher dimensions use concentric-coordinate cubes [birth,death)^d and return the
limiting metric. Inputs use exact rational arithmetic, including decimal strings.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse,json
from math import ceil
from return_loss import max_assignment,bars

def coordinates(I):
    a,b=I
    return ((a+b)/F(2),(b-a)/F(2))

def radial(r,n):
    return 2**n*r**(n+1)/F(n+1)

def ground(I,J,n=1):
    x,r=coordinates(I); y,s=coordinates(J)
    m=min(r,s)
    return min(radial(r,n)+radial(s,n),abs(radial(r,n)-radial(s,n))+(2*m)**n*abs(x-y))

def erase(r,h):
    k=max(0,ceil(r/h)-1)
    return k*(2*r-(k+1)*h)

def link(I,J,h):
    x,r=coordinates(I); y,s=coordinates(J)
    D=abs(x-y); count=max(1,ceil((D+abs(r-s))/h))
    discard=erase(r,h)+erase(s,h)
    if count*h>=r+s:return discard
    z=(r+s+D-count*h)/2
    return min(discard,2*(count-1)*z+erase(r-z,h)+erase(s-z,h))

def match(X,Y,pair,death):
    n=max(len(X),len(Y));savings=[[F(0)]*n for _ in range(n)]
    left=[death(coordinates(i)[1]) for i in X]
    right=[death(coordinates(j)[1]) for j in Y]
    for i,x in enumerate(X):
        for j,y in enumerate(Y):
            savings[i][j]=max(F(0),left[i]+right[j]-pair(x,y))
    true_edges=[(i,j) for i,j in max_assignment(savings) if savings[i][j]>0]
    return sum(left+right,F(0))-sum((savings[i][j] for i,j in true_edges),F(0)), true_edges

def solve(data):
    X=bars(data.get("M",[]));Y=bars(data.get("N",[]));n=data.get('dimension',1)
    if type(n)!=int or n<1:raise ValueError('dimension must be a positive integer')
    h=F(str(data.get('step','1/8')))
    if h<=0:raise ValueError("step must be strictly positive")
    cost,indices=match(X,Y,lambda a,b:ground(a,b,n),lambda r:radial(r,n))
    result={'dimension':n,'limit':str(cost),'paired_at_limit':indices,'index_origin':0}
    if n==1:
        fixed,edges=match(X,Y,lambda a,b:link(a,b,h),lambda r:erase(r,h))
        average=sum((coordinates(x)[1] for x in X+Y),F(0))
        assert h*fixed<=cost<=h*(fixed+average)
        result.update(step=str(h),auxiliary_mass=str(fixed),paired_at_step=edges,
                      lower=str(h*fixed),upper=str(h*(fixed+average)))
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',nargs='?')
    args=p.parse_args()
    d=json.loads(Path(args.file).read_text('utf8'),parse_float=str) if args.file else dict(M=[[0,4],[2,6]],N=[[1,5]])
    print(json.dumps(solve(d),indent=2))
