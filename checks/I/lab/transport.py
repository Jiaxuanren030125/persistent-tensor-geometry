"""Diameter-two transport gadget and deterministic coupling rounding.

A rational input P is N times the joint mass matrix. Row and column sums are
one. Rows belong to Y, columns to X. Numbering: cone 0, vertex v layer s at
1+2*v+s. All calculations are exact. No nonstandard libraries.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json,sys,argparse,csv
def need(a,*msg):
    if not a:raise ValueError(*msg)
def ii(v,s):return 1+2*v+s
def models(n,edges,C=1):
    need(n>=2 and C>=1 and C==int(C))
    edges=sorted((min(x,y),max(x,y)) for x,y in edges)
    need(len(set(edges))==len(edges) and all(0<=a<b<n for a,b in edges))
    N=2*n+1
    def create(opposite):
        M=[[0 if i==j else C if not i or not j else C+1 for j in range(N)]for i in range(N)]
        for a,b in edges:
            for s in range(2):
                i=ii(a,s);j=ii(b,s^opposite);M[i][j]=M[j][i]=C
        return M
    return create(1),create(0)
def bij(bits):return [0]+[ii(i,s^x) for i,x in enumerate(bits) for s in (0,1)]
def uncut(bits,edges):return sum(bits[a]==bits[b] for a,b in edges)
def cost(X,Y,perm,p=1):
    return sum(abs(Y[i][j]-X[a][b])**p for i,a in enumerate(perm) for j,b in enumerate(perm))
def joint_cost(X,Y,P,p=1):
    nz=[(i,a,v) for i,r in enumerate(P) for a,v in enumerate(r) if v]
    return sum(v*w*abs(Y[i][j]-X[a][b])**p for i,a,v in nz for j,b,w in nz)
def round_coupling(n,edges,P):
    N=2*n+1;need(len(P)==N and all(len(r)==N for r in P))
    P=[[Fraction(x) for x in r] for r in P]
    need(all(v>=0 for r in P for v in r) and all(sum(r)==1 for r in P) and all(sum(r)==1 for r in zip(*P)))
    # x[i] is probability of colour one. The cone always yields colour zero.
    x=[sum(r[2::2]) for r in P]
    F=[(ii(a,s),ii(b,s)) for a,b in edges for s in (0,1)]
    def obj():return sum(x[i]*x[j]+(1-x[i])*(1-x[j]) for i,j in F)
    original=obj()
    for i in range(1,N):
        t=obj()
        x[i]=0;l=obj()
        x[i]=1;r=obj()
        x[i]=int(r<l)
        need(obj()<=t)
    vals=[x[s+1::2] for s in (0,1)]
    bits=min(vals,key=lambda w:uncut(w,edges))
    need(2*uncut(bits,edges)<=original)
    return bits
def double_coords(M):
    """Integer coordinates realizing twice the given positive distances."""
    n=len(M);B=max(map(max,M))**2;groups=[{} for _ in range(n)]
    ptr=0;rem=[B]*n
    def add(x,which):
        nonlocal ptr
        need(x>=0,'Use C=8*N or larger for Euclidean realization')
        t=1
        while x:
            for _ in range(2*(x%4)):
                for i in which:groups[i][ptr]=t
                ptr+=1
            x//=4;t*=2
    for i in range(n):
        for j in range(i):
            z=B-M[i][j]**2
            rem[i]-=z;rem[j]-=z;add(z,[i,j])
    for i,x in enumerate(rem):add(x,[i])
    return [[r.get(j,0) for j in range(ptr)] for r in groups]
def export(dst,n,edges):
    dst.mkdir(parents=True,exist_ok=True)
    N=2*n+1;X,Y=models(n,edges,8*N)
    for name,M in zip(('X','Y'),(X,Y)):
        L=double_coords(M)
        with (dst/(name+'-distances.csv')).open('w',newline='',encoding='utf8') as f:csv.writer(f).writerows(M)
        with (dst/(name+'-coordinates.csv')).open('w',newline='',encoding='utf8') as f:
            csv.writer(f).writerows([[str(Fraction(x,2)) for x in row] for row in L])
    (dst/'graph.json').write_text(json.dumps(dict(vertices=n,edges=edges,N=N,base=8*N),indent=2)+'\n',encoding='utf8')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,help='Graph JSON with vertices, edges. Default is triangle.')
    ap.add_argument('--export',type=Path)
    ap.add_argument('--coupling',type=Path,help='CSV of N times joint weights, rational entries.')
    opt=ap.parse_args()
    G=json.loads(opt.input.read_text(encoding='utf8')) if opt.input else dict(vertices=3,edges=[[0,1],[1,2],[2,0]])
    n=G['vertices'];edges=G['edges'];X,Y=models(n,edges);N=len(X)
    if opt.export:export(opt.export,n,edges)
    if opt.coupling:
        with opt.coupling.open(encoding='utf8') as f:P=[[Fraction(x) for x in r] for r in csv.reader(f)]
        w=round_coupling(n,edges,P);print('Rounded colouring',w,'unnormalized cost',8*uncut(w,edges))
    elif n<=17:
        w=min(product((0,1),repeat=n),key=lambda w:uncut(w,edges))
        print('N',N,'optimal colouring',w,'N^2 * (2GW_p)^p =',cost(X,Y,bij(w),1))
    else: print('N',N,'supply a coupling to round it (brute force skipped)')
