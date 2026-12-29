"""Finite exact rank and equal-radius checks via two different rational identities."""
from itertools import combinations
from fractions import Fraction as F
from math import comb,isqrt
from pathlib import Path
import json,sys
P=1000003
def require(ok,*msg):
    if not ok:raise ArithmeticError(*msg)
require(all(P%i for i in range(2,isqrt(P)+1)))
def reduce(x):
    return (x.numerator*pow(x.denominator,-1,P))%P
def solve(A,b):
    n=len(A);M=[row[:] + [v] for row,v in zip(A,b)]
    for j in range(n):
        h=next((i for i in range(j,n) if M[i][j]),None)
        require(h is not None,'singular',j,n)
        M[h],M[j]=M[j],M[h];inv=pow(M[j][j],-1,P)
        M[j]=[x*inv%P for x in M[j]]
        for i in range(n):
            if i!=j and M[i][j]:
                a=M[i][j]
                M[i]=[(x-a*y)%P for x,y in zip(M[i],M[j])]
    return [row[-1] for row in M]
def rank(M):
    k=0
    for j in range(len(M[0])):
        h=next((i for i in range(k,len(M)) if M[i][j]),None)
        if h is None:continue
        M[h],M[k]=M[k],M[h];inv=pow(M[k][j],-1,P)
        R=[x*inv%P for x in M[k]]
        for i in range(k+1,len(M)):
            if M[i][j]:
                a=M[i][j];M[i]=[(x-a*y)%P for x,y in zip(M[i],R)]
        k+=1
    return k
def gram_rank(d,full):
    # Work on 1-perp as a subspace of R^m. Only first m-1 basis
    # directions e_i-e_m are exposed to the rigidity matrix.
    m=d+1;n=m+1+int(full);r=d+int(full)
    V=[[int(i==j)*m-1 for i in range(m)] for j in range(m)]+[[0]*m]
    if full:
        V.append([F(j,10000) for j in list(range(1,m))+[-m*(m-1)//2]])
    V=[[reduce(y) for y in v] for v in V]
    rows=[]
    for T in combinations(range(n),r):
        U=[[(a-b)%P for a,b in zip(V[t],V[T[0]])] for t in T[1:]]
        G=[[sum(x*y for x,y in zip(u,v))%P for v in U] for u in U]
        w=solve(G,[G[i][i] for i in range(len(G))])
        vec=[sum(s*t for s,t in zip(w,col))%P for col in zip(*U)]
        M=[0]*(n*d)
        for k,v,a in zip(T[1:],U,w):
            for j in range(d):
                h=(a*(2*(v[j]-v[-1])-vec[j]+vec[-1]))%P
                M[k*d+j]=h
                M[T[0]*d+j]=(M[T[0]*d+j]-h)%P
        rows.append(M)
    maxrank=d*n-d*(d+1)//2
    R=rank(rows);require(R==maxrank,d,r,R,maxrank)
    return R
def derivative_dist(r,a,b,z):
    n=r+2;edges=list(combinations(range(n),2))
    D=[[0]*n for _ in range(n)]
    for i,j in edges:
        x=(F(2*r,r-1) if j<r else 1+a if j==r else 1+b if i<r else a+b-2*z)
        D[i][j]=D[j][i]=reduce(x)
    J=[]
    for T in combinations(range(n),r):
        V=solve([[D[i][j] for i in T] for j in T],[1]*r)
        # Radius squared = 1/(2*sum(V)). Differentiate matrix inverse.
        require(sum(V)%P)
        W=[0]*n
        for i,v in zip(T,V):W[i]=v
        J.append([W[i]*W[j]%P for i,j in edges])
    return rank(J)
def roots(r):
    e=F(2,(r-1)*(r-2))
    a,b=F(16),F(2)
    U,V=a+e,b+e
    A,B=U-1+e,V-1+e
    h=U*B/A+F(1,2)
    def fourExcess(x):
        return (V*A*A+U*B*B-2*A*B*x)/(U*V-x*x)
    t=2*A*B/fourExcess(h)-h
    require(t!=h and fourExcess(t)==fourExcess(h) and max((t-e)**2,(h-e)**2)<a*b)
    n=r+2
    J=[derivative_dist(r,a,b,u-e) for u in (h,t)]
    require(J[0]==J[1]==comb(n,2),r,J)
    return dict(z=[str(h-e),str(t-e)],rank=J[0],R2=str(1-e+fourExcess(h)/4))
def run():
    return dict(prime=P,local_d={str(d):gram_rank(d,False) for d in range(3,16)},
                local_d_plus_1={str(d):gram_rank(d,True) for d in range(2,16)},
                global_pair={str(r):roots(r) for r in range(3,16)})
if __name__=='__main__':
    out=run();dest=Path(__file__).with_name('radii.json')
    if '--write' in sys.argv:dest.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    else:require(out==json.loads(dest.read_text(encoding='utf8')))
    print(out['local_d'],out['local_d_plus_1'])
    print({r:o['rank'] for r,o in out['global_pair'].items()})
