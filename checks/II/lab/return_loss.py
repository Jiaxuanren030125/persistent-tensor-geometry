"""Exact rational return loss for finite one-parameter barcodes.

Run python return_loss.py for the example in the article. Pass a JSON file
for other finite bars. Endpoints, weights and delays may be quoted fractions.
No dependencies beyond Python 3.10+. The empty barcode is [].
"""
from fractions import Fraction as F
from pathlib import Path
import json, argparse

def bars(raw):
    data=[(F(str(a)),F(str(b))) for a,b in raw]
    if any(a>=b for a,b in data):
        raise ValueError("Each interval must have finite birth < death")
    return data

def max_assignment(A):
    """Hungarian algorithm with exact potentials. A is square, nonnegative."""
    n=len(A)
    if not n:return []
    if any(len(row)!=n for row in A):raise ValueError("Expected square weights")
    u=[F(0)]*(n+1); v=u.copy(); p=[0]*(n+1); prev=p.copy()
    for i in range(1,n+1):
        p[0]=i; j0=0; cost=[None]*(n+1);seen=[False]*(n+1)
        while True:
            seen[j0]=True; i0=p[j0];delta=None;dest=0
            for j in range(1,n+1):
                if seen[j]:continue
                reduced=-A[i0-1][j-1]-u[i0]-v[j]
                if cost[j] is None or reduced<cost[j]:cost[j]=reduced;prev[j]=j0
                if delta is None or cost[j]<delta:delta=cost[j];dest=j
            assert delta is not None
            for j in range(n+1):
                if seen[j]:u[p[j]]+=delta;v[j]-=delta
                elif cost[j] is not None:cost[j]-=delta
            j0=dest
            if p[j0]==0:break
        while j0:
            m=prev[j0];p[j0]=p[m];j0=m
    matching=sorted((p[j]-1,j-1) for j in range(1,n+1))
    assert sum(A[i][j] for i,j in matching)==v[0]
    assert all(-A[i][j]>=u[i+1]+v[j+1] for i in range(n) for j in range(n))
    return matching

def loss(M,N,d):
    if d<0:raise ValueError("Delay cannot be negative")
    w=[[max(F(0),b-a-2*d) for a,b in bars_] for bars_ in (M,N)]
    n=max(len(M),len(N));A=[[F(0)]*n for _ in range(n)]
    for i,(a,b) in enumerate(M):
        for j,(x,y) in enumerate(N):
            if max(abs(a-x),abs(b-y))<=d:A[i][j]=w[0][i]+w[1][j]
    pairs=[(i,j) for i,j in max_assignment(A) if A[i][j]>0]
    charge=sum(w[0],F(0))+sum(w[1],F(0))-sum((A[i][j] for i,j in pairs),F(0))
    return charge,pairs

def solve(data):
    M=bars(data.get("M",[])); N=bars(data.get("N",[]))
    w=F(str(data.get("weight","1/5")));e=F(str(data.get("delay","1")))
    if w<=0:raise ValueError("Penalty weight must be positive")
    delays={F(0)}|{(b-a)/2 for a,b in M+N}|{max(abs(a-x),abs(b-y))for a,b in M for x,y in N}
    optimum=None;bi=None
    for d in sorted(delays):
        cost,matches=loss(M,N,d)
        trial=(d+w*cost,d,cost,matches)
        if optimum is None or trial<optimum:optimum=trial
        if cost==0 and bi is None:bi=d
    assert bi is not None
    a,b,c,match=optimum; charge,matches=loss(M,N,e)
    return dict(delay=str(e),loss=str(charge),matching=matches,weight=str(w),penalized_distance=str(a),
                minimizing_delay=str(b),residual_at_minimum=str(c),optimal_pairs=match,bottleneck=str(bi),
                candidate_count=len(delays),index_origin=0)
if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("file",nargs="?",help="Input JSON, e.g. sample.json")
    opt=arg.parse_args()
    data=json.loads(Path(opt.file).read_text(encoding="utf8"),parse_float=str) if opt.file else dict(M=[[0,4],[2,6]],N=[[1,5]])
    print(json.dumps(solve(data),indent=2))
