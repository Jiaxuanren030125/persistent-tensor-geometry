"""Exact arithmetic checks for the no-tie metric construction in section 10."""
from itertools import product,combinations
from pathlib import Path
import json,sys
def require(x,*why):
    if not x:raise ArithmeticError(*why)
def det(m):
    n=len(m)
    if not n:return 1
    a=[r[:] for r in m]
    sign=1;last=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return 0
        if i!=j:a[i],a[j]=a[j],a[i];sign=-sign
        for u in range(i+1,n):
            for v in range(i+1,n):
                x=a[i][i]*a[u][v]-a[i][v]*a[u][i]
                require(x%last==0)
                a[u][v]=x//last
        last=a[i][i]
    return sign*a[-1][-1]
def nested(k,j):
    return [j]+[i for i in range(k) if i!=j]
def prefix():
    tested=0
    for k in range(1,24):
        for a in range(k+1):
            for ls in (list(range(k-a,k)),[0]+list(range(k-a+1,k)) if a else []):
                M=[[int(i==0 or (j<k-1 and i==k-j-1)) for j in range(a)] for i in ls]
                require(abs(det(M))==1,k,a)
                tested+=1
    return tested
def metric_checks():
    P=[(0,0),(2,3),(1,7),(9,5),(5,8),(4,6),(8,4),(2,1)]
    def d(i,j):return sum(abs(x-y) for x,y in zip(P[i],P[j]))
    n=len(P);D=max(d(i,j) for i,j in product(range(n),repeat=2))
    tables=[]
    for x in range(n):
        row=[]
        for i in range(n):
            vals=sorted({d(u,i) for u in range(n)})
            row.append([vals[z] for z in nested(len(vals),vals.index(d(x,i)))])
        tables.append(row)
    # s=2^40, r=s^2, (alpha,beta,gamma)=(9/10,4/5,3/10).
    # The checked bounds use only integers, with all powers integral.
    low=2**104;high=2**100+2**80-2**40
    require(low>n*high)
    hits=0
    for x,y in product(range(n),repeat=2):
        Dxy=d(x,y)
        F=max(abs(v-w) for a,b in zip(tables[x],tables[y]) for v,w in zip(a,b))
        require(F==Dxy)
        if x==y:continue
        a,b=tables[x][x],tables[y][x]
        require(a[0]==0 and b[0]==Dxy)
        for j in set(a):
            if j>=Dxy:continue
            c=sum(v<=j for v in b[1:])
            # C=H+t with 0<=t<=J. Worst gap H + (1-c)t - J.
            require(low-high+min(0,1-c)*high>0)
            hits+=1
    return dict(points=n,diameter=D,ordered_pairs=n*(n-1),comparison_regions=hits,
                high_lower=low,low_upper=high,slots=[len(a) for a in tables[0]])
if __name__=='__main__':
    data=dict(unimodular_minors=prefix(),metric=metric_checks())
    p=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:p.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    else:require(data==json.loads(p.read_text(encoding='utf8')))
    print(data)
