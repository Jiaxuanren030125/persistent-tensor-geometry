"""R2 inverse-persistence witnesses. Python 3.10+, standard library only.

The integer stress identities and sparsity tests are part of the paper proof.
The finite parameter sweeps are separate consistency checks. Run without -O.
"""
from itertools import product,combinations
from fractions import Fraction as F
from pathlib import Path
import json,sys,math

def need(x,*why):
    if not x: raise ValueError(*why)

def det(M):
    """Signed determinant by fraction-free row operations."""
    t=[list(row) for row in M];n=len(t);prev=1;sign=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if t[j][i]),None)
        if j is None:return 0
        if j!=i:t[i],t[j]=t[j],t[i];sign*=-1
        p=t[i][i]
        for r in range(i+1,n):
            for c in range(i+1,n):
                x=p*t[r][c]-t[r][i]*t[i][c]
                need(x%prev==0)
                t[r][c]=x//prev
        prev=p
    return sign*t[-1][-1]

def ordinary(p,q):return sum((x-y)**2 for x,y in zip(p,q))
def dist(p,fn=ordinary):
    return [[fn(a,b) for b in p] for a in p]

def gabriel(d):
    n=len(d);E=[];Z=[];minmargin=10**30
    for i,j in combinations(range(n),2):
        v=min(d[i][k]+d[j][k]-d[i][j] for k in range(n) if k not in (i,j))
        minmargin=min(minmargin,abs(v))
        if v>0:E.append((i,j))
        if v==0:Z.append((i,j))
    return E,Z,minmargin

def setgraph(E,n):
    G=[set() for _ in range(n)]
    for i,j in E:G[i].add(j);G[j].add(i)
    return G

def connected_after_two(E,n):
    G=setgraph(E,n)
    for a,b in combinations(range(n),2):
        todo=set(range(n))-{a,b};front={todo.pop()}
        while front:
            u=front.pop();seen=todo&G[u]
            todo-=seen;front.update(seen)
        need(not todo,'not 3-connected',a,b)
    return math.comb(n,2)

def circuit(E,n):
    # At exactly 2n-2 edges, testing all proper subsets certifies that
    # every single edge deletion is Laman.
    need(len(E)==2*n-2)
    sets=0
    for k in range(2,n):
        for piece in combinations(range(n),k):
            s=set(piece)
            need(sum(i in s and j in s for i,j in E)<=2*k-3,'sparsity',piece)
            sets+=1
    return sets

def planar():
    P=[(2,0),(3,4),(-3,4),(-2,0),(-3,-4),(3,-4),
       (7,0),(8,7),(0,10),(-8,7),(-7,0),(-8,-7),(0,-10),(8,-7),(0,0)]
    E,Z,m=gabriel(dist(P))
    need(not Z and len(E)==30 and sorted(u for u,v in E if v==14)==[0,3])
    C=[e for e in E if 14 not in e and e not in ((1,2),(1,6))]
    centre=(0,F(25,8))
    inside=[ordinary(centre,x)-F(25,8)**2 for x in P]
    need(all(v==0 if i in (1,2,14) else v>0 for i,v in enumerate(inside)))
    need(F(25,64)*4*2==F(25,8) and 1-2*F(25,64)>0)
    return dict(core=C,corner_separators=connected_after_two(C,14),
                proper_vertex_sets=circuit(C,14),
                visible_pairs=E,minimum_absolute_diameter_margin=m,
                minimum_positive_circumball_margin=str(min(v for v in inside if v>0)))

def cube_edges(shape,negative):
    V=list(product(*map(range,shape)));E=[]
    for i,j in combinations(range(len(V)),2):
        move=[a-b for a,b in zip(V[i],V[j])]
        norm=sum(t*t for t in move)
        if norm==1:E.append((i,j))
        if norm==2:
            a,b=[t for t,v in enumerate(move)if v]
            if move[a]*move[b]==(-1 if (a,b) in negative else 1):E.append((i,j))
    return V,E

def stress(shape,negative):
    V,E=cube_edges(shape,negative);N=len(V)
    if N==12:
        w=[2,0,-1,0,-1,1,0,1,1,1,1,-2,-1,-1,1,-1,-1,1,-1,1,-1,0,-1,-1,1,-1,1,-1,0,0,2]
    else:
        need(N==16)
        A={(0,1):1,(2,3):1,(0,2):1,(1,3):1,(0,3):-2,(1,2):-2}
        w=[]
        for u,v in E:
            x=[2*t-1 for t in V[u]]
            def q(i,j):
                k,l=[c for c in range(4) if c not in (i,j)]
                ij=tuple(sorted((i,j)))
                return A[ij]*(-1 if ij in negative else 1)*x[k]*x[l]
            diff=[i for i in range(4)if V[u][i]!=V[v][i]]
            if len(diff)==1:
                i=diff[0];value=-sum(q(i,j)for j in range(4)if i!=j)
            else:value=2*q(*diff)
            w.append(value)
    M=[[0]*N for _ in V]
    need(len(w)==len(E))
    for (a,b),v in zip(E,w):
        for i,j in ((a,b),(b,a)):M[i][i]+=v;M[i][j]-=v
    need(all(sum(row)==0 for row in M))
    need(all(sum(v[k]*row[i] for i,v in enumerate(V))==0 for row in M for k in range(len(shape))))
    idx=[i for i,v in enumerate(V) if sum(v)>1]
    D=det([[M[i][j]for j in idx]for i in idx])
    need(D==(-4 if N==12 else 327680))
    return dict(shape=shape,edges=E,weights=w,principal_submatrix=idx,determinant=D)

def gram_distance(shape,neg):
    scale=64*len(shape)
    def fn(p,q):
        a=[x-y for x,y in zip(p,q)]
        return scale*sum(t*t for t in a)+2*sum(a[i]*a[j]*(1 if (i,j) in neg else -1)
                                                for i,j in combinations(range(len(shape)),2))
    return fn

def check_grid(shape,neg):
    V,E=cube_edges(shape,neg);d=dist(V,gram_distance(shape,neg))
    a,b=0,0
    # The table below checks the strict inequalities needed after resolving all ties.
    for i,j in E:
        cost=d[i][j]
        need(all(cost<d[i][k]+d[k][j] for k in range(len(V))if k not in (i,j)))
        if ordinary(V[i],V[j])==1:
            need(all(max(d[i][k],d[k][j])>cost for k in range(len(V))if k not in(i,j)))
            a+=1;continue
        mids=[k for k,w in enumerate(V) if ordinary(V[i],w)==ordinary(w,V[j])==1]
        need(len(mids)==2)
        near=[[],[]]
        for k,w in enumerate(V):
            if k in (i,j)or max(d[i][k],d[k][j])>cost:continue
            ind=[r for r,m in enumerate(mids)if d[m][k]<cost]
            need(len(ind)==1)
            near[ind[0]].append(k)
        need(all(d[u][v]>cost for u in near[0] for v in near[1]))
        b+=1
    return dict(shape=shape,sides=a,short_diagonals=b)

def checks():
    return dict(planar=planar(),prism=stress((2,2,3),set()),
                four_cube=stress((2,2,2,2),{(0,1)}),
                grids=[check_grid(S,set()if len(S)==3 else {(0,1)})
                       for S in [(2,2,3),(3,3,3),(2,2,2,2),(3,2,3,2),(2,)*5,(2,)*6]])
if __name__=='__main__':
    report=checks();path=Path(__file__).with_suffix('.json')
    txt=json.dumps(report,indent=2)+'\n'
    if '--write'in sys.argv:path.write_text(txt,encoding='utf8')
    else:need(path.read_text(encoding='utf8')==txt,'snapshot mismatch')
    print('planar margins',report['planar']['minimum_absolute_diameter_margin'],
          report['planar']['minimum_positive_circumball_margin'])
    print('planar connectivity and sparsity tests',report['planar']['corner_separators'],
          report['planar']['proper_vertex_sets'])
    print('stress minors',report['prism']['determinant'],report['four_cube']['determinant'])
    print('additional grid checks',report['grids'])
