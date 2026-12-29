"""Independent finite checks for REPORT.md. Pure Python 3.10 or newer."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from math import gcd
import json

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,c):return tuple(c*x for x in a)
def seg(a,b):
    i,j=a
    x,y=b
    assert (x==i) != (y==j)
    d=((x>i)-(x<i),(y>j)-(y<j))
    return [add(a,scale(d,k)) for k in range(abs(x-i)+abs(y-j))]
def detour(p,q):
    a,b=sorted((p,q))
    assert (b[0]-a[0],b[1]-a[1]) in [(0,1),(1,0)]
    v=[(0,0),(3,0),(3,1),(7,1),(7,0),(10,0)]
    if b[0]==a[0]:v=[(j,i) for i,j in v]
    x=[add(scale(a,10),h) for h in v]
    out=[e for r,s in zip(x,x[1:]) for e in seg(r,s)]+[x[-1]]
    return out if p==a else out[::-1]
def simple_net(n,w):
    B=w+2
    bases=[(B*i,B*j) for i in range(n) for j in range(n)]
    net={}
    def add_edge(a,b,l):
        e=tuple(sorted((a,b)))
        net.setdefault(e,[]).append(l)
    for x,y in bases:
        for k in range(B):
            if x<B*(n-1):add_edge((x+k,y),(x+k+1,y),'H')
            if y<B*(n-1):add_edge((x,y+k),(x,y+k+1),'V')
        X=[(x+k,y-k)for k in range(w+1)]
        for k in range(w):
            Y=(x+k+1,y-k)
            add_edge(X[k],Y,(x,y));add_edge(X[k+1],Y,(x,y))
    return net,bases
def geometry(n,w):
    net,bases=simple_net(n,w)
    vertices={scale(x,10) for e in net for x in e}
    inside=set();edges={};inc=Counter()
    for (x,y),labels in net.items():
        assert len(labels)<=2
        path=detour(x,y)
        assert len(path)==13 and not inside.intersection(path)
        assert not vertices.intersection(path[1:-1])
        inside.update(path[1:-1])
        for a,b in zip(path,path[1:]):
            e=tuple(sorted((a,b)))
            assert e not in edges
            edges[e]=labels
            for x in a,b: inc[x]+=len(labels)
    assert max(inc.values())<=5
    starts={};tau={};lengths=[]
    for a,b in sorted(edges):
        d=(b[0]-a[0],b[1]-a[1])
        pred=(add(a,scale(d,-1)),a)
        if pred in edges:
            tau[(a,b)]=tau[pred]-1
            assert tau[pred]>tau[a,b]
        else:
            tau[(a,b)]=7
        assert 2<=tau[(a,b)]<=7
        if (b,add(b,d)) not in edges:lengths.append(8-tau[a,b])
    # Remove each possible missed X_j on each auxiliary network.
    edges_check=0
    for x,y in bases:
        path=[scale((x,y),10)]
        for k in range(w):
            M=(x+k+1,y-k)
            path+=detour((x+k,y-k),M)[1:]
            path+=detour(M,(x+k+1,y-k-1))[1:]
        X=[scale((x+k,y-k),10) for k in range(w+1)]
        assert all(path[24*i]==p for i,p in enumerate(X))
        for a,b in zip(X,X[1:]): assert a[0]<b[0] and a[1]>b[1]
        for i in range(w+1):
            cut=24*i
            act={p:int(j>cut) for j,p in enumerate(path) if j!=cut}
            if path[0] in act: assert act[path[0]]==0
            if path[-1] in act: assert act[path[-1]]==1
            for r,s in zip(path,path[1:]):
                assert (x,y) in edges[tuple(sorted((r,s)))]
                if r in act and s in act:assert act[r]==act[s]
                edges_check+=1
    return dict(physical_edges=len(edges),max_degree=max(inc.values()),max_run=max(lengths),swaps_checked=edges_check)
def cyclic(c):
    assert c>=1 and c%2
    stats=Counter()
    M=3*c,3*c+2
    assert gcd(*M)==1
    for m in M:
        for s in range(c+1):
            evens=list(range(-2*s,2*s+1,2))
            assert len(set(j%m for j in evens))==len(evens)
            stats['even_injectivity']+=1
        block=(m-c)//2
        color=[(v*((m-1)//2)%m)//block for v in range(m)]
        assert set(color)<={0,1,2}
        for u in range(m):
            for d in range(-c,c+1,2):
                assert color[u]!=color[(u+d)%m]
                stats['colour_edges']+=1
        for x in range(m):
            for d in (-1,1):
                y=(x+d)%m
                h=(y-x-d)//m
                assert abs(h)<=1 and y-x==d+m*h
                stats['winding_edges']+=1
    return stats
# Basis vectors of the moment spaces over the integer lattice.
# A tuple stores e, f, x0,x1,y0,y1,z0,z1 as dictionaries or integers.
def A(f):return sum(f.values())
def J(f):return sum(j*v for j,v in f.items())
def mul1(e,f):
    g=Counter()
    for i,a in e.items():
        for j,b in f.items():g[i+j]+=a*b
    return {i:v for i,v in g.items() if v}
def mul(x,y):
    e,f,a,b,c,d,q,r=x
    E,F,A,B,C,D,Q,R=y
    return mul1(e,E),mul1(f,F),a*A,a*B+b*A,c*C,c*D+d*C,q*Q,q*R+r*Q
def basis(i,p,m):
    if i==0:
        if p==0:yield ({0:1},{0:1},1,0,1,0,1,0)
        return
    for j in range(-i,i+1):
        if j%2==p:yield ({j:1},{0:1},1,0,1,j,1,0)
        if j!=0:yield ({},{j:1,0:-1},0,0,0,j*m,0,0)
    yield ({},{},0,1,0,1,0,0)
    yield ({},{},0,0,0,0,0,1)
def belongs(x,i,p,m):
    e,f,a,b,c,d,q,r=x
    if i==0:return p==0 and a==c==q and b==d==r==0 and e==f=={0:a}
    return A(e)==A(f)==a==c==q and d-b==J(e)+m*J(f) and all(abs(j)<=i and j%2==p for j in e) and all(abs(j)<=i for j in f)
def moment(c):
    m=3*c
    tested=0
    for i in range(c+1):
        for j in range(c+1-i):
            for p,q in product(range(2),repeat=2):
                for u,v in product(basis(i,p,m),basis(j,q,m)):
                    assert belongs(mul(u,v),i+j,(p+q)%2,m)
                    tested+=1
    yes=0
    for a in range(m):
        for d in (-1,1):
            b=(a+d)%m;h=(b-a-d)//m
            f=({d:1},{h:1},1,a,1,b,1,0)
            g=({-d:1},{-h:1},1,-a,1,-b,1,0)
            assert belongs(f,1,1,m) and belongs(g,1,1,m)
            assert belongs(mul(f,g),0,0,m)
            yes+=1
    return dict(products=tested,witnesses=yes)
def invpairs(p,c):
    shifts=list(range(-c,c+1,2))
    choices=[dict((j,a)for j,a in zip(shifts,x)if a) for x in product(range(p),repeat=len(shifts))]
    tests=0;units=0
    m=3*c
    for x,y in product(choices,repeat=2):
        z=Counter()
        for j,b in mul1(x,y).items():z[j%m]+=b
        if {i:a%p for i,a in z.items() if a%p}=={0:1}:
            assert len(x)==len(y)==1
            units+=1
        tests+=1
    assert units==(p-1)*len(shifts)
    return dict(tests=tests,inverse_pairs=units)
if __name__=='__main__':
    report={}
    report['geometry']={f'{n}x{n}-w{w}':geometry(n,w) for n in (1,2,4)for w in (1,2,3,11,32)}
    report['cyclic']={str(c):cyclic(c)for c in range(1,52,2)}
    report['moments']={str(c):moment(c)for c in (1,3,5,9,13)}
    report['inverse']={f'p{p}c{c}':invpairs(p,c)for p,c in ((2,1),(3,1),(5,1),(2,3),(3,3),(5,3),(2,5))}
    result=json.dumps(report,indent=2,sort_keys=True)+'\n'
    dest=Path(__file__).with_name('checks.json')
    if dest.exists():assert dest.read_text(encoding='utf-8')==result
    else:dest.write_text(result,encoding='utf-8')
    for k,rows in report.items():
        sums=Counter()
        for row in rows.values():sums.update(row)
        print(k,dict(sums))
