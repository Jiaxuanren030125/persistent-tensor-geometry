"""Small exact tests of the new row-shared construction in Width.tex.

Run python verify.py. The only output is deterministic JSON on stdout.
All tests are finite. No TDA or matrix packages are needed.
"""
from itertools import product,combinations
from collections import defaultdict,Counter
from math import gcd
import json

def pair(a,b):
    return tuple(sorted((a,b)))

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def dil(a):
    return 10*a[0],10*a[1]

def path(a,b):
    # Subdivide a unit edge into the twelve specified steps.
    if a>b:return path(b,a)[::-1]
    v=(b[0]-a[0],b[1]-a[1])
    assert v in ((1,0),(0,1))
    u=(v[1],v[0])
    out=[dil(a)]
    for delta in [v]*3+[u]+[v]*4+[(-u[0],-u[1])]+[v]*3:
        out.append(add(out[-1],delta))
    assert out[-1]==dil(b)
    return out

def routing(n,w):
    graph=set()
    close=set()
    vertices={(i,2*j) for i in range(1,n+1) for j in range(1,n+1)}
    rows=[];critical=[]
    for y in range(2,2*n+1,2):
        for x in range(1,n):
            graph.add(pair((x,y),(x+1,y)))
        arm=[(n,y),(n+1,y)]
        marks=[(n+1,y)]
        for j in range(w):
            arm.extend([(n+2+j,y-j),(n+2+j,y-j-1)])
            marks.append(arm[-1])
        for a,b in zip(arm,arm[1:]):
            assert pair(a,b) not in graph
            graph.add(pair(a,b))
        rows.append(arm)
        critical.append(marks)
    for x in range(1,n+1):
        for y in range(2,2*n):graph.add(pair((x,y),(x,y+1)))
    large={dil(a) for edge in graph for a in edge}
    physical=set()
    for edge in graph:
        P=path(*edge)
        for u in P[1:-1]:
            assert u not in large
            large.add(u)
        physical.update(pair(a,b) for a,b in zip(P,P[1:]))
    assert len(physical)==len(graph)*12
    # Threshold at an edge is 7 minus the number of earlier edges of this run.
    H=defaultdict(dict); longest=0
    for A,B in physical:
        delta=B[0]-A[0],B[1]-A[1]
        s,t=('east','west') if delta==(1,0) else ('north','south')
        u=A;length=1
        while True:
            prev=u[0]-delta[0],u[1]-delta[1]
            if (prev,u) not in physical:break
            u=prev;length+=1
        longest=max(length,longest)
        value=8-length;assert value>=2
        H[A][s]=H[B][t]=value
    assert set(H)==large and longest<=6
    for x in H.values():
        assert x.get('west',8)>x.get('east',1) and x.get('south',8)>x.get('north',1)
    # Check each omitted square separately on each path.
    deletions=0
    for branch,marked in zip(rows,critical):
        V=[dil(branch[0])]
        for a,b in zip(branch,branch[1:]):V.extend(path(a,b)[1:])
        for i,j in combinations(map(dil,marked),2):
            assert (i[0]-j[0])*(i[1]-j[1])<0
        for p in map(dil,marked):
            pos=V.index(p)
            switched=set(V[pos+1:])
            assert switched.isdisjoint(map(dil,vertices))
            if p!=V[-1]:assert V[-1] in switched
            for x,y in physical:
                if x!=p and y!=p:assert (x in switched)==(y in switched)
            deletions+=1
    return {'n':n,'w':w,'squares':len(large),'edges':len(physical),
            'longest_run':longest,'deletion_checks':deletions}

def masks(p,s,P):
    """Every polynomial with support [-s,s] and with even part vanishing at 1.

    Compute the inverse in F_p[t]/(t^P-1) by extended Euclid. This checks the
    weak parity argument over small prime fields without assuming a domain.
    """
    assert P>4*s
    def trim(a):
        while a and a[-1]==0:a.pop()
        return a
    def divide(a,b):
        a=a.copy();f=pow(b[-1],-1,p)
        q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            j=len(a)-len(b);c=a[-1]*f%p;q[j]=c
            for i,u in enumerate(b):
                a[i+j]=(a[i+j]-c*u)%p
            trim(a)
        return q,a
    def inverse(x):
        a,b=[p-1]+[0]*(P-1)+[1],trim(x.copy());u,v=[],[1]
        while b:
            q,r=divide(a,b)
            t=u+[0]*max(0,len(q)+len(v)-len(u))
            for i,a1 in enumerate(q):
                for j,b1 in enumerate(v):
                    t[i+j]=(t[i+j]-a1*b1)%p
            a,b,u,v=b,r,v,trim(t)
        if len(a)!=1:return None
        return [(pow(a[0],-1,p)*el)%p for el in u]+[0]*(P-len(u))
    total=units=ok=0
    for vals in product(range(p),repeat=2*s):
        x=[0]*P
        indices=[j for j in range(-s,s+1) if j]
        for j,a in zip(indices,vals):x[j]=a
        x[0]=(-sum(x[j] for j in indices if j%2==0))%p
        total+=1
        y=inverse(x)
        if y is None:continue
        units+=1
        assert all((sum(x[j]*y[(k-j)%P] for j in range(P))%p)==int(k==0) for k in range(P))
        if any(y[j] for j in range(s+1,P-s)):continue
        ok+=1
        assert sum(bool(a) for a in x)==1
        d=next(j for j in indices if x[j]);assert d%2==1
    assert ok==(p-1)*len([j for j in range(-s,s+1) if j%2])
    return dict(p=p,s=s,period=P,weak=total,units=units,short_inverse=ok)

def colour(c):
    m=3*c
    assert c%2==1
    count=0
    for l in (m,4*c+1,4*c+3):
        f=lambda i:(i*((l-1)//2)%l)//((l-c)//2)
        assert len({f(i) for i in range(l)})<=3
        for i in range(l):
            for d in range(-c,c+1,2):
                assert f(i)!=f((i+d)%l)
                count+=1
    assert gcd(4*c+1,4*c+3)==1
    # Check the moment lift over the integers and the alias on wrap-around.
    cases=0
    for a in range(m):
        for d in range(-c,c+1,2):
            b=(a+d)%m;h=(b-a-d)//m
            assert abs(h)<=1 and b-a==d+m*h
            assert (-b)-(-a)==(-d)+m*(-h)
            cases+=1
    return dict(c=c,colour_edges=count,dual_representatives=cases)

def commutant(p=2):
    # Centralization of the simultaneous swap and a translation on
    # H=F_2[C2] plus F_2[C2]. Compare against the predicted four-dimensional
    # commutant, then check the stage-zero Hom and End conclusions.
    assert p==2
    total=0;end=hom=0
    def move(x,mask):
        return sum(((x>>i)&1)<<(i^mask) for i in range(4))
    for columns in product(range(16),repeat=4):
        if any(columns[i^m]!=move(columns[i],m) for m in [1,2] for i in range(4)):continue
        total+=1
        # Row endpoint kills both off-diagonal augmentation entries.
        if ((columns[0]>>2)&1)^((columns[0]>>3)&1):continue
        if columns[0] in [0,1]:end+=1
        if columns[0] in [0,4]:hom+=1
    assert total==16 and end==2 and hom==1
    return dict(field=2,matrices=65536,commutant=total,endomorphisms=end,one_way_hom=hom)

def packed(t,w):
    """All terminal branches are independent cuts, including after subdivision."""
    roots=[i*(w+1) for i in range(t)]
    top=2*w*t+1
    network={pair((x,top),(x+1,top)) for x in range(roots[-1])}
    used={(x,top) for x in range(roots[-1]+1)}
    cut=[]
    for x in roots:
        for y in range(2,top):
            used.add((x,y))
            network.add(pair((x,y),(x,y+1)))
        for y in range(2,top,2):
            q=[(x,y)]
            for k in range(w):
                q.extend([(x+k+1,y-k),(x+k+1,y-k-1)])
            assert set(q[1:]).isdisjoint(used)
            used.update(q[1:])
            network.update(pair(a,b) for a,b in zip(q,q[1:]))
            cut.append(q)
    assert len(cut)==w*t*t
    assert len(network)==len(used)-1
    verts={dil(v) for v in used}
    edges=set()
    for a,b in network:
        parts=path(a,b);assert not verts.intersection(parts[1:-1])
        verts.update(parts[1:-1])
        edges.update(pair(r,s) for r,s in zip(parts,parts[1:]))
    adj=defaultdict(set)
    for a,b in edges:adj[a].add(b);adj[b].add(a)
    assert max(map(len,adj.values()))<=4
    for row in cut:
        subseq=[dil(a) for a in row[::2]]
        assert all(a[0]<b[0] and a[1]>b[1] for a,b in combinations(subseq,2))
        linear=[dil(row[0])]
        for a,b in zip(row,row[1:]):linear.extend(path(a,b)[1:])
        assert len(adj[linear[-1]])==1
        assert all(len(adj[a])==2 for a in linear[1:-1])
        for p in subseq:
            suffix=set(linear[linear.index(p)+1:])
            assert all(adj[a]<=suffix|{p} for a in suffix)
    return dict(t=t,w=w,terminals=len(cut),squares=len(verts),edges=len(edges))

def rigid():
    # All 4x4 binary operators on H=k^2+k^2, including noninvertible ones.
    def op(F,x):
        y=0
        for i in range(4):
            if x&(1<<i):y^=F[i]
        return y
    spaces=[[0,1,2,3],[0,4,8,12],[0,5,10,15],[0,9,2,11],[0,1,6,7]]
    end=[F for F in product(range(16),repeat=4) if all(op(F,x) in A for A in spaces for x in A)]
    assert end==[(0,0,0,0),(1,2,4,8)]
    graphs=[]
    for B in product(range(4),repeat=2):
        graphs.append({x|(op((*B,0,0),x)<<2) for x in range(4)})
    assert len(set(map(frozenset,graphs)))==16
    for i,A in enumerate(graphs):
        for j,D in enumerate(graphs):
            assert len([F for F in end if all(op(F,x) in D for x in A)])==1+(i==j)
    return dict(end=len(end),matrices=16**4,terminal_pairs=16**2)

def snake(l):
    route=[(x,y) for y in range(l) for x in (range(l) if y%2==0 else range(l-1,-1,-1))]
    seen=[dil(route[0])]
    for u,v in zip(route,route[1:]):seen.extend(path(u,v)[1:])
    assert len(set(seen))==len(seen)==12*(l*l-1)+1
    anti=[dil((x,l-1-x)) for x in range(l)]
    assert all(a in set(seen) for a in anti)
    assert all((a[0]-b[0])*(a[1]-b[1])<0 for a,b in combinations(anti,2))
    return dict(l=l,steps=len(seen)-1,width_witness=len(anti))

if __name__=='__main__':
    results={
        'snake':[snake(l) for l in (2,3,4,7,11,16)],
        'packed':[packed(t,w) for t in (1,2,4) for w in (1,2,4,7)],
        'rigid':rigid(),
        'routing':[routing(n,w) for n in [2,3,7] for w in [1,2,4,11]],
        'cyclic':[masks(p,s,P) for p,s in [(2,1),(2,3),(2,5),(3,1),(3,3),(5,1)] for P in [4*s+1,4*s+3]],
        'colouring':[colour(c) for c in [1,3,5,7,11,17,31]],
        'small_commutant':commutant()}
    print(json.dumps(results,indent=2))
