"""Independent checks for §§1–7. Pure Python 3.10+. No network, no packages.

Running python check.py compares all data with check.json. '--write' refreshes it.
The construction 'make_pair' is a sparse rational-coordinate compiler. Inputs are
finite connected flag complexes specified by labelled graphs and loops. If no
loops are supplied, generators are obtained from a spanning tree. The routine
does not try to decide fundamental-group triviality.
"""
from pathlib import Path
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations,product
import argparse,json

def ck(condition,*why):
    if not condition: raise ValueError(*why)

def edge(a,b):
    ck(a!=b,a,b)
    return (a,b) if a<b else (b,a)

def adjacent(n,edges):
    a=[set() for _ in range(n)]
    for i,j in edges:
        ck(0<=i<j<n)
        a[i].add(j);a[j].add(i)
    return a

def rooted(n,edges,root=0):
    a=adjacent(n,edges)
    order=[root];parent={root:None}
    for i in order:
        for j in sorted(a[i]):
            if j not in parent:
                parent[j]=i;order.append(j)
    ck(len(order)==n,"disconnected")
    return order,parent

def gens(n,edges):
    order,parent=rooted(n,edges)
    path={0:[0]}
    for i in order[1:]:path[i]=path[parent[i]]+[i]
    return [path[i]+list(reversed(path[j])) for i,j in sorted(edges)
            if parent[i]!=j and parent[j]!=i]

def add_cyl(edges,source,mapping):
    """Insert edges of a dominated-vertex graph cylinder, common source."""
    out=set(source)
    for i in mapping:out.add(edge(i,mapping[i]))
    for i,j in source:
        u,v=mapping[i],mapping[j]
        ck(u==v or edge(u,v) in edges)
        out.add(edge(i,v));out.add(edge(j,u))
    edges.update(out)

def inverse(loop):
    return list(reversed(loop))

def join(paths):
    out=[paths[0][0]]
    for p in paths:
        ck(out[-1]==p[0])
        out+=p[1:]
    return out

def fixed_J():
    # x^2 y^-3; y^3 (xy^-1)^-5. x,y act on {0,...,4}.
    x=[0,1,2,3,0];y=[0,4,5,6,0]
    edges={edge(i,j) for loop in (x,y) for i,j in zip(loop,loop[1:])}
    n=7
    ux=[1,0,3,2,4];uy=[2,1,4,3,0]
    for word in ('xxYYY','yyy'+'yX'*5):
        perm=list(range(5));paths=[]
        for u in word:
            v=ux if u.lower()=='x' else uy
            loop=x if u.lower()=='x' else y
            if u.isupper():
                v=[v.index(i) for i in range(5)];loop=inverse(loop)
            perm=[perm[i] for i in v]
            paths.append(loop)
        ck(perm==list(range(5)))
        values=join(paths)[:-1]
        ids=list(range(n,n+len(values)));n+=len(ids)
        ring={edge(i,j) for i,j in zip(ids,ids[1:]+ids[:1])}
        add_cyl(edges,ring,dict(zip(ids,values)))
        edges.update(edge(i,n) for i in ids);n+=1
    ck(2*8-3*5==1 and ux[0]!=0)
    return n,edges,[x,y]

def simplex_example():
    return 3,{(0,1),(0,2),(1,2)},None

def cliques(n,edges,limit=100000):
    a=adjacent(n,edges);rows=[]
    def extend(cur,remain):
        while remain:
            i=min(remain);remain.remove(i)
            t=cur+(i,)
            rows.append(t)
            ck(len(rows)<limit,"too many cliques")
            extend(t,remain&a[i])
    extend((),set(range(n)))
    return rows

def rank2(cols):
    base={}
    for a in cols:
        while a:
            i=a.bit_length()-1
            if i in base:a^=base[i]
            else:base[i]=a;break
    return len(base)

def topology(n,edges):
    c=cliques(n,edges);dim=max(map(len,c))-1
    cells=[sorted(x for x in c if len(x)==j+1) for j in range(dim+1)]
    r=[0]
    for j in range(1,dim+1):
        ids={x:i for i,x in enumerate(cells[j-1])}
        r.append(rank2(sum(1<<ids[z] for z in combinations(x,j)) for x in cells[j]))
    r.append(0)
    return dict(f=[len(t) for t in cells],betti2=[len(t)-r[i]-r[i+1] for i,t in enumerate(cells)])

def branch(base,marked):
    n,edges,loops=base;edges=set(edges)
    if loops is None:loops=gens(n,edges)
    a,b=n,n+1
    v0=n+2
    loops=[[0,0]]+loops
    center=list(range(v0,v0+len(loops)));n+=len(loops)+2
    hubs=[a,b]+center
    edges.update(edge(s,t) for s,t in product((a,b),center))
    ck(edge(a,b) not in edges)
    new={z:n+i for i,z in enumerate(hubs)};n+=len(hubs)
    q={u:z for z,u in new.items()};f={i:0 for i in q}
    sub=set()
    for i,(c,loop) in enumerate(zip(center,loops)):
        ck(loop[0]==0 and loop[-1]==0)
        ids=[new[a]]
        for x in loop[1:-1]:
            ids.append(n);q[n]=a;f[n]=x;n+=1
        ids.append(new[c])
        sub.update(edge(s,t) for s,t in zip(ids,ids[1:]))
        sub.add(edge(new[c],new[b]))
    add_cyl(edges,sub,q);add_cyl(edges,sub,f)
    markers=[];size=0
    if marked:
        u,v=n,n+1;n+=2
        markers=[edge(a,u),edge(b,v)]
        edges.update(markers)
        size=max(map(len,cliques(n,edges)))
        q_nodes=[v0]+list(range(n,n+size-1));n+=size-1
        edges.update(combinations(q_nodes,2))
        edges.update(edge(s,t) for s,t in product((a,b),q_nodes))
        cc=cliques(n,edges)
        ck(max(len(x) for x in cc if a in x or u in x)==size+1)
        ck(all(edge(i,j) in edges|{(a,b)} for i,j in combinations([a,b]+q_nodes,2)))
    order,parent=rooted(n,edges)
    tree=sorted(edge(i,parent[i]) for i in order[1:])
    start=sorted(edges-set(tree))
    ending=[edge(a,b)]+[(0,i) for i in order[1:] if (0,i) not in edges]
    ck(not(set(ending)&edges))
    check=set(edges)
    for i,j in ending:
        neighbors=adjacent(n,check)
        ck(neighbors[i]&neighbors[j])
        check.add((i,j))
    ck(len(adjacent(n,check)[0])==n-1)
    ck(set(markers)<=set(tree))
    return dict(n=n,edges=edges,markers=markers,tree=sorted(set(tree)-set(markers)),
                start=start,ending=ending,clique=size,tip=(a,b))

def schedule(ops,first,length):
    return {e:first+k*(length//len(ops)) for k,e in enumerate(ops)} if ops else {}

def make_pair(K,D=4,W=8):
    """Return node count, two distance tables scaled by denom, scale and marker data.

    Only the first parameter may depend on the topological input. Its triple
    is (number of vertices, undirected edge set with sorted pairs, loops at 0).
    Set loops=None to compute a spanning-tree list.
    """
    ck(D>=2 and W>=1)
    J=branch(fixed_J(),False);K=branch(K,True)
    templates=[K,K,J,J]
    starts=[10*D,11*D,13*D,13*D+1]
    gaps=[D,D,1,1]
    last=[19*D+W,19*D+W,16*D+W,16*D+W]
    n=1;inj=[]
    for piece in templates:
        mapping=[0]+list(range(n,n+piece['n']-1))
        n+=piece['n']-1;inj.append(mapping)
    def up(z,record):
        return [edge(inj[z][a],inj[z][b]) for a,b in templates[z][record]]
    def permute(z):
        p=list(range(n))
        for i in z:
            for v,w in zip(inj[i],inj[i^1]):p[v]=w;p[w]=v
        return p
    sigma=permute((0,2));sigK=permute((0,))
    def perm(e,sigma):return edge(sigma[e[0]],sigma[e[1]])
    slack=22*D+W+1
    R=8*n*slack
    band=n*n;den=4*band
    def assign(ops,s):
        return schedule(ops,(R+s)*den,band)
    common={}
    leaves=up(0,'markers')+up(1,'markers')
    for k,e in enumerate(leaves):common.update(assign([e],2*k*D))
    common.update(assign(sum((up(i,'tree') for i in range(4)),[]),8*D))
    for i in range(4):common.update(assign(up(i,'start'),starts[i]))
    post={}
    for i in range(4):
        post.update(assign(up(i,'ending'),last[i]+(0 if i%2 else gaps[i])))
    ck(not (set(common)&set(post)))
    rem=sorted(set(combinations(range(n),2))-(set(common)|set(post)))
    post.update(assign(rem,22*D+W))
    A=common|post
    B=common|{perm(e,sigma):v for e,v in post.items()}
    shifted=common|{perm(e,sigK):v for e,v in post.items()}
    total=n*(n-1)//2
    ck(len(A)==total==len(set(A.values())) and set(A.values())==set(B.values()))
    ck(set(A)==set(B)==set(shifted))
    ck(set(perm(e,sigma) for e in common)==set(common))
    ck(set(perm(e,sigK) for e in common)==set(common))
    ck(min(post.values())-max(common.values())>W*den)
    ck(max(abs(A[e]-B[e]) for e in A)==D*den)
    ck(max(abs(shifted[e]-B[e]) for e in B)==den)
    ck(max(A.values())*n<min(A.values())*(n+1))
    for x in leaves[:2]:
        ck(min(abs(A[e]-B[x]) for e in A if e!=x)>=D*den)
    d=min(A[edge(i,j)] for i in leaves[0] for j in leaves[1])
    ck(d-B[up(0,'ending')[0]]==D*den)
    stats=dict(n=n,denominator=den,number_of_distances=total,
               active_edges=len(common),switch_clearance_num=min(post.values())-max(common.values()),
               first_distance=min(A.values())//den,marker_gap=(d-B[up(0,'ending')[0]])//den,
               max_difference=D,after_switch_max_difference=1,
               K=topology(K['n'],K['edges']),J=topology(J['n'],J['edges']))
    for z in (stats['K'],stats['J']):ck(z['betti2'][0]==1 and sum(z['betti2'])==1)
    return n,A,B,den,stats

def bitsquare(a):
    """Component squares for the nonnegative integer a."""
    while a:
        h=a&-a;i=h.bit_length()-1
        yield 1<<(i//2)
        if i%2:yield 1<<(i//2)
        a-=h

def sparse_coordinates(n,table,den):
    """Stream coordinates as (tuple of nonzero rows, common numerator).

    Every numeric entry uses denominator 2*den. Entries omitted are zero.
    """
    U=max(table.values())+den
    rem=[2*U*U for i in range(n)]
    for (i,j),d in table.items():
        w=2*(U*U-d*d)
        rem[i]-=w;rem[j]-=w
        for a in bitsquare(w):yield (i,j),a
    for i,w in enumerate(rem):
        ck(w>=0)
        for a in bitsquare(w):yield (i,),a

def check_coordinates(n,table,den):
    sq=[0]*n;cross={e:0 for e in table};count=0
    for ids,a in sparse_coordinates(n,table,den):
        count+=1
        for i in ids:sq[i]+=a*a
        if len(ids)==2:cross[ids]+=a*a
    for (i,j),d in table.items():
        ck(sq[i]+sq[j]-2*cross[i,j]==4*d*d)
    return count
def star_witnesses(h=30):
    first={(0,1)}
    for i in range(1,h):first.update(((0,2*i),(2*i,2*i+1)))
    if h==30:
        target=[6,16,17,20]
        second={edge(k,i) for k in range(4,7) for i in [k-4,k-3]}
        n=7
    elif h==33:
        target=[21,13,17,17]
        second={(0,1),(1,2),(2,3)}
        n=4
    else:raise ValueError(h)
    old=adjacent(n,second)
    for j,w in enumerate(target):
        for _ in range(w-len(old[j])):
            second.add((j,n));n+=1
    ck(n==2*h and len(first)==len(second)==n-1)
    def zero_counts(edges,q):
        # dp counts subtree assignments given that the root is 0 or
        # a specified nonzero vector. Number of labels collinear with
        # a fixed nonzero vector, excluding zero, is q-1.
        a=adjacent(n,edges);order,parent=rooted(n,edges)
        zz=[1]*n;uu=[1]*n
        for i in order[::-1]:
            if i==0:break
            j=parent[i]
            zz[j]*=zz[i]+(q*q-1)*uu[i]
            uu[j]*=zz[i]+(q-1)*uu[i]
        return zz[0]+(q*q-1)*uu[0]
    def profile(edges):
        d2=sum(len(x)**2 for x in adjacent(n,edges))
        nodes=[()]+[((i,j),) for i in range(n) for j in (1,2,3)]
        for i,j in sorted(edges):
            for s,t in product((1,2,3),repeat=2):nodes.append(((i,s),(j,t)))
        def near(a,b):
            x=dict(a);y=dict(b)
            return all(abs(x.get(i,0)-y.get(i,0))!=2 for i in x.keys()|y.keys())
        close=sum(near(a,b) for a,b in combinations(nodes,2))
        N=len(nodes)
        return dict(n=n,m=len(edges),d2=d2,N=N,near=close,far=N*(N-1)//2-close)
    s1=profile(first);s2=profile(second)
    ck(s1==s2)
    if h==30:
        ck(1587**3<4*10**9)
        bs=[3302,6350,6612,7369]
        ck(all(u*u*10**9<v**3 for u,v in zip(target,bs)))
        ck(1587*30>2*sum(bs))
    else:
        ck(h**3>8*(2*h-1)**2)
        ck(s1['near']==85504 and s1['far']==221432)
    for p in (2,3,5,7,11,13,17,19):
        a,b=zero_counts(first,p),zero_counts(second,p)
        ck(a<=(p**3+p**2-p)**h < p**(4*h-8)<=b)
    return s1|dict(zero_counts_F2=[zero_counts(e,2) for e in (first,second)])

def grid_checks():
    # All finite induced subcomplexes produced from the boundary of a
    # 3-simplex with two levels, represented by nonempty faces.
    result=[]
    for N in (2,3):
        P=[x for x in product(range(N+1),repeat=4) if max(x)==N and min(x)==0]
        E=[edge(i,j) for i,j in combinations(range(len(P)),2)
           if max(abs(a-b) for a,b in zip(P[i],P[j]))<=1]
        adj=adjacent(len(P),E);moves=0
        for m in range(1,15):
            S=[i for i in range(4) if m>>i&1]
            P0=[x for x in P if all(x[i]>0 for i in S)]
            for v in range(N):
                f=lambda x:tuple(max(t,v) if i in S else t for i,t in enumerate(x))
                g=lambda x:tuple(max(t,v+1) if i in S else t for i,t in enumerate(x))
                a=lambda x:tuple(N if i in S else min(t,N-v) for i,t in enumerate(x))
                b=lambda x:tuple(N if i in S else min(t,N-v-1) for i,t in enumerate(x))
                for x,y in product(P0,repeat=2):
                    if max(abs(u-w) for u,w in zip(x,y))>1:continue
                    ck(max(abs(u-w) for u,w in zip(f(x),g(y)))<=1)
                    ck(max(abs(u-w) for u,w in zip(a(x),b(y)))<=1)
                    moves+=2
        result.append(dict(N=N,n=len(P),edges=len(E),clamp_checks=moves))
    return result

def all_checks():
    cases=[]
    for k in (simplex_example(),fixed_J()):
        n,A,B,den,stats=make_pair(k)
        stats['coordinate_columns']=[check_coordinates(n,k,den) for k in (A,B)]
        cases.append(stats)
    return dict(pair_examples=cases,trees=[star_witnesses(h) for h in (30,33)],cubical=grid_checks())

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    stats=all_checks();out=Path(__file__).with_suffix('.json')
    if args.write:out.write_text(json.dumps(stats,indent=2)+'\n',encoding='utf8')
    else:ck(json.loads(out.read_text(encoding='utf8'))==stats)
    print(json.dumps(stats,indent=2))
