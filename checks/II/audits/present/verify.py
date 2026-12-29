"""Exact finite checks for presentation reductions. Python 3.10+, standard library."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
from heapq import heappush, heappop
import random, sys, json


def check(x,*data):
    if not x:raise ValueError(data)

def rk2(A,q):
    a,b,c,d=A
    if (a*d-b*c)%q:return 2
    return int(any(x%q for x in A))

def graph_tests(q,nmax):
    gl=[v for v in product(range(q),repeat=4) if rk2(v,q)==2]
    I=(1,0,0,1)
    shift=lambda v:v[2:]+v[:2]
    diff=lambda u,v:rk2(tuple(x-y for x,y in zip(u,shift(v))),q)
    D=[[diff(u,v)for v in gl]for u in gl]
    hist=Counter()
    assignments=0
    for n in range(2,nmax+1):
        es=list(combinations(range(n),2));m=len(es)
        # Fix first GL variable to the identity by simultaneous right multiplication.
        distinct=set()
        for M in product(range(len(gl)),repeat=n-1):
            V=(gl.index(I),)+M
            distinct.add(tuple(D[V[a]][V[b]] for a,b in es))
            assignments+=1
        for mask in range(1,1<<m):
            take=[i for i in range(m) if (mask>>i)&1]
            cols=list(product(range(2),repeat=n-1))
            U=min(sum(v[es[i][0]]==v[es[i][1]] for i in take)for v in [(0,)+w for w in cols])
            got=min(sum(mv[i]for i in take)for mv in distinct)
            check(got==U,n,mask,U,got)
            hist[U]+=1
    return dict(p=q,vertices_max=nmax,matrices=len(gl),assignments=assignments,
                nonempty_simple_graphs=sum(hist.values()),optima={str(i):v for i,v in sorted(hist.items())})

def independent(vects):
    d={}
    for x in vects:
        while x:
            k=x.bit_length()-1
            if k not in d:
                d[k]=x
                break
            x^=d[k]
    return d

def rank(v):return len(independent(v))

def complete(B,n):
    D=independent(B);ans=B[:]
    for i in range(n):
        if i not in D:ans.append(1<<i)
    check(len(ans)==rank(ans)==n)
    return ans

def adapt(A,B,n):
    d={};inter=[]
    for j,v in enumerate(A+B):
        x=v;y=v if j>=len(A) else 0
        while x:
            k=x.bit_length()-1
            if k not in d:
                d[k]=(x,y);break
            a,b=d[k];x^=a;y^=b
        if not x and y:inter.append(y)
    I=rank(inter);check(I==len(inter)==rank(A)+rank(B)-rank(A+B))
    def extra(G):
        L=inter[:]
        for x in G:
            if rank(L+[x])>len(L):L.append(x)
        return L[len(inter):]
    p=extra(A);q=extra(B)
    C=complete(inter+p+q,n)
    t=[0]*(I+len(p))+[1]*(n-I-len(p))
    u=[0]*I+[1]*len(p)+[0]*len(q)+[1]*(n-I-len(p)-len(q))
    for L,H in ((A,t),(B,u)):
        sub=[x for x,h in zip(C,H)if h==0]
        check(rank(sub+L)==rank(L)==rank(sub))
    return C,t,u

def basis_coeff(B):
    d={}
    for i,x in enumerate(B):
        y=1<<i
        while x:
            k=x.bit_length()-1
            if k not in d:
                d[k]=x,y;break
            v,w=d[k];x^=v;y^=w
        check(x)
    def solve(x):
        y=0
        while x:
            v,w=d[x.bit_length()-1]
            x^=v;y^=w
        return y
    return solve

def triangle_presentation():
    # coordinates for the constructive upper bound, with one monochromatic edge
    edges=((0,1),(0,2),(1,2));M=len(edges)
    inc=[v for e in edges for v in e]
    b=2*len(inc);ell=(len(inc)-1).bit_length();r=ell+7;u=r*b;n=2*u
    basis=[1<<i for i in range(n)]
    left=basis[:u];right=basis[u:]
    byvertex=[[i for i,x in enumerate(inc) if x==v]for v in range(3)]
    def shift(i):return i+b if i+b<u else None
    def perm(i):
        k=i//2;v=inc[k];lst=byvertex[v]
        return 2*lst[(lst.index(k)+1)%len(lst)]+i%2
    def Bcol(i):
        a,c=divmod(i,b);v=(1<<(i-b)) if a else 0
        if 1<=a<=ell and ((c//2)>>(a-1))&1:v^=1<<i
        if a==ell+1:v^=1<<(a*b+perm(c))
        return v
    markers=[left,right,[x|y for x,y in zip(left,right)],
             [left[i]|(right[shift(i)]if shift(i)!=None else 0)for i in range(u)],
             [left[i]|(Bcol(i)<<u)for i in range(u)]]
    def F(t):
        P=[(1<< (b+4*e+a)) | (1<<(b+4*e+2+(a^t)))for e in range(M)for a in (0,1)]
        j=2+2*t
        P.append(sum(1<<(b*(j+a)+2*i+a)for a in range(2)for i in range(len(inc))))
        return P
    A,V=F(0),F(1)
    checks=0
    for mask in range(1<<5):
        for T in (A,V):
            # every pair of distinct markers is fixed in both inputs
            if not mask:continue
            for j in range(5):
                if mask>>j&1:
                    check(rank(markers[j]+T)==len(markers[j])+(0 if j==0 else len(T)))
                    checks+=1
    def bit(x):return (x&-x).bit_length()-1
    def mul(x):
        ans=0
        while x:
            j=bit(x);x&=x-1
            ans|=1<<(j^int(inc[(j%b)//2]==2))
        return ans
    for arm in markers:
        check(rank(list(map(mul,arm))+arm)==rank(arm))
    C,t,w=adapt(list(map(mul,A)),V,n)
    check(sum(x!=y for x,y in zip(t,w))==4)
    D=n+1;L=n+3;bs=[C]+[complete(X,n)for X in markers]
    gs=[(j*L,(5-j)*L)for j in range(6)]
    active=[(g[0]+h,g[1])for g in gs for h in [0,1,D]]
    rel=[]
    for j in range(1,6):
        solve=basis_coeff(bs[j-1])
        for i,x in enumerate(bs[j]):
            y=solve(x)
            check(x==sum_xor(bs[j-1][k]for k in range(n)if y>>k&1))
            rel.append((j,i,y,(j*L+(D if i>=len(markers[j-1])else 0),(6-j)*L)))
    xy=sorted(set(x for x,_ in active));yy=sorted(set(y for _,y in active))
    cases=0
    for ft in (t,w):
        ages=[ft]+[[0]*len(X)+[D]*(n-len(X))for X in markers]
        for a,b0 in product(xy,yy):
            G=[sum(int(h+j*L<=a and (5-j)*L<=b0)for h in age)for j,age in enumerate(ages)]
            valid=[(j,i)for j,i,_,(x,y)in rel if x<=a and y<=b0]
            for j,i in valid:check(G[j-1]==n and G[j]>i)
            # Every relation has a unique right-arm pivot.
            check(len(valid)==len(set(valid)))
            collected=[y for j,X in enumerate(bs)for y,h in zip(X,ages[j])if j*L+h<=a and (5-j)*L<=b0]
            check(sum(G)-len(valid)==rank(collected))
            cases+=1
    return dict(ambient=n,anchors=6,marker_intersections=checks,grid_fibres=cases,
                generators=len(bs)*n,relations=len(rel),moving_generator_coordinates=4)

def sum_xor(xs):
    r=0
    for x in xs:r^=x
    return r

def sig(ns,ar):
    layer=[()]*ns[0]
    for m,parent in zip(ns[1:],ar):
        layer=[tuple(sorted(layer[i] for i,w in enumerate(parent) if w==u))for u in range(m)]
    return layer[0]

def trees(N=3,h=3):
    d={}
    for v in product(range(N+1),repeat=h):
        ns=v+(1,)
        for ar in product(*(list(product(range(m),repeat=n))for n,m in zip(ns,ns[1:]))):
            d[sig(ns,ar)]=(ns,ar)
    return d

def deletions(m):
    ns,ar=m
    for i in range(len(ns)-1):
        for a in range(ns[i]):
            for b in [None]+list(range(a)):
                if b is None:
                    if i and a in ar[i-1]:continue
                elif ar[i][a]!=ar[i][b]:continue
                t=list(ns);t[i]-=1;u=list(ar)
                if i:u[i-1]=tuple(b if c==a else c-int(c>a) for c in ar[i-1])
                u[i]=ar[i][:a]+ar[i][a+1:]
                yield i,sig(t,u)

def subquotients(m):
    ns,ar=m
    found=set()
    def rec(i,C,T,above):
        if i<0:
            found.add(sig(tuple(C),tuple(T)));return
        def assign(j,through,out):
            if j==ns[i]:
                rec(i-1,[len(out)]+C,[tuple(out)]+T,through);return
            assign(j+1,through+[None],out)
            parent=above[ar[i][j]]
            if parent is None:return
            for target,oldparent in enumerate(out):
                if parent==oldparent:assign(j+1,through+[target],out)
            assign(j+1,through+[len(out)],out+[parent])
        assign(0,[],[])
    rec(len(ns)-2,[1],[],[0])
    return found

def test_trees():
    T=trees();nodes=list(T);idx={z:i for i,z in enumerate(nodes)}
    adj=[set() for _ in nodes]
    common=[subquotients(T[n])for n in nodes]
    for i,x in enumerate(nodes):
        for j,y in deletions(T[x]):
            adj[i].add((idx[y],j));adj[idx[y]].add((i,j))
    cnt=0
    for w in [(1,1,1),(5,1,2),(1,5,2),(2,1,1000003)]:
        mass={s:sum(a*b for a,b in zip(t[0],w))for s,t in T.items()}
        for i in range(len(nodes)):
            q=[(0,i)];dist={i:0}
            while q:
                R,j=heappop(q)
                if R>dist[j]:continue
                for k,t in adj[j]:
                    nr=R+w[t]
                    if k not in dist or nr<dist[k]:
                        dist[k]=nr;heappush(q,(nr,k))
            for j in range(i,len(nodes)):
                h=max(mass[b]for b in common[i]&common[j])
                check(dist[j]==mass[nodes[i]]+mass[nodes[j]]-2*h)
                cnt+=1
    return dict(trees=len(nodes),elementary_undirected_edges=sum(map(len,adj))//2,pairs_at_four_weights=cnt)

def signature(v,b,T,d):
    # project onto the quotient by the span of the first d coordinates
    R=basis_coeff(T)
    flag=[R(x)>>d for x in v];inc=[];out=[];prev=[];other=[]
    for i in sorted(range(len(v)),key=lambda i:b[i]):
        r1,r2=rank(prev),rank(other)
        prev.append(v[i]);other.append(flag[i])
        if rank(other)>r2:out.append(b[i])
        elif rank(prev)>r1:inc.append(b[i])
    return inc+out

def lipschitz():
    rng=random.Random(55122);ct=0
    for n in range(1,9):
        for _ in range(80):
            T=[1<<i for i in range(n)]
            v=T+[rng.randrange(1<<n)for _ in range(4)]
            for _ in range(20):
                i,j=rng.randrange(n),rng.randrange(n)
                if i!=j:T[i]^=T[j]
            rng.shuffle(T);rng.shuffle(v)
            d=rng.randrange(n+1)
            b=[[max(rng.randrange(-4,6) for _ in range(2)) for _ in v] for _ in range(2)]
            x,y=(signature(v,B,T,d) for B in b)
            for p in [1,2,3,5]:
                check(sum(abs(s-t)**p for s,t in zip(x,y))<=sum(abs(s-t)**p for s,t in zip(*b)))
                ct+=1
    return ct

def run():
    return dict(graphs=[graph_tests(2,5),graph_tests(3,4),graph_tests(5,3)],
                path_lipschitz=lipschitz(),presentation=triangle_presentation(),merge_trees=test_trees())

if __name__=='__main__':
    res=run();path=Path(__file__).with_suffix('.json');data=json.dumps(res,indent=2,sort_keys=True)+'\n'
    if '--write' in sys.argv:path.write_text(data,encoding='utf8')
    else:check(path.read_text(encoding='utf8')==data)
    print(data)
