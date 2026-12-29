"""Private finite checks for the large-subtree argument. No external imports or network.
The comparison proof does not rely on these samples. Uses a deliberately simple
maximum weight matching by subset DP for small degrees only."""
from collections import Counter, defaultdict
from itertools import permutations,combinations,combinations_with_replacement
from random import Random
from functools import lru_cache
from math import ceil
from json import dumps
rng=Random(6312)

def family(n):
    layer=[[[]]]
    def canon(g):
        def rec(u,p):return tuple(sorted(rec(v,u) for v in g[u] if v!=p))
        return min(rec(u,None) for u in range(len(g)))
    for i in range(1,n):
        output={}
        for g in layer:
            for j in range(i):
                new=[nbr[:] for nbr in g]+[[j]]
                new[j].append(i)
                output[canon(new)]=new
        layer=list(output.values())
    return layer

def tree(n):
    g=[[] for i in range(n)]
    for i in range(1,n):
        j=rng.randrange(i)
        g[j].append(i)
        g[i].append(j)
    return g

class Rooted:
    def __init__(self,g,r):
        self.n=n=len(g)
        self.r=r
        self.order=o=[r]
        self.sub=s=[{i} for i in range(n)]
        self.parent=p=[None]*n
        self.children=c=[[] for i in range(n)]
        self.depth=d=[0]*n
        for u in o:
            for v in g[u]:
                if v!=p[u]:
                    p[v]=u
                    c[u].append(v)
                    d[v]=d[u]+1
                    o.append(v)
        for u in o[:0:-1]:s[p[u]]|=s[u]
        self.size=list(map(len,s))
        self.hist=[Counter(d[w] for w in s[u]) for u in range(n)]
        self.b=[[0]*n for _ in range(n)]
        for u in o:
            for i in s[u]:
                for j in s[u]:
                    self.b[i][j]=d[u]
        self.dist=[[d[x]+d[y]-2*self.b[x][y] for y in range(n)]for x in range(n)]
    def cutoff(self,t):
        self.heavy=H={v for v in self.order if self.size[v]>=t}|{self.r}
        self.tag=tag={}
        self.chain=ch=defaultdict(dict)
        for v in self.order:
            if v in H:
                p=self.parent[v];tag[v]=v if p is None or sum(w in H for w in self.children[p])>1 else tag[p]
                ch[tag[v]][self.depth[v]]=v

def good_pairs(X,Y,R):
    S=[(a,b) for a,b in R]
    for a,b in S:
        assert X.depth[a]==Y.depth[b]
    return all((a in X.sub[c])==(b in Y.sub[d]) and (c in X.sub[a])==(d in Y.sub[b]) for (a,b),(c,d) in combinations(S,2))

def chain_extend(X,Y,H):
    seen=set()
    F=set()
    for a,b in H:
        A,B=X.tag[a],Y.tag[b]
        if (A,B) in seen: continue
        seen.add((A,B))
        for i in X.chain[A].keys()&Y.chain[B].keys(): F.add((X.chain[A][i],Y.chain[B][i]))
    assert good_pairs(X,Y,F)
    assert len(seen)<=len(X.chain)+len(Y.chain)
    return F

def weights(X,Y,H,q,r):
    def bin_of(d):return (d+r)//q
    def hist(X,a):return Counter(bin_of(X.depth[i])for i in X.sub[a])
    def Q(a,b):
        if a in X.heavy: return (hist(X,a)&hist(Y,b)).total()
        return (X.hist[a]&Y.hist[b]).total()
    @lru_cache(None)
    def best(a,b):
        A=[i for i in X.children[a] if i not in X.heavy]
        B=[j for j in Y.children[b] if j not in Y.heavy]
        if len(A)<len(B):return match(B,A,True)
        return match(A,B,False)
    def match(A,B,swap):
        entries=[(0,())]*(1<<len(B))
        for i in A:
            new=entries[:]
            for j,b in enumerate(B):
                a,c=(b,i) if swap else (i,b)
                wt,S=best(a,c)
                edge=wt+Q(a,c)**2
                for mask in range(len(entries)):
                    if mask>>j&1:continue
                    val,T=entries[mask];to=mask|(1<<j)
                    if val+edge>new[to][0]:new[to]=(val+edge,T+S+((a,c),))
            entries=new
        return max(entries)
    S=H.copy()
    for a,b in H:S.update(best(a,b)[1])
    assert good_pairs(X,Y,S)
    def W(S):return sum(x*x for x in X.size+Y.size)-2*sum(Q(a,b)**2 for a,b in S)
    return S,Q,W

def produce(X,Y,H,q,r):
    S,Q,W=weights(X,Y,H,q,r)
    used={}
    inv={}
    def pair(A,B,fx,fy):
        by=defaultdict(list)
        for y in B:
            if y not in inv:by[fy(y)].append(y)
        for x in A:
            ys=by[fx(x)]
            if x not in used and ys:
                y=ys.pop()
                used[x]=y;inv[y]=x
    for a,b in sorted(S,key=lambda ab:-X.depth[ab[0]]):
        A,B=X.sub[a],Y.sub[b]
        pair(A,B,lambda x:X.depth[x],lambda y:Y.depth[y])
        if a in X.heavy:pair(A,B,lambda x:(X.depth[x]+r)//q,lambda y:(Y.depth[y]+r)//q)
        assert sum(used.get(x) in B for x in A)==Q(a,b)
    for x,y in zip(sorted(X.sub[X.r]-used.keys(),key=X.depth.__getitem__),sorted(Y.sub[Y.r]-inv.keys(),key=Y.depth.__getitem__)):
        used[x]=y;inv[y]=x
    n=X.n
    assert len(used)==len(inv)==n
    C1=sum(abs(X.b[i][j]-Y.b[used[i]][used[j]])for i in range(n)for j in range(n))
    assert C1<=W(S)
    return used,W(S),W

def compare(X,Y,couplings,q):
    n=X.n;p=len(couplings)
    z=Counter()
    A=0;C=0
    for f in couplings:
        A+=sum(abs(X.depth[i]-Y.depth[f[i]]) for i in range(n))
        for u in X.order:
            for v in Y.order:
                if X.depth[u]==Y.depth[v]:
                    z[u,v]+=sum(f[i] in Y.sub[v] for i in X.sub[u])
    C=sum(h*h for h in X.size+Y.size)*p*p-2*sum(z0*z0 for z0 in z.values())
    strong={(u,v) for (u,v),z0 in z.items() if 4*z0>3*p*max(X.size[u],Y.size[v])}
    B0=sum(h*h for h in X.size+Y.size)*p*p-2*sum(z[u,v]**2 for u,v in strong)
    assert B0<=14*C
    m=ceil(n/q);Htot=Atot=Wtot=0
    for t in range(m,2*m):
        X.cutoff(t);Y.cutoff(t)
        H={(u,v) for (u,v) in strong if u in X.heavy and v in Y.heavy and 2*(p*max(X.size[u],Y.size[v])-z[u,v])<p*t}
        assert good_pairs(X,Y,H)
        Hsum=sum(X.size[u] for u in X.heavy)+sum(Y.size[v] for v in Y.heavy)-sum(X.size[u]+Y.size[v] for u,v in H)
        Htot+=Hsum
        S=H.copy()
        for a,b in sorted(strong,key=lambda ab:X.depth[ab[0]]):
            if a not in X.heavy and b not in Y.heavy and (X.parent[a],Y.parent[b])in S:
                S.add((a,b))
        assert good_pairs(X,Y,S)
        F=chain_extend(X,Y,H)
        assert good_pairs(X,Y,F|S)
        Z=sum(p*(X.size[a]+Y.size[b])-2*z[a,b] for a,b in F)
        for r in range(q):
            f,w,W=produce(X,Y,F,q,r)
            assert w<=W(S)
            assert p*sum(X.depth[i]!=Y.depth[f[i]] for i in range(n))<=A+Z
            xc=lambda i:(X.depth[i]+r)//q
            yc=lambda i:(Y.depth[i]+r)//q
            assert p*sum(abs(xc(i)-yc(f[i])) for i in range(n))<=sum(abs(xc(i)-yc(g[i])) for i in range(n) for g in couplings)
            Wtot+=w;Atot+=sum(abs(X.depth[i]-Y.depth[f[i]]) for i in range(n))
    assert Htot*p*p<=8*B0
    if q**3<=n:
        den=m*q*m*(p*n*A+C)
        assert n*Atot*p*p<=1000*den
        assert Wtot*p*p<=1000*den
    return Htot,len(strong)

def run():
    output=Counter()
    for n in range(2,8):
        for g,h in combinations_with_replacement(family(n),2):
            X=Rooted(g,rng.randrange(n));Y=Rooted(h,rng.randrange(n))
            def obj(f):return sum(abs(X.dist[i][j]-Y.dist[f[i]][f[j]])for i in range(n)for j in range(i))
            f=min(permutations(range(n)),key=obj)
            for q in (1,2,3):compare(X,Y,[f],q);output['small']+=1
            compare(X,Y,[f,rng.sample(range(n),n)],2);output['half']+=1
    for _ in range(90):
        n=rng.randrange(9,48)
        X=Rooted(tree(n),rng.randrange(n));Y=Rooted(tree(n),rng.randrange(n))
        compare(X,Y,[rng.sample(range(n),n) for j in range(rng.randrange(1,5))],rng.randrange(2,6));output['random']+=1
    # Deliberate long unary chains with a few transfers between distant branches.
    for _ in range(90):
        lengths=[rng.randint(3,13) for u in range(5)]
        g=[[]]
        for length in lengths:
            a=0
            for j in range(length):
                g[a].append(len(g));g.append([a]);a=len(g)-1
        X=Rooted(g,0);Y=Rooted(g,0)
        n=len(g);f=list(range(n));g=f[:]
        for z in range(rng.randint(0,5)):
            a,b=rng.sample(range(n),2)
            f[a],f[b]=f[b],f[a]
        compare(X,Y,[g,g,f],rng.randrange(2,9));output['chain']+=1
    print(dumps(output,indent=2,sort_keys=True))
if __name__=='__main__':run()
