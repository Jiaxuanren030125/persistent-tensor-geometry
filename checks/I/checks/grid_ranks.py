"""Independent finite checks for GridRanks.tex over small prime fields.

This code uses the actual vertices and all cover maps. In particular it does
not rely on a list of indecomposables, or assume the generalized-rank formula.
All ranks are exact. Python 3.10+, standard library only.
"""
from itertools import product,combinations
from collections import defaultdict
from random import Random
from pathlib import Path
import sys,json
def require(ok,*why):
    if not ok: raise AssertionError(why)

def rank(rows,p):
    piv={}
    for values in rows:
        v={i:x%p for i,x in values.items() if x%p}
        while v:
            i=min(v)
            if i not in piv:
                a=pow(v[i],-1,p)
                piv[i]={j:x*a%p for j,x in v.items()}
                break
            a=v[i]
            for j,w in piv[i].items():
                b=(v.get(j,0)-a*w)%p
                if b:v[j]=b
                else:v.pop(j,None)
    return len(piv)

def le(a,b):
    return a[0]<=b[0] and a[1]<=b[1]
def vertices(n,m):
    pts=list(product(range(n),range(m)))
    edges=[(s,t) for s,t in product(pts,repeat=2) if le(s,t) and sum(t)==sum(s)+1]
    return pts,edges
def subsets(s):
    for r in range(len(s)+1): yield from map(frozenset,combinations(s,r))
def intervals(P,E):
    between=[(a,b,c) for a,b,c in product(P,repeat=3) if a!=b and b!=c and le(a,b) and le(b,c)]
    for I in subsets(P):
        if not I or any(a in I and b not in I and c in I for a,b,c in between):continue
        hit={min(I)}
        while True:
            r=len(hit)
            for a,b in E:
                if a in I and b in I and (a in hit or b in hit): hit.update((a,b))
            if len(hit)==r:break
        if hit==I:yield I
def upper(P,S):return frozenset(x for x in P if any(le(y,x) for y in S))
def indep_data(P,E):
    all_tests={}
    plan={}
    facade={}
    top=P[-1]
    for I in intervals(P,E):
        B=sorted(b for b in I if not any(b!=c and le(b,c) for c in I))
        X,Y=c=tuple(map(max,zip(*B)))
        U=upper(P,I)
        V=upper(P,[(a[0],b[1]) for a,b in zip(B,B[1:])])
        core=frozenset(s for s in P if s[0]<X and s[1]<Y)
        U0=upper(P,U&core)
        H=lambda S:('H',frozenset(S))
        H0=H(U)
        all_tests[H0]=None
        Q=H(V&core)
        if V: all_tests[Q]=None
        require(V<=U0,'invalid',I)
        left=frozenset(s for s in U if s[0]<X and (s in V or s[1]>=Y))
        right=frozenset(s for s in U if s[1]<Y and (s in V or s[0]>=X))
        Cl,Cr=H(left),H(right)
        if left:all_tests[Cl]=None
        if right:all_tests[Cr]=None
        if V==U0:
            negative=[H(s) for s in (left,right) if s]
        else:
            C=('C',U,V,c)
            all_tests[C]=None
            negative=[C]
            K=H(U-(core-V))
            all_tests[K]=None
            facade[C]=(Cl,Cr,H0,K)
        plan[I]=([H0]+([Q] if V else []),negative)
    require(len(all_tests)==len(plan))
    single=[I for I in plan if any(all(le(x,y) for x in I) for y in I)]
    require({S[1] for S in all_tests if S[0]=='H'}==set(single))
    return list(all_tests),plan,facade
def build(P,E,test):
    typ,S=test[:2]
    labels={}
    if typ=='C':V,(X,Y)=test[2:]
    for u in P:
        if u not in S:labels[u]=[]
        elif typ=='H':labels[u]=[1]
        else:
            a=(1 if u[0]<X else 0)+(2 if u[1]<Y else 0)
            labels[u]=[1,2] if a==3 and u in V else ([a] if a else [])
    # Masks 1 and 2 are the two basis vectors, mask 3 is their sum.
    dim={u:len(labels[u]) for u in P}
    if typ=='C':require(any(b==[3] for b in labels.values()))
    maps={}
    for u,v in E:
        maps[u,v]={(i,j):1 for i,y in enumerate(labels[v]) for j,x in enumerate(labels[u]) if x&y}
        if 3 in labels[v]:require(labels[u] in ([],[3]))
    return (dim,maps)
def random_module(P,E,p,rng):
    # Span of a set of recycled generators in a moving quotient of k^d.
    d=5
    def basis(vectors):
        rows={}
        for w in vectors:
            b=w[:]
            for i in sorted(rows):
                if b[i]:b=[(x-b[i]*t)%p for x,t in zip(b,rows[i])]
            j=next((i for i,x in enumerate(b) if x),None)
            if j is not None:rows[j]=[x*pow(b[j],-1,p)%p for x in b]
        return rows
    def mod(b,rows):
        for i in sorted(rows):
            if b[i]:b=[(x-b[i]*t)%p for x,t in zip(b,rows[i])]
        return b
    A=[(rng.choice(P),[rng.randrange(p) for _ in range(d)]) for _ in range(10)]
    B=[(rng.choice(P),[rng.randrange(p) for _ in range(d)]) for _ in range(5)]
    dims={};U={};K={}
    for v in P:
        K[v]=basis([b for x,b in B if le(x,v)])
        U[v]=basis([mod(a,K[v]) for x,a in A if le(x,v)])
        dims[v]=len(U[v])
    mats={}
    for s,t in E:
        mats[s,t]={}
        for j,h in enumerate(sorted(U[s])):
            b=mod(U[s][h],K[t])
            for i,k in enumerate(sorted(U[t])):
                if b[k]:
                    mats[s,t][i,j]=b[k]
                    b=[(x-b[k]*v)%p for x,v in zip(b,U[t][k])]
            require(not any(b))
    return dims,mats
def hom(X,Y,E,p):
    d,L=X;e,R=Y;eq=[]
    for a,b in E:
        for i in range(e[b]):
            for j in range(d[a]):
                row={(a,t,j):v for (r,t),v in R[a,b].items() if i==r}
                row.update({(b,i,t):-v for (t,c),v in L[a,b].items() if j==c})
                eq.append(row)
    return sum(d[a]*e[a] for a in d)-rank(eq,p)
def generalized(M,I,E,p):
    d,F=M
    eq=[];coker={(a,j):{} for a in I for j in range(d[a])}
    for h,(a,b) in enumerate(E):
        if a not in I or b not in I:continue
        for i in range(d[b]):
            row={(0,a,j):v for (t,j),v in F[a,b].items() if i==t}
            row[(0,b,i)]=-1
            eq.append(row)
        for j in range(d[a]):coker[(a,j)][(1,h,j)]=-1
        for (i,j),v in F[a,b].items():coker[(b,i)][(1,h,j)]=v
    adj=rank(eq,p)+rank(coker.values(),p)
    a=min(I)
    for j in range(d[a]):coker[a,j][0,a,j]=1
    return rank(eq+list(coker.values()),p)-adj
def acyclic(G):
    rem=set(G)
    while rem:
        K={i for i in rem if not (G[i]&rem)}
        if not K:return False
        rem-=K
    return True
def check(n,m,p,rng,full):
    P,E=vertices(n,m)
    tests,plan,cover=indep_data(P,E)
    M={S:build(P,E,S) for S in tests}
    num=0;matrix=[];connections=0
    vals={x:{y:hom(M[x],M[y],E,p) for y in tests} for x in tests}
    # Compute the dimensions of the Hom spaces modulo the single-maximum ideal
    # using the displayed projective presentation.
    G={x:set() for x in tests};D={x:set() for x in cover}
    for x in tests:
        require(vals[x][x]==1,'not a brick',x)
        for y in tests:
            if x!=y and vals[x][y] and x[0]==y[0]=='H':G[x].add(y)
            if y not in cover:continue
            L,R,U,K=cover[y]
            q=vals[x][y]-vals[x][L]-vals[x][R]-vals[x][U]+vals[x][K]
            require(0<=q<=1 and (q==0 if x[0]=='H' else True))
            require(x!=y or q==1)
            if x!=y and q:D[x].add(y);connections+=1
    require(acyclic(G) and acyclic(D),'not directed')
    examples=list(M.values())+[random_module(P,E,p,rng) for _ in range(12)]
    if full:examples.extend(build(P,E,('H',I)) for I in plan)
    for j,Y in enumerate(examples):
        H={x: vals[x][tests[j]] if j<len(tests) else hom(M[x],Y,E,p) for x in tests}
        for I,(pos,neg) in plan.items():
            want=sum(H[x] for x in pos)-sum(H[x] for x in neg)
            got=generalized(Y,I,E,p)
            require(want==got,n,m,p,j,I,want,got)
            num+=1
    idx={x:i for i,x in enumerate(tests)}
    for pos,neg in plan.values():
        row=defaultdict(int)
        for x in pos:row[idx[x]]+=1
        for x in neg:row[idx[x]]-=1
        matrix.append(row)
    require(rank(matrix,p)==len(tests))
    return dict(grid=[n,m],p=p,intervals=len(plan),two_wall=len(cover),filtered_edges=connections,rank_comparisons=num)
def ladder(p):
    P,E=vertices(2,3)
    def model(f):
        fibers=[(0,),(0,1,2),(0,1,2),(0,1,3),(0,1,2,3),(0,1)]
        transitions={(a,b):[(f[v] if j==5 and i!=5 else v) for v in fibers[i]] for i,a in enumerate(P)
                     for j,b in enumerate(P) if le(a,b)}
        return dict(zip(P,fibers)),transitions
    modes=[model(x) for x in ((0,0,1,1),(0,1,0,1))]
    def matrix(index,S,T,k=1,mid=(),overlap=False):
        fibers,F=modes[index]
        rows={(b,v):{} for b in T for v in fibers[b]}
        for a in S:
            for b in T:
                if (a,b) not in F or (a==b and not overlap):continue
                count=1 if k==1 else sum(le(a,h) and le(h,b) and a!=h and b!=h for h in mid)
                for u,v in zip(fibers[a],F[a,b]):rows[b,v][a,u]=count
        return rank(rows.values(),p)
    single=double=0
    for S in subsets(P):
        U=set(P)-S
        for T in subsets(U):
            require(matrix(0,S,T)==matrix(1,S,T),S,T)
            single+=1
            if S and T:
                for mid in subsets(U-T):
                    if mid:
                        require(matrix(0,S,T,2,mid)==matrix(1,S,T,2,mid))
                        double+=1
    w=(P[1:4],(P[2],P[4],P[5]))
    ranks=[matrix(i,*w,overlap=True) for i in (0,1)]
    require(ranks==[8,9],ranks)
    return dict(p=p,strict_pairs=single,three_slices=double,overlap_witness=ranks)
def main():
    rng=Random(26301)
    return {'ladders':[ladder(p) for p in (2,3,5,7,101)],'grids':[check(n,m,p,rng,n<=3 and m<=3)
        for n,m,p in [(2,3,2),(2,4,3),(3,3,2),(3,3,3),(3,3,5),(3,4,2),(3,4,5)]]}
if __name__=='__main__':
    ans=main(); path=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:path.write_text(json.dumps(ans,indent=2)+'\n',encoding='utf8')
    else:require(ans==json.loads(path.read_text(encoding='utf8')))
    print(json.dumps(ans,indent=2))
