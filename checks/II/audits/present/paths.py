"""Finite rational checks for the merge-tree path compression argument.
Groups of presentations switch by generator relabellings; redundant endpoint
edges are allowed. All tied endpoint heights are compared explicitly.
"""
import sys,json,itertools,random
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
def require(c,*d):
    if not c:raise ValueError(*d)
def merge(d):
    d=[r[:]for r in d]
    for k in range(len(d)):
        for i in range(len(d)):
            for j in range(len(d)):d[i][j]=min(d[i][j],max(d[i][k],d[k][j]))
    return d
def weights(mu,S):
    # sorted forest merge heights from pairwise first common heights
    T={i:i for i in S};res=[]
    for h,i,j in sorted((mu[i][j],i,j)for i,j in itertools.combinations(S,2)):
        if T[i]!=T[j]:
            a,b=T[i],T[j]
            T={k:(a if x==b else x)for k,x in T.items()};res.append(h)
    return tuple(res)
def normalized(mu,S):
    # Removing dominated rays should keep exactly the same points of the ambient tree.
    return {tuple(mu[i]):mu[i][i] for i in S if not any(i!=j and mu[i][j]==mu[i][i] and
            (mu[j][j]<mu[i][i] or j<i) for j in S)}
def same_at(mu,A,B):
    for x,y in ((A,B),(B,A)):
        for i in x:
            if not any(mu[i][j]==mu[i][i] for j in y):return False
    return True
def one(rng,n,k):
    es=list(itertools.combinations(range(n),2))
    vals=[]
    for _ in range(k+1):
        bs=[rng.randint(0,5)for i in range(n)]
        vals.append(bs+[max(bs[i],bs[j])+rng.randint(0,3)for i,j in es])
    # At the switches a point selects a representation among all current generators.
    def ultr(v):
        m=[[0]*n for _ in range(n)]
        for i in range(n):m[i][i]=v[i]
        for (i,j),w in zip(es,v[n:]):m[i][j]=m[j][i]=w
        return merge(m)
    nt=2*n;tok=list(range(nt))
    plans=[{}for _ in range(k)]
    for i in tok:
        gen=i%n;ht=vals[0 if i<n else k][gen]
        for t in (range(k) if i<n else reversed(range(k))):
            a,b=(t,t+1)if i<n else(t+1,t)
            u=ultr(vals[a]);gen=rng.choice([v for v in range(n)if u[gen][v]<=ht])
            plans[t][i]=(ht,gen)
            ht=max(ht,vals[b][gen])
    times=[];event_vel=[]
    for t in range(k):
        aff=list(zip(vals[t],vals[t+1]))+[(h,h)for h,g in plans[t].values()]
        knots={F(0),F(1)}
        for (a,b),(c,d) in itertools.combinations(aff,2):
            if a+d!=b+c:
                x=F(a-c,a+d-b-c)
                if 0<x<1:knots.add(x)
        B=sorted(knots)
        for i,x in enumerate(B):
            if i:
                times.append((t,(B[i-1]+x)/2))
            times.append((t,x))
    ulist=[]
    for t,x in times:
        h=[(1-x)*a+x*b for a,b in zip(vals[t],vals[t+1])]
        mu=ultr(h)
        levels=[max(v,h[g])for v,g in plans[t].values()]
        proj=[[max(levels[i],levels[j],mu[plans[t][i][1]][plans[t][j][1]])for j in tok]for i in tok]
        if ulist and ulist[-1][0]==t+x:
            require(ulist[-1][1]==proj)
            continue
        ulist.append((t+x,proj))
    h=[t for t,mu in ulist];U=[mu for t,mu in ulist]
    def dom(i,j,a):return U[a][i][j]==U[a][j][j] # i sees j on its ray
    A=set(range(n));B=set(range(n,nt));changes={0,len(U)-1}
    start=[0]*nt;end=[len(U)-1]*nt
    for ids,knot,modify in [(A,range(len(U)),end),(B,reversed(range(len(U))),start)]:
        for z in knot:
            while True:
                dead=next((j for j in sorted(ids)if any(i!=j and dom(i,j,z)for i in ids)),None)
                if dead is None:break
                ids.remove(dead);modify[dead]=z;changes.add(z)
    for i in range(n):
        for j in range(n,nt):
            eq=[a for a,M in enumerate(U)if M[i][i]==M[j][j]]
            if eq:changes.update((min(eq),max(eq)))
    require(all(z%2==0 for z in changes),changes)
    def close(x,y):return tuple(i for i in tok if start[i]<=x<y<=end[i])
    blocks=[];deletions=0
    for x,y in zip(sorted(changes),sorted(changes)[1:]):
        labels=sorted(close(x,y),key=lambda i:(U[x+1][i][i],i))
        kept={}; cuts={x,y}
        for i in labels:
            hit=[a for a in range(x,y+1)if any(a in kept[j] and dom(j,i,a)for j in kept)]
            if hit:
                lo,hi=min(hit),max(hit);cuts.update([lo,hi])
                deletions+=int(lo<hi)
                kept[i]=set(range(x,lo+1))|set(range(hi,y+1))
            else:kept[i]=set(range(x,y+1))
        require(all(z%2==0 for z in cuts))
        for s,e in zip(sorted(cuts),sorted(cuts)[1:]):
            labels=tuple(sorted(i for i,a in kept.items()if (s+1) in a))
            require(bool(labels))
            if blocks:
                require(same_at(U[s],labels,blocks[-1][2]))
            else:require(same_at(U[0],labels,tok[:n]))
            for a in range(s+1,e):
                require(all(not dom(i,j,a)for i in labels for j in labels if i!=j))
            blocks.append((s,e,labels))
    require(same_at(U[-1],blocks[-1][2],tok[n:]))
    # For each elementary subinterval compare derivative coordinates as multisets.
    def events(S,M):return tuple(sorted(M[i][i]for i in S))+weights(M,S)
    chart=0
    for a,b,S in blocks:
        chart+= (b-a)//2
        for z in range(a,b,2):
            dx=h[z+2]-h[z];t=int(h[z+1])
            motion=Counter(abs(s-r)for r,s in zip(vals[t],vals[t+1]))
            vel=Counter(abs(s-r)/dx for r,s in zip(events(S,U[z]),events(S,U[z+2])) if s!=r)
            require(not vel-motion,vel,motion)
    return chart,len(blocks),deletions

def run():
    rng=random.Random(3771);res=[]
    for n in (2,3,4,5,6):
        for k in (1,2,4,5):
            for i in range(9):res.append(one(rng,n,k))
    return dict(random_paths=len(res),elementary_velocity_submultisets=sum(a for a,b,c in res),
            incomparable_blocks=sum(b for a,b,c in res),deleted_intervals=sum(c for a,b,c in res))
if __name__=='__main__':
    r=run();p=Path(__file__).with_suffix('.json');t=json.dumps(r,indent=2)+'\n'
    if '--write'in sys.argv:p.write_text(t,encoding='utf8')
    else:require(p.read_text(encoding='utf8')==t)
    print(t)
