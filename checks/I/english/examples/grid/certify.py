"""Self-contained audit of binary certificates in the paper. Requires Python >=3.10."""
from itertools import product
from collections import Counter
def rank(rows):
    rows=[list(r) for r in rows if any(r)]
    k=0
    while rows:
        a,b=next((a,b) for a,row in enumerate(rows) for b,x in enumerate(row) if abs(x)==1)
        p=rows.pop(a)
        new=[]
        for row in rows:
            m=row[b]*p[b]
            v=[x-m*y for x,y in zip(row,p)]
            if any(v):new.append(v)
        rows=new;k+=1
    return k
# row-echelon canonical vector coordinates projected from the generators
def quotient(L,G):
    R=[list(r) for r in L if any(r)]
    T=[];piv=[]
    while R:
        a,b=next((a,b) for a,row in enumerate(R) for b,x in enumerate(row) if abs(x)==1)
        p=R.pop(a)
        if p[b]==-1:p=[-x for x in p]
        def cut(rows):
            return [[x-row[b]*y for x,y in zip(row,p)]for row in rows]
        R=[v for v in cut(R) if any(v)];T=cut(T)+[p];piv.append(b)
    free=[i for i in G if i not in piv]
    reps={i:tuple(int(j==i) for j in free) for i in free}
    reps.update({b:tuple(-p[j]for j in free)for p,b in zip(T,piv)})
    return free,reps

def ladder(n,claims,dim=True):
    pts=range(1,2*n+1)
    def le(i,j):return (i-1)%n<=(j-1)%n and (i-1)//n<=(j-1)//n
    def span(src,rel,labels):
        p=list(map(int,src));r=[(int(w[0]),tuple(map(int,w[1:])))for w in rel.split('/')]
        dims=[]
        g=len(p);h=len(r)
        G=[(i,j) for i in range(g) for j in range(g) if le(p[j],p[i])]
        H=[(k,l) for k in range(h) for l in range(h) if le(r[l][0],r[k][0])]
        eq=[[r[k][1][i]*int(j==m) for i,j in G]+[-int(k==c)*r[l][1][m] for c,l in H]for k in range(h)for m in range(g)]
        assert len(G)+len(H)-rank(eq)==1
        assert all(rank([v for q,v in r if le(q,t)])==sum(le(q,t)for q,v in r)for t,_ in r)
        assert not any(le(q,b) for q,_ in r for b in p)
        for q,v in r:
            assert all(not x or le(p[i],q) for i,x in enumerate(v))
        free={};vectors={}
        for i in pts:
            free[i],vectors[i]=quotient([v for q,v in r if le(q,i)],[j for j,w in enumerate(p) if le(w,i)])
            dims.append(len(free[i]))
        assert ''.join(map(str,dims))==labels
        return {(i,j):tuple(zip(*(vectors[j][x]for x in free[i])))for i in pts for j in pts if le(i,j) and free[i] and free[j]}
    reps=[]
    masks=[tuple(i for i in pts if s>>(i-1)&1) for s in range(2**(2*n))]
    for subset in masks[1:]:
        if any(le(i,k) and le(k,j) and k not in subset for i in subset for j in subset for k in pts):continue
        done={subset[0]}
        for _ in subset:done|={i for i in subset if any(le(i,j) or le(j,i)for j in done)}
        if len(done)<len(subset):continue
        reps.append({(i,j):((1,),)for i in subset for j in subset if le(i,j)})
    for line in claims.strip().splitlines():
        v,g,r=line.split()
        reps.append(span(g,r,v))
    print(n,len(reps))
    rows=[]
    N=len(masks)
    for r in reps:
        active=sum(1<<(i-1) for i,j in r if i==j)
        cache={}
        out=bytearray(N*N)
        for s,t in product(range(N),repeat=2):
            u,v=s&active,t&active
            key=(u,v)
            if key not in cache:
                U=masks[u];V=masks[v]
                a=[[x for i in U for x in (r[i,j][l] if (i,j)in r else (0,)*len(r[i,i]))]for j in V for l in range(len(r[j,j]))]
                cache[key]=rank(a)
            out[s*N+t]=cache[key]
        rows.append(out)
    for dis in [1,0]:
        raw={tuple(a[s*N+t] for a in rows) for s,t in product(range(N),repeat=2) if not dis or not(s&t) or(s==t and s.bit_count()==1)}
        print(n,dis,len(raw),rank(sorted(raw)))
claims4="""
00110121 36 811
00111121 35 811
00111221 356 7111/8001
01111221 25 811
01221221 235 7011/8101
01211221 235 4010/7111
01211220 235 4010/7111/8100
01111211 25 711
01210110 23 401/711
01111210 25 711/810
01211210 235 4010/7101/7011
01101210 25 410/711
01211110 235 4010/6101/7011
02211210 225 4100/6011/7101
11211110 13 401/711
12211210 12 401/711
12212210 125 4010/6111/7001
12211110 12 401/611
12211100 12 401/611/710
12111100 12 301/611
12101100 12 301/410/611
"""
claims3="""
011121 24 611
121110 12 301/511
"""
ladder(3,claims3)
ladder(4,claims4)
