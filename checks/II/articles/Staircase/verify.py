"""Independent regression checks for the rectangular version in Staircase.tex.

Python 3.10+ standard library only. No cryptographic or external inputs.
Run python -B verify.py to compare output to the stored record. Use --write to save.
"""
from itertools import product, permutations
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
import json, sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

out = Counter()
examples = {}
rng = Random(29122026)
INF = 10**6

def binary(m,n):
    for cols in product(range(1,1<<n),repeat=m):
        dual = [[] for _ in range(m)]
        for w in range(1,1<<n):
            v = [((c&w).bit_count()&1) for c in cols]
            if sum(v)==1:
                dual[v.index(1)].append(w)
        for rows in product(*dual):
            yield [[(c>>i)&1 for i in range(n)] for c in cols], [[(r>>i)&1 for i in range(n)] for r in rows]

def shear(m,n,p):
    # Forward columns are stored as rows. Shears in the ambient n-space
    # apply to A on the left and to B inversely on the right.
    f=[[int(i==j) for j in range(n)] for i in range(m)]
    g=[r[:] for r in f]
    for _ in range(4*n):
        i,j=rng.sample(range(n),2)
        t=rng.randrange(1,p)
        for x in range(m):
            f[x][i]=(f[x][i]+t*f[x][j])%p
            g[x][j]=(g[x][j]-t*g[x][i])%p
    return f,g

def dist(graph):
    d=[]
    for x in range(len(graph)):
        ds=[INF]*len(graph)
        ds[x]=0
        todo=[x]
        for u in todo:
            for v in graph[u]:
                if ds[v]==INF:
                    ds[v]=ds[u]+1
                    todo.append(v)
        d.append(ds)
    return d

def det(matrix,p):
    t=[row[:] for row in matrix]
    d=1
    for i in range(len(t)):
        piv=next((j for j in range(i,len(t)) if t[j][i]%p),None)
        if piv is None:
            return 0
        if piv!=i:
            d=-d
            t[i],t[piv]=t[piv],t[i]
        d=d*t[i][i]%p
        z=pow(t[i][i],-1,p)
        for j in range(i+1,len(t)):
            q=z*t[j][i]%p
            for k in range(i+1,len(t)):
                t[j][k]=(t[j][k]-q*t[i][k])%p
    return d

def test(f,g,p,labels,deep):
    m,n=len(f),len(f[0])
    l=max(labels)+1
    assert set(labels)==set(range(l))
    assert all(sum(g[i][j]*f[k][j] for j in range(n))%p==int(i==k) for i in range(m) for k in range(m))
    graph=[set() for _ in range(l+n)]
    for i in range(m):
        for j in range(n):
            if f[i][j]:
                graph[labels[i]].add(l+j)
            if g[i][j]:
                graph[l+j].add(labels[i])
    if len(set(labels))<m:
        out["padded"]+=1
    for mask in range(1,1<<m):
        counts=Counter(labels[i] for i in range(m) if mask>>i&1)
        s=mask.bit_count()
        sub=[{v for v in row if v>=l or v in counts} for row in graph]
        ds=dist(sub)
        r=[min(max(ds[a][l+j],ds[l+j][a]) for a in counts) for j in range(n)]
        assert sum(t<=2*len(counts)-1 for t in r)>=s
        out["local_Hall_tests"]+=1
        entropy=1
        for b in counts.values():
            entropy*=b**b
        for q in (1,2,3,4):
            c=(1<<(q+1))-3
            t=sum(z<=c for z in r)
            assert t**(q*s)>=entropy*s**((q-1)*s)
            out["entropy_tests"]+=1
            if t<s:
                out["deficiency_c"+str(c)]+=1
                if t**(q*s)==entropy*s**((q-1)*s):
                    out["sharp_entropy_nontrivial"]+=1
    if not deep:
        return
    terms={}
    for sig in permutations(range(n),m):
        val=1
        for i,j in enumerate(sig):
            val=val*f[i][j]%p
            if val==0:
                break
        if not val: continue
        w=(val*det([[g[i][j] for j in sig] for i in range(m)],p))%p
        if w: terms[sig]=w
    assert sum(terms.values())%p==1
    out["nonzero_terms"]+=len(terms)
    medges={(x,y) for x in range(m) for y in range(n) if f[x][y]}
    def mass(P,E):
        return sum(w for sig,w in terms.items() if all(sig[x]==y for x,y in P) and all(sig[x]!=y for x,y in E))%p
    def partial(order):
        # Directed cut after deleting chosen left types. Crossings only go forward.
        z={a for a in range(l) if rng.randrange(4)==0} if order else set()
        residual=[row-z if k not in z else set() for k,row in enumerate(graph)]
        ds=dist(residual)
        avail=set(range(l+n))-z
        groups=[]
        while avail:
            u=min(avail)
            comp={v for v in avail if max(ds[u][v],ds[v][u])<INF}
            groups.append(comp)
            avail-=comp
        top=[]
        todo=set(range(len(groups)))
        while todo:
            j=next(i for i in sorted(todo) if not any(residual[v]&groups[i] for t in todo-{i} for v in groups[t]))
            top.append(j)
            todo.remove(j)
        rank={x:i for i,j in enumerate(top) for x in groups[j]}
        if not rank:return
        cuts=sorted(rng.sample(range(1,len(top)),min(2,len(top)-1)))
        ix={x:sum(z<=v for z in cuts) for x,v in rank.items()}
        monitored={(x,y) for (x,y) in medges if labels[x] in z or ix[labels[x]]!=ix[l+y]}
        bags=defaultdict(int)
        for sig,w in terms.items():
            P=frozenset((x,y) for x,y in enumerate(sig) if (x,y) in monitored)
            bags[P]=(bags[P]+w)%p
        assert sum(bags.values())%p==1
        if len({len(P) for P in bags})>1:
            out["variable_cut_cardinality"]+=1
        for P,val in bags.items():
            if not val:
                out["vanishing_cut_event"]+=1
                continue
            E=monitored-P
            assert mass(P,E)==val
            p0=mass(P,set())
            if p0!=val:
                out["exclusion_changes_mass"]+=1
                if not p0:
                    out["unconditioned_zero"]+=1
                    if "witness" not in examples:
                        examples["witness"]=dict(field=p,A_transpose=f,B=g,labels=labels,Z=sorted(z),groups=ix,chosen=sorted(P),excluded=sorted(E),mass=val)
            restricted=[set() for _ in range(l+n)]
            for i,y in monitored:
                restricted[labels[i]].add(l+y)
            for j in range(l,l+n):
                restricted[j].update(graph[j])
            dd=dist(restricted)
            for x,y in P:
                assert dd[y+l][labels[x]]<=2*len(z)*(len(cuts)+1)-1
                out["weighted_return_tests"]+=1
            out["conditioned_events"]+=1
    for i in range(3):
        partial(i)

def main():
    for n in (2,3,4):
        for m in range(1,n):
            key="all_binary_left_"+str(m)+"_right_"+str(n)
            for f,g in binary(m,n):
                out[key]+=1
                test(f,g,2,tuple(range(m)),out[key]%13==1)
    for p in (2,3,5,7):
        for rep in range(150):
            m=rng.randrange(2,7)
            n=m+rng.randrange(1,3)
            f,g=shear(m,n,p)
            tags=[rng.randrange(rng.randrange(1,m+1)) for _ in range(m)]
            lab=sorted(set(tags))
            labels=tuple(lab.index(k) for k in tags)
            test(f,g,p,labels,True)
            out["random_field_"+str(p)]+=1
    record=dict(counts=out,examples=examples)
    path=Path(__file__).with_name("checked.json")
    print(json.dumps(record,indent=2,sort_keys=True))
    if '--write' in sys.argv:
        path.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n',encoding='utf8')
    else:
        assert json.loads(path.read_text(encoding='utf8'))==json.loads(json.dumps(record))

if __name__=="__main__": main()
