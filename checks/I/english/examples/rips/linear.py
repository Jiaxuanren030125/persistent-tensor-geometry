# Exact sanity checks of RipsSpectrum §8 on triangle with intrinsic distances 2,3,4.
from itertools import product,combinations,permutations
import json
def rank(vs):
    pivots={}
    for w in vs:
        while w:
            j=w.bit_length()
            if j not in pivots:pivots[j]=w;break
            w^=pivots[j]
    return len(pivots)
def edge(x,y):return tuple(sorted((x,y)))
def homology(vertices,edges,tris):
    ids={e:i for i,e in enumerate(edges)}
    r1=rank((1<<a)^(1<<b) for a,b in edges)
    r2=rank(sum(1<<ids[e] for e in combinations(tri,2)) for tri in tris)
    return (len(vertices)-r1,len(edges)-r1-r2,len(tris)-r2)
def check(counts):
    m=len(counts);K=max(counts)
    x=[(0,i) for i in range(m+1)]
    y=[(1,i) for i in range(K+1)]
    plus=[(x[i+1],y[j+1]) for i,c in enumerate(counts) for j in range(c)]
    e0=[(x[0],s) for s in y]+[(r,y[0]) for r in x[1:]]
    base=e0+plus
    h0=x+y
    ids={v:i for i,v in enumerate(product(range(4),h0))}
    vertices=set(ids.values())
    tris=set();co={};cycles={e:set() for e in plus}
    marks={}
    for e in base:
        a,b=e
        for l in range(4):
            w=(l+1)%4
            i,j,k,r=ids[l,a],ids[l,b],ids[w,a],ids[w,b]
            for u,v,du,dv in ((i,j,0,1),(k,r,0,1),(i,k,1,0),(j,r,1,0),(i,r,1,1)):
                z=edge(u,v)
                val=(du*(l==3))+(dv<<(plus.index(e)+1) if e in plus else 0)
                assert z not in co or co[z]==val
                co[z]=val
            if e in plus and l==0:marks[e]=edge(i,r)
            for f in (tuple(sorted((i,j,r))),tuple(sorted((i,k,r)))):
                tris.add(f)
                for a1,b1 in plus:
                    if a in (a1,x[0]) and b in (b1,y[0]):
                        cycles[a1,b1].add(f)
    edges=set(co)
    assert len(edges)==len(base)*8+len(h0)*4
    assert len(tris)==8*len(base)
    assert all(co[a,b]^co[a,c]^co[b,c]==0 for a,b,c in tris)
    flag={f for f in combinations(range(len(ids)),3) if all(e in edges for e in combinations(f,2))}
    assert tris==flag
    assert all(not all(e in edges for e in combinations(f,2)) for f in combinations(range(len(ids)),4))
    assert homology(vertices,edges,tris)==(1,len(plus)+1,len(plus))
    for e,triangles in cycles.items():
        assert len(triangles)==32
        coord=1<<(1+plus.index(e))
        pairs=[0]*(1+len(plus))
        boundary=set()
        for a,b,c in triangles:
            boundary^={(a,b),(b,c),(a,c)}
            mask=co[a,b]
            while mask:
                pairs[mask.bit_length()-1]^=co[b,c]
                mask^=1<<(mask.bit_length()-1)
        assert not boundary
        assert pairs[0]==coord and pairs[coord.bit_length()-1]==1 and sum(pairs)==coord+1
    for A in range(1<<len(plus)):
        missing={marks[e] for i,e in enumerate(plus) if not (A>>i)&1}
        state={f for f in tris if not missing.intersection(combinations(f,2))}
        assert homology(vertices,edges-missing,state)==(1,1+len(plus),A.bit_count())
    order=[ids[d,x[0]] for d in range(4)]+[ids[0,s] for s in y if s!=y[1]]
    order+= [ids[0,r] for r in x[1:]]
    gap=len(order)
    order+=[ids[0,y[1]]]+[ids[l,a] for a in y+x[1:] for l in (1,2,3)]
    assert set(order)==vertices and len(order)==len(vertices)
    tested=[]
    for i in range(1,len(order)+1):
        S=set(order[:i])
        E={e for e in edges if set(e)<=S}
        T={t for t in tris if set(t)<=S}
        H=homology(S,E,T)
        ready={r for r in x[1:] if all(ids[l,r] in S for l in range(4))}
        count=sum(r in ready for r,s in plus)
        assert H[0]==1 and H[2]==count
        assert all((cycles[r,s]<=T)==(r in ready) for r,s in plus)
        # rank of restrictions H^1(K) -> H^1(T)
        graphcols=[(1<<a)^(1<<b)|(co[a,b]<<len(vertices)) for a,b in E]
        rk=rank(graphcols)-(len(S)-1)
        if i==gap:
            assert rk==len(plus)+1-m
            assert all((v & sum(1<<(1+j) for j,(r,s) in enumerate(plus) if s==y[1]))==0 for v in (co[e] for e in E))
        if i>gap:assert rk==len(plus)+1
        tested.append(H)
    return dict(rows=m,columns=K,vertices=len(vertices)+1,edges=len(edges),triangles=len(tris),marks=len(plus),
                subsets=1<<len(plus),cone_steps=len(tested),H1_gap=m,AW=len(plus)*(len(plus)+1)**2)
print(json.dumps([check(L) for L in [(2,2),(2,3,3),(3,3,3),(4,2,3)]],indent=2))
