"""Independent finite stress tests, using Python 3.10+ and only the standard library.
Run from anywhere. The process writes no files.
"""
from itertools import combinations, product
from collections import Counter
from random import Random
from json import dumps

def require(v, *args):
    if not v:
        raise ValueError(args)

def check_flags():
    # Enumerate complete comparison flags in F_2^3 as literal finite sets.
    V = set(range(8)); Z = {0}
    planes = {frozenset({0, u, v, u ^ v}) for u,v in combinations(range(1,8),2)}
    flags = [(Z,{0,u},P,V) for P in planes for u in P if u]
    require(len(flags) == 21)
    times = tuple(product((-1,0,2), repeat=4))
    def labels(vectors,b):
        spans=[];U={0}
        for t in (-1,0,2):
            for v,grade in zip(vectors,b):
                if grade==t:
                    U |= {x^v for x in U}
            spans.append(U.copy())
        require(U==V)
        return spans
    # L lists use the direct set-cardinality quotient formula, with no choice of order or pivot.
    def output(spans, W):
        return tuple(next(t for U,t in zip(spans,(-1,0,2)) if len(U&W[i]) > len(U&W[i-1]))
                     for i in range(1,4))
    def prefix(x,y):
        a,b,c=sorted((abs(u-v) for u,v in zip(x,y)),reverse=True)[:3]
        return a,a+b,a+b+c
    prefix_table = [(i,j,*prefix(x,y)) for i,x in enumerate(times) for j,y in enumerate(times[:i])]
    count=0
    for v in range(8):
        spans=[labels((1,2,4,v),t) for t in times]
        for W in flags:
            outs=[output(x,W) for x in spans]
            for i,j,a,b,c in prefix_table:
                u,w,z = prefix(outs[i],outs[j])
                require(u<=a and w<=b and z<=c, W,v,i,j)
                count+=1
    return {'complete_flags':len(flags),'spanning_tables':8,'comparison_pairs':count}

def gf4():
    # F4 = F2[t]/(t^2+t+1).
    def mul(x,y):
        return (x*(y&1)) ^ (((x<<1)^(7 if x&2 else 0)) if y&2 else 0)
    def rank(u):
        a,b,c,d=u
        return 2 if mul(a,d)^mul(b,c) else int(any(u))
    G=[x for x in product(range(4),repeat=4) if rank(x)==2]
    n=len(G)
    require(n==180)
    ident=G.index((1,0,0,1))
    d=[[rank(tuple(a^b for a,b in zip(x,y[2:]+y[:2]))) for y in G] for x in G]
    choices=0; costs=set()
    # Enumerate gauge-normalized GL(2,4) assignments, collecting edge-rank signatures on K4.
    for a,b in product(range(n), repeat=2):
        head=(d[ident][a],d[ident][b],d[a][b])
        for c, (u,v,w) in enumerate(zip(d[ident],d[a],d[b])):
            costs.add(head + (u,v,w))
            choices+=1
    edges=((0,1),(0,2),(1,2),(0,3),(1,3),(2,3))
    hist=Counter()
    for mask in range(1,64):
        J=[j for j in range(6) if (mask>>j)&1]
        exact=min(sum(v[j] for j in J) for v in costs)
        brute=min(sum(bits[edges[j][0]]==bits[edges[j][1]] for j in J)
                  for bits in product(range(2),repeat=4))
        require(exact==brute,mask,exact,brute)
        hist[exact]+=1
    return {'normalized_assignments':choices,'edge_rank_signatures':len(costs),
            'graphs_by_uncut_optimum':dict(hist)}

def merge_multiset(H):
    R=[*range(len(H))]
    C=Counter()
    for h,i,j in sorted((H[i][j],i,j) for i,j in combinations(R,2)):
        u,v=R[i],R[j]
        if u!=v:
            C[h]+=1
            R=[u if z==v else z for z in R]
    return C

def check_ultrametric(H):
    n=range(len(H))
    for i,j,k in product(n,repeat=3):
        require(H[i][j] <= max(H[i][k],H[k][j]),i,j,k,H)

def closure(H):
    E=[r[:] for r in H]
    n=range(len(H))
    for k,i,j in product(n,repeat=3):
        E[i][j]=min(E[i][j],max(E[i][k],E[k][j]))
    return E

def check_splits():
    rng=Random(22115)
    counts=Counter()
    for n in range(2,11):
        for it in range(180):
            H=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                H[i][j]=H[j][i]=rng.randrange(1,15)
            H=closure(H)
            batch=merge_multiset(H)
            # Lower one edge in any realization then take metric closure.
            i,j=rng.sample(range(n),2)
            h=rng.randint(0,H[i][j])
            K=[x[:] for x in H]
            K[i][j]=K[j][i]=h
            K=closure(K)
            check_ultrametric(K)
            require(merge_multiset(K)+Counter([H[i][j]])==batch+Counter([h]),H,K)
            counts['lowering_one_join']+=1
            # Split off an arbitrary subset and contract it to one vertex in the remainder.
            A=set(rng.sample(range(n),rng.randrange(1,n)))
            B=[i for i in range(n) if i not in A]
            U=[[H[i][j] for j in A] for i in A]
            f=max(map(max,U))
            d=[min(H[i][a] for a in A) for i in B]
            Q=[[0]+d]+[[d[i]]+[min(H[u][v],max(d[i],d[j])) for j,v in enumerate(B)]
                              for i,u in enumerate(B)]
            check_ultrametric(Q)
            require(merge_multiset(U)+merge_multiset(Q)==batch,H,A,Q)
            counts['restriction_contraction']+=1
            # Reattach the block above both its internal height and the initial contact.
            level=max(f,min(d),rng.randrange(1,16))
            T=[x[:] for x in H]
            for i,u in enumerate(B):
                for a in A:
                    T[a][u]=T[u][a]=max(d[i],level)
                for j,v in enumerate(B):
                    T[u][v]=Q[i+1][j+1]
            check_ultrametric(T)
            require(merge_multiset(T)+Counter([min(d)])==batch+Counter([level]),H,A,Q,T)
            counts['reattach_subset']+=1
            if f<min(d):
                require(all(H[u][a]==d[i] for i,u in enumerate(B) for a in A))
                require(Q[1:]==[[d[i]]+[H[u][v] for v in B] for i,u in enumerate(B)])
                counts['strict_clade_inverse']+=1
    return dict(counts)

if __name__=='__main__':
    print(dumps(dict(flags=check_flags(),F4=gf4(),geodesic_splits=check_splits()),indent=2))
