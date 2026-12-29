"""Compile and verify compact rational Euclidean witnesses to §§8–9.

Standard library only. For a listed table with times t and denominator h,
the unsquared distances are t/h. Use check.sparse_coordinates to stream
an exact Euclidean realization, adding missing zero columns if desired.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent));sys.dont_write_bytecode=True
from check import adjacent,edge,ck,check_coordinates,bitsquare,rank2,join
import json,argparse
from itertools import product,combinations
R=3;S=1
G=[(i,j) for i in range(R) for j in range(R) if j<S or j==S+i]
def cloud64(transpose):
    E=[(j,i) if transpose else (i,j) for i,j in G]
    # Points: long-axis label, short-axis label, two values. Zero value
    # always uses index zero. Nonzero values require the relevant face.
    points=[(a,b,x,y) for a,b in product(range(R),repeat=2)
            for x,y in product(range(4),repeat=2)
            if (x or not a) and (y or not b) and (not x or not y or (a,b) in E)]
    def near(a,b,x,y):
        return abs(x-y)!=2 if a==b else 2 not in (x,y)
    def d(p,q):
        a,b,x,y=p;i,j,u,v=q
        if not near(a,i,x,u):return 4
        if near(b,j,y,v):return 2
        return 3 if y*v==0 else 4
    table={(i,j):d(points[i],points[j]) for i,j in combinations(range(len(points)),2)}
    loops=[]
    for i in range(R):
        loops.append([points.index((i if x else 0,0,x,0)) for x in (0,1,2,3,0)])
    for i in range(R):
        loops.append([points.index((0,i if y else 0,0,y)) for y in (0,1,2,3,0)])
    return len(points),table,loops,E,points

def combine(paths):
    return join([a if sg==1 else a[::-1] for a,sg in paths])

def distinct():
    n=1;seq=[];edges=set();labels=[]
    def new():
        nonlocal n
        v=n;n+=1
        return v
    def insert(i,j,common=None):
        e=edge(i,j);ck(e not in edges)
        if common is not None:
            ad=adjacent(n,edges);ck(ad[i]&ad[j]==set(common),i,j,common)
        edges.add(e);seq.append(e)
    def base_loop():
        loop=[0,new(),new(),new(),0]
        for x,y in zip(loop,loop[1:]):insert(x,y)
        return loop
    c=[base_loop() for i in range(R)]
    v=[base_loop() for i in range(R)]
    u=[combine([(c[i],1),(v[i],-1)]) for i in range(R)]
    def prepare(words):
        fr=new();to=new();via=[new() for w in [None]+words]
        f={fr:0,to:0,**{z:0 for z in via}};paths=[]
        for i,word in enumerate([[0]]+words):
            for end,values in ((fr,word),(to,[0])):
                val=list(values);val.extend([0]*max(0,4-len(val)))
                path=[end]
                for q in val[1:-1]:
                    x=new();path.append(x);f[x]=q
                path.append(via[i]);paths.append(path)
        sub=set(edge(x,y) for path in paths for x,y in zip(path,path[1:]))
        ad=adjacent(n,sub)
        for p in sorted(f):
            insert(p,f[p])
            for q in sorted({f[j] for j in ad[p]}-{f[p]}):
                ck(edge(f[p],q) in edges);insert(p,q)
        for i,j in sorted(sub):
            ck(edge(f[i],j) in edges and edge(i,f[j]) in edges)
            insert(i,j)
        a,b=new(),new();vtop=[new() for x in via]
        top={fr:a,to:b,**dict(zip(via,vtop))}
        for h in top:insert(h,top[h],[])
        for path in paths:
            l=top[path[0]];r=top[path[-1]]
            for x,y in zip(path[:-2],path[1:-1]):insert(l,y,[x])
            insert(r,path[-2],[path[-1]])
            insert(l,r,[path[-2]])
        return edge(a,b),vtop
    main=prepare([combine([(u[i],1),(v[j],1),(u[i],-1),(v[j],-1)]) for i,j in G])
    du=prepare(u);dv=prepare(v)
    z=new()
    # Common micro-edges in [0,1); critical events at 2,4,5 and
    # completion after 7. The integer key divided by den is the time.
    den=n*n;prior=len(seq)
    A={e:k for k,e in enumerate(seq)}
    for a,b in (main,dv,du):
        insert(*a,common=b)
    for (a,b),t in zip((main,dv,du),(2,4,5)):A[a]=t*den
    rootends=[k for k in range(n-1) if k!=main[0][0]]+[main[0][0]]
    for k,j in enumerate(rootends):A[j,z]=7*den+k
    for k,e in enumerate(sorted(set(combinations(range(n),2))-set(A))):A[e]=8*den+k
    B=A.copy();B[du[0]],B[dv[0]]=A[dv[0]],A[du[0]]
    ck(len(set(A.values()))==len(A)==n*(n-1)//2)
    ck(max(abs(A[e]-B[e]) for e in A)==den)
    return n,A,B,den,u+v,prior,(main[0],dv[0],du[0])

def normalizer(vectors):
    rows={}
    def reduce(x):
        while x:
            i=x.bit_length()-1
            if i not in rows:
                break
            x^=rows[i]
        return x
    for r in vectors:
        w=reduce(r)
        if w:rows[w.bit_length()-1]=w
    def mod(x):
        v=x
        for i in sorted(rows,reverse=True):
            if v>>i&1:v^=rows[i]
        return v
    return rows,mod

def cup_audit(n,table,when,loops,expected,mode,isolated=0):
    E=sorted(e for e,t in table.items() if t<=when)
    a=adjacent(n,E);index={e:i for i,e in enumerate(E)}
    paths={0};order=[0];tree=[]
    for i in order:
        for j in sorted(a[i]):
            if j in paths:continue
            paths.add(j);order.append(j);tree.append(edge(i,j))
    ck(len(paths)==n-isolated)
    tris=[(i,j,k) for i,j in E for k in sorted(a[i]&a[j]) if k>j]
    ti={t:u for u,t in enumerate(tris)}
    tetra=[(i,j,k,l) for i,j,k in tris for l in sorted(a[i]&a[j]&a[k]) if l>k]
    d2=[sum(1<<ti[e] for e in combinations(t,3)) for t in tetra]
    d1=[0]*len(E);eqs=[]
    for k,t in enumerate(tris):
        y=0
        for e in combinations(t,2):
            i=index[e];y^=1<<i;d1[i]^=1<<k
        eqs.append(y)
    rows,mod=normalizer(d1)
    b2=len(tris)-len(rows)-rank2(d2)
    b1=len(E)-len(tree)-len(rows)
    clauses,_=normalizer(eqs+[1<<index[e] for e in tree])
    free=[i for i in range(len(E)) if i not in clauses]
    ck(len(free)==b1 and b1<=2*R)
    basis=[]
    for k in free:
        y=1<<k
        for i in sorted(clauses):
            if (clauses[i]&y).bit_count()%2:y|=1<<i
        basis.append(y)
    marks=[]
    for loop in loops:
        w=0
        for i,j in zip(loop,loop[1:]):w^=1<<index[edge(i,j)]
        marks.append(w)
    reps={}
    for s in range(1<<len(basis)):
        h=0
        for i,w in enumerate(basis):
            if s>>i&1:h^=w
        code=sum(((w&h).bit_count()&1)<<i for i,w in enumerate(marks))
        reps[code]=h
    ck(len(reps)==1<<b1)
    wanted={'all':range(2*R),'U':range(R),'V':range(R,2*R),'none':[]}[mode]
    ck({i for i in range(2*R) if 1<<i in reps}==set(wanted))
    prods=[];exists=set()
    for i,j in product(wanted,repeat=2):
        x=reps[1<<i];y=reps[1<<j]
        p=0
        for h,(u,v,w) in enumerate(tris):
            if x>>index[u,v]&1 and y>>index[v,w]&1:p^=1<<h
        ck(all((p&b).bit_count()%2==0 for b in d2))
        p=mod(p);prods.append(p)
        if p:exists.add((i,j))
    expected_terms={(i,R+j) for i,j in expected} if mode=='all' else set()
    ck(exists==expected_terms|{(j,i) for i,j in expected_terms})
    ck(rank2(prods)==len(expected_terms))
    ck(b2==len(expected))
    return dict(vertices=n,edges=len(E),triangles=len(tris),tetrahedra=len(tetra),
                H1=b1,H2=b2,nonzero_products=len(exists),product_span=rank2(prods))

def aa_counts(edges,p,h):
    # Sum the product of nullspace sizes at right vertices
    # over the left vectors of length h.
    P=list(product(range(p),repeat=h))
    dot0={x:{i for i,y in enumerate(P) if sum(a*b for a,b in zip(x,y))%p==0}
          for x in P}
    total=0
    for row in product(P,repeat=R):
        cnt=1
        for j in range(R):
            avail=set(range(len(P)))
            for i,l in edges:
                if l==j:avail.intersection_update(dot0[row[i]])
            cnt*=len(avail)
        total+=cnt
    return total
def report():
    n,A,L,E,points=cloud64(False);_,B,M,J,pts=cloud64(True)
    ck(sorted(A.values())==sorted(B.values()))
    trans={i:pts.index((b,a,y,x)) for i,(a,b,x,y) in enumerate(points)}
    ck(max(abs(v-B[edge(trans[i],trans[j])]) for (i,j),v in A.items())==1)
    ck(n==64 and (1012**100>3*1000**100))
    ck(1414**2<2*1000**2 and 1733**2>3*1000**2)
    ck((1000+2*1414)*1000>1012*(2000+1733))
    checks=[cup_audit(n,X,t,Y,W if t==2 else [],'all' if t==2 else 'U')
             for X,Y,W in ((A,L,E),(B,M,J)) for t in (2,3)]
    counts={}
    for p,h in ((2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(5,1)):
        a=aa_counts(E,p,h);ck(a==aa_counts(J,p,h))
        counts[f'F{p}^{h}']=a
    small=dict(n=n,weights=[sum(x==j for x in A.values()) for j in (2,3,4)],
             cohomology=checks,dot_product_counts=counts)
    small['coordinate_columns']=[check_coordinates(n,{e:v+8*n*4 for e,v in X.items()},1)
                                for X in (A,B)]
    n,A,B,den,L,m,keys=distinct()
    aud=[cup_audit(n,X,t*den,L,G,stage,1) for X,stages in ((A,['all','U','none']),
        (B,['all','V','none'])) for t,stage in zip((2,4,5),stages)]
    rich=dict(n=n,denominator=den,preparation_edges=m,critical_edges=keys,
              distances=len(A),cohomology=aud)
    rich['coordinate_columns']=[check_coordinates(n,{e:v+8*n*9*den for e,v in X.items()},den)
                                for X in (A,B)]
    return dict(small=small,distinct=rich)

def save_table(path,distinct_case=False):
    if distinct_case:
        n,A,B,den,_,_,_=distinct();R0=8*n*9
    else:
        n,A,*_=cloud64(False);_,B,*_=cloud64(True);den=1;R0=8*n*4
    vals=[R0*den+A[e] for e in combinations(range(n),2)]
    swaps={str(i):R0*den+B[e] for i,e in enumerate(combinations(range(n),2)) if A[e]!=B[e]}
    data=dict(points=n,denominator=den,common_offset=R0,
              convention="Upper strict triangle ordered i then j, i<j. Point indices and array offsets start at zero. Divide each numerator by denominator. To obtain B start from A and overwrite the listed numerators.",
              A_numerators=vals,B_overwrite=swaps)
    path.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    results=json.loads(json.dumps(report()))
    reportfile=Path(__file__).with_suffix('.json')
    if args.write:
        reportfile.write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
        save_table(reportfile.parent/'cloud64.json')
        save_table(reportfile.parent/'distinct.json',True)
    else:ck(results==json.loads(reportfile.read_text(encoding='utf8')))
    for name in ('cloud64','distinct'):
        if name=='distinct':n,A,B,den,*_=distinct()
        else:
            n,A,*_=cloud64(False);_,B,*_=cloud64(True);den=1
        data=json.loads((reportfile.parent/(name+'.json')).read_text(encoding='utf8'))
        ck(len(data['A_numerators'])==n*(n-1)//2 and data['points']==n)
        for i,e in enumerate(combinations(range(n),2)):
            a=data['A_numerators'][i]
            b=data['B_overwrite'].get(str(i),a)
            ck(a-data['common_offset']*den==A[e] and b-data['common_offset']*den==B[e])
    print(json.dumps(results,indent=2))
