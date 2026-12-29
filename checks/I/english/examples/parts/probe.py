"""Optional finite check for the three procedures of CupPartitions.tex.
Save each comment line beginning '%| ' with the first three characters removed.
Run that file with the PTG root as working directory and Python 3.10+.
Does not enumerate all Euclidean distances, homotopies or correspondences.
"""
from pathlib import Path
import sys,itertools as it,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path('checks').resolve()))
import partition_simplex as aw
def check(x,*detail):
    if not x:raise ValueError(*detail)
def product(d):
    f=aw.sphere_product(d,4-d)
    ny=6-d
    p=0
    t=ny+2
    L=aw.closure({u for u in f})
    L={u for u in L if all(x%ny==0 for x in u) or all(x<ny for x in u)}
    check((p,t) in aw.closure(f) and (t,) not in L)
    return f,L,p,t
def knot():
    f,L,p,t=product(2)
    patch=min(a for a in f if p in a and t not in a)
    while any(v!=p and (v,) in L for v in patch):
        a=next(v for v in patch if v!=p and (v,) in L)
        ext=max(max(s) for s in f)+1
        f.remove(patch)
        new={tuple(sorted((*s,ext))) for s in it.combinations(patch,4)}
        f|=new
        patch=next(s for s in new if a not in s)
    check(set().union(*L)&set(patch)=={p})
    old=set().union(*f)
    m={v:v for v in patch}
    x,y=patch[1:3];m[x]=y;m[y]=x
    m.update({v:max(old)+i+1 for i,v in enumerate(sorted(old-set(patch)))})
    f2=aw.relabel(f,m);L2=aw.relabel(L,m)
    check(aw.closure(f)&aw.closure(f2)==aw.closure({patch}))
    check(L&L2=={(p,)})
    return (f|f2)-{patch},L|L2,p,t
def homdim(restriction):
    return [aw.dim(aw.span(w)) for w in restriction]
def algebra(F):
    P=aw.Cohomology(F)
    aa=P.reps[2]
    columns=[]
    mask=(1<<len(P.reps[4]))-1
    for b in aa:
        w=0
        for c in aa:
            w=w*(mask+1)+P.decode(4,P.aw((2,2),(b,c)))
        columns.append(w)
    rank=aw.dim(aw.span(columns))
    return P,(aw.dim(P.cup[4,2]),aw.dim(P.part[2,2]),rank,aw.dim(P.part[1,3]))
def newcases():
    # First type identified at t=0. The endpoint p=1 on the common edge will
    # be a fresh vertex, so make the first type avoid it.
    F,first,last=aw.pair("separate_partitions_equal")
    # Choose a filler facet containing the eventual common vertex t.
    replacement=(0,*first[1:])
    check(replacement in F and first not in F)
    F=(F|{first})-{replacement};first=replacement
    L0={x:(x if x==0 else x+1) for x in set().union(*F)}
    pre=aw.relabel(F,L0)
    marked=[next(iter(aw.relabel({last},L0)))]
    fill=[next(iter(aw.relabel({first},L0)))]
    master=pre|set(marked+fill)
    p=1;t=0;U=set()
    for J,ann in [(product(1),'2f'),(product(2),'2m'),(product(2),'3f'),(knot(),'3m')]:
        f,L,r,s=J
        m={r:p,s:t}
        m.update({v:max(max(a) for a in master)+1+i for i,v in enumerate(sorted(set().union(*f)-{r,s}))})
        f=aw.relabel(f,m)
        L=aw.relabel(L,m)
        top=min(x for x in f if p in x and t in x)
        C=aw.closure(f)
        check(master&C==({(t,)} if not U else {(t,),(p,),tuple(sorted((p,t))) }))
        master|=C;pre|=C-{top}
        if ann.endswith('f'):fill.append(top)
        else:marked.append(top)
        U|=L
    check((p,) in U and (t,) not in U and U<=master)
    check(master-pre==set(marked+fill))
    state={};rows=[]
    for j in range(3):
        for z in (0,1,2,3):
            F=pre|set(marked[:j]+fill[:j])|({marked[j]} if z&1 else set())|({fill[j]} if z&2 else set())
            key=(1<<(2*j))-1+(z<<(2*j))
            if key not in state:
                P,vector=algebra(F)
                state[key]=P,vector
                rows.append(dict(key=key,f=P.count,betti=P.betti,ranks=list(vector)))
        basis=(1<<(2*j))-1
        a,b,c,d=[state[basis+u*(1<<(2*j))] for u in range(4)]
        check(a[0].betti[:4]==b[0].betti[:4]==c[0].betti[:4]==d[0].betti[:4])
        check(b[0].betti==c[0].betti)
        for u,v in [(b,a),(c,a),(d,b),(d,c)]:
            rr=u[0].restrict_to(v[0])
            check(homdim(rr)==v[0].betti)
            for ptn in aw.PARTS:
                check(aw.span(aw.apply(rr[sum(ptn)],x) for x in u[0].part[ptn])==v[0].part[ptn])
        check(tuple(i-k for i,k in zip(b[1],c[1]))==[(1,0,0,0),(0,1,2,-1),(0,0,2,0)][j],j,b[1],c[1])
    K=state[63][0]
    L=aw.Cohomology(U);check(homdim(K.restrict_to(L))==L.betti==[1,1,8,1,0])
    away=aw.Cohomology({f for f in U if p not in f})
    check(away.betti==[10,0,0,0,0],away.betti)
    deltop=aw.Cohomology({f for f in master if t not in f})
    check(deltop.betti[4]==0,deltop.betti)
    return dict(cohomology=rows,axis_betti=L.betti,axis_punctured_betti=away.betti,
                delete_t_betti=deltop.betti,n_cloud_vertices=len(master)+1)
def incomplete():
    # Face poset of the boundary of a 4-simplex with one singleton deleted.
    cells=sorted(aw.closure(set(it.combinations(range(5),4)))-{(0,)},key=lambda f:(len(f),f))
    subs=[{j for j,t in enumerate(cells) if set(s)<set(t)} for s in cells]
    K=set()
    def grow(path):
        K.add(path)
        for j in subs[path[-1]]:grow(path+(j,))
    for j in range(len(cells)):grow((j,))
    P=aw.Cohomology(K);check(P.betti==[1,0,0,0,0])
    return dict(f=P.count,betti=P.betti)
if __name__=='__main__':
    r=newcases();r['missing_singleton']=incomplete()
    data=json.dumps(r,indent=2)+'\n'
    path=Path(__file__).with_suffix('.json')
    if '--write' in sys.argv:path.write_text(data,encoding='utf8')
    elif path.exists():check(path.read_text(encoding='utf8')==data)
    print(data)
