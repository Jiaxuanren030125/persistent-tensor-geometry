"""Finite controls for projection-referee.md, independent of the analytic proof.
Only the Python standard library is used. Run with --verify to compare with the JSON file.
The state search is over all finite zigzags on the elementary 4 x 4 grid.
"""
from collections import deque
from itertools import product,combinations_with_replacement,permutations
from pathlib import Path
import json,sys,math

A=(0,2,3,1)
B=(1,0,3,2)
LOW=((0,2),(1,1),(2,0))
PEAK=((1,3),(3,1),(2,2))
ANCHORS=LOW+PEAK
MESH=tuple(product(range(4),repeat=2))
def leq(p,q):
    return p[0]<=q[0] and p[1]<=q[1]
def cmp(p,q):
    return leq(p,q) or leq(q,p)

class DSU:
    def __init__(self,n):
        self.par=list(range(n))
    def find(self,x):
        while x!=self.par[x]:
            self.par[x]=self.par[self.par[x]]
            x=self.par[x]
        return x
    def union(self,a,b):
        x,y=self.find(a),self.find(b)
        if x!=y:self.par[y]=x

def components(T,p,L=1):
    n=len(T);d=DSU(3*n)
    present=lambda v: leq((v[0]*L,v[1]*L),p)
    vtx=[n*i+j for i,v in enumerate(LOW) if present(v) for j in range(n)]
    for i,e in enumerate(PEAK):
        if not present(e):continue
        for j in range(n):
            a=i*n+j;b=((i+1)%3)*n+(T[j] if i==2 else j)
            assert a in vtx and b in vtx
            d.union(a,b)
    idx={};out={}
    for x in vtx:out[x]=idx.setdefault(d.find(x),len(idx))
    return out

def size(c):
    return len(set(c.values()))
def arrow(u,v):
    a=[None]*size(u)
    for w,j in u.items():
        assert w in v
        if a[j] is None:a[j]=v[w]
        assert a[j]==v[w]
    return tuple(a)

def advance(state,nu,nv,h,direct):
    """Each current component carries an equivalence class and a bit, reachability from layer 0."""
    d=DSU(nu+nv)
    for j,(k,_) in enumerate(state):d.union(j,k)
    for i,j in enumerate(h):
        if direct:d.union(i,nu+j)
        else:d.union(j,nu+i)
    flags={d.find(i) for i,(_,f) in enumerate(state) if f}
    labels={};out=[]
    for j in range(nv):
        x=d.find(nu+j)
        out.append((labels.setdefault(x,j),int(x in flags)))
    return tuple(out)

def full(s):
    return sum(1 for i,(j,b) in enumerate(s) if i==j and b)
def zigzag():
    mods=[[components(T,p) for p in MESH] for T in (A,B)]
    roads=[[] for p in MESH]
    for i,p in enumerate(MESH):
        for j,q in enumerate(MESH):
            if cmp(p,q):
                direct=leq(p,q)
                edge=[arrow(m[i],m[j]) if direct else arrow(m[j],m[i]) for m in mods]
                roads[i].append((j,direct,edge))
    todo=deque();seen=set();count=0;best=0
    for i in range(len(MESH)):
        init=tuple(tuple((j,1) for j in range(size(m[i]))) for m in mods)
        assert full(init[0])==full(init[1])
        todo.append((i,init,1));seen.add((i,init))
    while todo:
        i,s,depth=todo.popleft();best=max(best,depth)
        for j,direct,maps in roads[i]:
            count+=1
            nxt=tuple(advance(cur,size(m[i]),size(m[j]),f,direct) for cur,m,f in zip(s,mods,maps))
            assert full(nxt[0])==full(nxt[1]),(i,j,nxt,depth)
            if (j,nxt) not in seen:
                seen.add((j,nxt));todo.append((j,nxt,depth+1))
    return dict(grades=len(MESH),reachable_states=len(seen),edges=count,maximum_shortest_length=best,
                all_finite_zigzags_same_full_rank=True)

def rank(rows,p):
    piv={}
    for row in rows:
        x=row[:]
        for j in range(len(x)):
            v=x[j]%p
            if not v:continue
            if j not in piv:
                piv[j]=[(w*pow(v,-1,p))%p for w in x];break
            x=[(a-v*b)%p for a,b in zip(x,piv[j])]
    return len(piv)

def dmatrix(T,r,prime,p=(0,0),L=100):
    # Assemble equations directly from H_0 at all six anchors, without using the permutation formula.
    C=[components(T,(p[0]+v[0]*L,p[1]+v[1]*L),L) for v in ANCHORS]
    n=[size(c) for c in C]
    col=lambda i,s,t:(r*sum(n[:i])+s*n[i]+t)
    N=r*sum(n[:3]);M=[]
    for i in range(3):
        j=(i+1)%3;fi=arrow(C[i],C[3+i]);fj=arrow(C[j],C[3+i])
        for s in range(r):
            rows=[[0]*N for _ in range(n[i+3])]
            for t,w in enumerate(fi):rows[w][col(i,s,t)]+=1
            for t,w in enumerate(fj):rows[w][col(j,(s+(i==2))%r,t)]-=1
            M.extend(rows)
    U=[[0]*N for _ in range(n[0])]
    for t in range(n[0]):
        U[t][col(0,1,t)]=1
        U[t][col(0,0,t)]=-1
    return rank(M+U,prime)-rank(M,prime)

def makeperm(s,N):
    n=2*N;T=list(range(n))
    for j in range(N//(s-1)):
        for k in range(s):T[j*s+k]=j*s+(k+1)%s
    return tuple(T)

def powers():
    out={}
    for p in (2,3,5,7):
        pairs=[[dmatrix(t,r,p) for r in (3,2)] for t in [A,B]]
        assert pairs==[[2,0],[0,2]]
        assert all(dmatrix(t,r,p,h)==0 for t in [A,B] for h in [(-1,1),(1,-1),(-1,0),(-1,-1)] for r in (3,2))
        big=[[dmatrix(makeperm(s,4),r,p) for r in (2,3,5)] for s in (2,3,5)]
        assert big==[[4,0,0],[0,4,0],[0,0,4]]
        out[str(p)]=dict(basic=pairs,three_colors=big)
    return out

def trace():
    # Integer heights; interior endpoints on refined edge vertices by inserting every passed integer.
    intervals=[(l,r,u,v) for l in range(3) for r in range(l+1,4)
               for u in range(2 if l==0 else 1) for v in range(2 if r==3 else 1)]
    def inc(i,j):
        l,r,u,v=i;a,b,f,g=j
        return (l>a or (l==a and u<=f)) and (r<b or (r==b and v<=g))
    tests=0;words=0
    for n in range(6):
        for word in product(range(4),repeat=n):
            w=[0]+list(word)+[3]
            refined=[0]
            for a,b in zip(w,w[1:]):
                if a==b:refined.append(a)
                else:refined.extend(range(a+(1 if b>a else -1),b+(1 if b>a else -1),1 if b>a else -1))
            x=[2*refined[0]]
            for a,b in zip(refined,refined[1:]):x.extend((a+b,2*b))
            def comp(i):
                l,r,u,v=i
                good=[2*l<y<2*r or (u and y==2*l) or (v and y==2*r) for y in x]
                out=[];j=0
                while j<len(x):
                    if not good[j]:j+=1;continue
                    a=j
                    while j+1<len(x) and good[j+1]:j+=1
                    b=j
                    out.append((a,b,int(x[min(b+1,len(x)-1)]==2*r)-int(x[max(0,a-1)]==2*r)))
                    j+=1
                return out
            table={i:comp(i) for i in intervals};words+=1
            for i,c in table.items():
                assert sum(z for a,b,z in c)==1
                for j,d in table.items():
                    if inc(j,i):
                        for a,b,z in c:
                            assert sum(y for s,t,y in d if a<=s<=t<=b)==z
                            tests+=1
    return dict(words=words,intervals=len(intervals),refinement_identities=tests)

def planar():
    pts=list(product(range(3),repeat=2))
    delta=lambda a,b:max(abs(a[0]-b[0]),abs(a[1]-b[1]))
    def cost(S,T):
        return min(max(delta(a,b) for a,b in zip(S,V)) for V in permutations(T))
    def hall(S,T):
        n=len(S)
        for d in range(3):
            if all(sum(any((mask>>i)&1 and delta(S[i],b)<=d for i in range(n)) for b in T)>=mask.bit_count()
                   for mask in range(1,2**n)):
                return d
    tests=0
    sets=list(combinations_with_replacement(pts,3))
    for i,S in enumerate(sets):
        for T in sets[i:]:
            assert cost(S,T)==hall(S,T)
            tests+=1
    return dict(points=9,multisets=len(sets),comparisons=tests)

def finite():
    # Universal finite-metric construction; all positive integral distances <=4 on four labels.
    n=4;edges=[(i,j) for i in range(n) for j in range(i+1,n)];tests=0;pairs=0
    for vals in product(range(1,5),repeat=len(edges)):
        d=[[0]*n for _ in range(n)]
        for (i,j),v in zip(edges,vals):d[i][j]=d[j][i]=v
        if any(d[i][j]>d[i][k]+d[k][j] for i in range(n) for j in range(n) for k in range(n)):continue
        m=max(vals);h=[[3*m*i+x for x in row] for i,row in enumerate(d)]
        colors=lambda x:([row[x] for row in h],sorted(t for row in h for j,t in enumerate(row) if j!=x))
        for i,j in edges:
            ca,cb=colors(i),colors(j)
            v=[max(abs(a-b) for a,b in zip(A,B)) for A,B in zip(ca,cb)]
            assert v[0]==d[i][j] and v[1]<=d[i][j]
            assert sorted(sum(ca,[]))==sorted(sum(cb,[]))
            pairs+=1
        tests+=1
    return dict(metric_spaces=tests,pairs=pairs)

def cyclic(perm,x):
    return [x[perm.index(j)] for j in range(len(x))]

def direct_cycle(lengths):
    out=[]
    for l in lengths:
        off=len(out);out.extend([off+(i+1)%l for i in range(l)])
    return tuple(out)

def basis(n):
    for i in range(n):
        yield [int(i==j) for j in range(n)]

def integral():
    t=direct_cycle((3,))
    u=direct_cycle((6,9))
    inc=lambda v:[-x for x in v]*2+v*3
    pr=lambda v:[sum(v[j::3]) for j in range(3)]
    for v in basis(3):
        assert pr(inc(v))==v and cyclic(u,inc(v))==inc(cyclic(t,v))
        assert sum(v)==sum(inc(v))
    for v in basis(15):
        assert pr(cyclic(u,v))==cyclic(t,pr(v)) and sum(v)==sum(pr(v))
    P=direct_cycle((1,3));Q=direct_cycle((2,2));R=direct_cycle((1,2,2,6,9))
    def fixed(perm,r):
        def act(i):
            for j in range(r):i=perm[i]
            return i
        return sum(act(i)==i for i in range(len(perm)))
    exact3=[fixed(v,3)-fixed(v,1) for v in [P,Q,R]]
    assert exact3==[3,0,0]
    return dict(transfer_inclusion_columns=3,projection_columns=15,full_cycle_lengths=[1,3,2,2,6,9],exact_period_3=exact3,
                integral_retraction=True,equivariant=True,augmentation_preserved=True)

def colors():
    # Verify the exact-period indicator at every degree by finite cycle transport.
    reports={}
    for p in (2,3,5,7):
        reports[str(p)]={}
        for tag,lengths in [('P',(1,3)),('Q',(2,2)),('R',(1,2,2,6,9))]:
            perm=direct_cycle(lengths)
            image=[]
            for r in (2,3,6):
                val=dmatrix(perm,r,p)
                want=sum(math.gcd(l,r)-1 for l in lengths)
                assert val==want,(tag,p,r,val,want)
                image.append(val)
            reports[str(p)][tag]=image
    return reports


def prefix(pi):
    n=len(pi)
    return tuple(sum(1 for x in pi[:i] if x<j) for i in range(1,n) for j in range(1,n))
def reduced(pi):
    p=list(pi);sw=[]
    while True:
        k=next((k for k in range(len(pi)-1) if p[k]>p[k+1]),None)
        if k is None:return list(reversed(sw))
        sw.append(k);p[k],p[k+1]=p[k+1],p[k]
def subwords(pi):
    words={tuple(range(len(pi)))}
    for k in reduced(pi):
        words|={x[:k]+(x[k+1],x[k])+x[k+2:] for x in words}
    return words
def bruhat():
    compared=0;lifts=0
    for n in range(1,6):
        perms=list(permutations(range(n)));pre={x:prefix(x) for x in perms}
        for w,c in pre.items():
            tests={x for x in perms if all(r<=s for r,s in zip(c,pre[x]))}
            assert tests==subwords(w)
            compared+=len(perms)
        # Test the reverse transport lift with each original occurrence duplicated.
        if n in (2,4):
            trans={w:tuple(sum(w[t]//2==j for t in (i*2,i*2+1)) for i in range(n//2) for j in range(n//2)) for w in perms}
            for key in set(trans.values()):
                w=next(x for x in perms if trans[x]==key and all(x[2*i]>x[2*i+1] and x.index(2*i)>x.index(2*i+1) for i in range(n//2)))
                for s in perms:
                    coarse=lambda z:[sum(z[t]//2<j for t in range(i*2)) for i in range(1,n//2) for j in range(1,n//2)]
                    if all(u<=v for u,v in zip(coarse(w),coarse(s))):
                        assert all(u<=v for u,v in zip(pre[w],pre[s]));lifts+=1
    return dict(permutation_pairs=compared,reverse_block_lifts=lifts)
def arithmetic():
    parts=[(5,11,6),(10,11,1),(15,6,1)];left=parts;right=parts[1:]+parts[:1]
    assert len(set(map(sum,parts)))==1 and len(set(map(len,parts)))==1
    def elementary(bands,p):
        out={}
        for i,part in enumerate(bands):
            for d in part:
                r=1
                while p and d%p==0:r*=p;d//=p
                for j in range(1,d+1):
                    if d%j==0:out.setdefault((j,r),[]).append(i)
        return out
    data={}
    for p in (0,2,3,5,11):
        x=elementary(left,p);y=elementary(right,p)
        assert x.keys()==y.keys()
        cost=max(abs(a-b) for c in x for a,b in zip(x[c],y[c]))
        assert cost==1
        data[str(p)]=cost
    perms=list(permutations(range(3)))
    groups=[left[i][0] for i in range(3)]
    targ=[right[i][0] for i in range(3)]
    maxcost=lambda t:max(abs(i-j) for i,j in enumerate(t))
    forced=[]
    for p in (2,3):
        ps=[w for w in perms if maxcost(w)<=1 and all(groups[i]%p==0 if targ[j]%p==0 else groups[i]%p!=0 for i,j in enumerate(w))]
        assert len(ps)==1;forced.extend(ps)
    candidates=[w for w in perms if all(all(a<=b for a,b in zip(prefix(w),prefix(y))) for y in forced)]
    assert min(map(maxcost,candidates))==2
    return dict(local_by_characteristic=data,cyclotomic_5_forced=[list(x) for x in forced],least_dominating_radius=2,
                first_template_D3=[sum(math.gcd(a,3)-1 for a in t) for t in parts])


def main():
    result={f.__name__:f() for f in (trace,zigzag,powers,finite,planar,integral,colors,bruhat,arithmetic)}
    raw=json.dumps(result,indent=2,sort_keys=True)+chr(10)
    out=Path(__file__).with_suffix('.json')
    if '--verify' in sys.argv:
        if json.loads(out.read_text())!=result:raise ValueError('report mismatch')
    else: out.write_text(raw)
    print(raw)
if __name__=='__main__':main()
