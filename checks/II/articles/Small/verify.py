"""Local lattice checks for the two-dimensional constructions in Small.tex.
Pure Python 3. No mathematical software, randomness or external files needed.
The sparse lattice rectangle is built from the actual path intervals, not
from the expected interleaving equation count.
"""
from collections import defaultdict
from itertools import product
from math import ceil
import json

def add(p, x, y=None):
    return p[0] + x, p[1] + (x if y is None else y)
def tr(p):
    return p[1], p[0]
def join(p,q):
    return max(p[0],q[0]),max(p[1],q[1])
def le(p,q):
    return p[0]<=q[0] and p[1]<=q[1]
def rect(p,q):
    return product(range(p[0],q[0]+1),range(p[1],q[1]+1))
def simple(d):
    return {k:v for k,v in d.items() if v}
def ids(b):
    return {(x,x):1 for x in b}
def mm(L,R):
    T=defaultdict(int)
    for (i,j),v in L.items():
        for (s,t),w in R.items():
            if j==s:T[i,t]+=v*w
    return simple(T)
def plus(L,R):
    T=defaultdict(int,L)
    for a,v in R.items():T[a]+=v
    return simple(T)
def mod(L,p):
    return simple({k:v%p for k,v in L.items()})
def rank(L,p):
    """Rank by a nonzero 2-minor, since dimensions are at most two."""
    if not L:return 0
    rows=list({i for i,j in L});cols=list({j for i,j in L})
    assert max(len(rows),len(cols))<=2
    if len(rows)<2 or len(cols)<2:return 1
    u,v=rows;a,b=cols
    f=lambda x,y:L.get((x,y),0)
    return 1+int((f(u,a)*f(v,b)-f(v,a)*f(u,b))%p!=0)

class PathDiagram:
    def __init__(self):
        self.wires=defaultdict(list)
        self.points=defaultdict(set)
        self.ends={}
        self.probes=[]
        self.project={};self.lift={};self.dim={}
    def corner(self,name,l,t=None,buff=0,extra=False):
        self.wires[name].append((l,t,buff,extra))
        if t is not None:self.probes.append((name,add(l,2 if buff else 0)))
    def build(self):
        for name,L in self.wires.items():
            L.sort(key=lambda z:z[0][0])
            low=[x[0] for x in L]
            assert all(a[0]<b[0] and a[1]>b[1] for a,b in zip(low,low[1:])),(name,L)
            high=[l for _,l,_,_ in L if l is not None]
            buffered=[add(l,b) for l,_,b,_ in L]
            high+=buffered
            for a,b in zip(buffered,buffered[1:]):
                q=join(a,b)
                if name=='H0' and q[0]>0 and q[1]==0:q=add(q,0,1)
                if name=='V0' and q[1]>0 and q[0]==0:q=add(q,1,0)
                high.append(q)
            high+=[add(l,3) for l,_,_,ex in L if ex]
            self.ends[name]=(low,high)
            for l in low:
                for u in high:
                    if le(l,u):
                        for p in rect(l,u):self.points[p].add(name)
        for p,S in self.points.items():
            self.project[p]=self.lift[p]=ids(S)
            self.dim[p]=len(S)
        for name,p in self.probes:assert self.points[p]=={name},(name,p,self.points[p])
    def boundary(self,p,project,lift):
        assert {r for _,r in project}.issubset(self.points[p])
        assert {r for r,_ in lift}.issubset(self.points[p])
        assert mm(project,lift)==ids({i for i,_ in project}),(p,project,lift)
        self.project[p]=simple(project);self.lift[p]=simple(lift)
        self.dim[p]=len({i for i,_ in project})
    def arrow(self,p,q):
        if p not in self.points or q not in self.points:return {}
        return mm(self.project[q],self.lift[p])
    def audit(self,bound):
        assert max(self.dim.values())<=2
        nonzero_covers=0
        for p in self.points:
            q=add(p,1,1)
            if q in self.points:
                a,b=add(p,1,0),add(p,0,1)
                h=mm(self.arrow(a,q),self.arrow(p,a))
                v=mm(self.arrow(b,q),self.arrow(p,b))
                assert h==v==self.arrow(p,q),(p,h,v,self.arrow(p,q))
            for q in (add(p,1,0),add(p,0,1)):
                if self.arrow(p,q):nonzero_covers+=1
            assert not self.arrow(p,add(p,bound))
        return nonzero_covers
    def twosteps(self):
        return {p for p in self.points if self.arrow(p,add(p,2))}
    def ranks(self,p):
        """All nonzero comparable-pair ranks. Generate candidates per wire."""
        out={}
        for w,(low,high) in self.ends.items():
            for a in low:
                for b in high:
                    if not le(a,b):continue
                    for z in rect(a,b):
                        for t in rect(z,b):
                            out[z,t]=rank(self.arrow(z,t),p)
        return out

def thin(c, n=2):
    """Three diagrams, one interface, two splits, two equalities, two scale boxes."""
    A,B,D=PathDiagram(),PathDiagram(),PathDiagram()
    scale=[]
    for i,j in product(range(-n,n+1),repeat=2):
        if i+j==0:continue
        positive=i+j>0
        p=200*i-20*j,200*j-20*i
        side=A if positive else B
        split=(i,j) in {(0,2),(0,-2)}
        if split:
            labels=[('H%dL'%j,add(p,-8,0)),('H%dR'%j,add(p,0,-8)),('V%d'%i,add(p,-1,-1))]
        else:
            suffix=('L' if i<0 else 'R') if abs(j)==2 else ''
            labels=[('H%d%s'%(j,suffix),add(p,-8,-1)),('V%d'%i,add(p,-1,-8))]
        for label,l in labels:
            idx=i if label.startswith('V') else j
            if idx*(i+j)<0:label+='opposite'
            special= (i,j) in {(2,1),(-2,-1)} and label.startswith('V')
            if special:scale.append((positive,l))
            for di in [side,D]:di.corner(label,l,p,extra=special)
    P=(0,0)
    for z,name in [((-100,0),'H0'),((0,-100),'V0')]:
        D.corner(name,z);A.corner(name,P);B.corner(name,z)
        # p is an extra upper point of the negative interval
        B.wires[name][-1]=(z,add(P,1),0,False)
    for di in [A,B,D]:di.build()
    for i,j in [(2,2),(-1,-1)]:
        p=200*i-20*j,200*j-20*i
        h='H%d%s'%(j,'R' if i>0 else '')
        for di in [D,A if i>0 else B]:
            di.boundary(p,{(0,h):1,(0,'V%d'%i):1},{(h,0):1})
    for j in [2,-2]:
        p=-20*j,200*j
        l,r,v='H%dL'%j,'H%dR'%j,'V0'
        if j>0:
            A.boundary(p,{(0,l):1,(1,r):1,(0,v):1,(1,v):1},{(l,0):1,(r,1):1})
        else:
            D.boundary(p,{(0,l):1,(1,l):c,(0,r):1,(1,v):1},{(r,0):1,(v,1):1})
        (D if j>0 else B).boundary(p,{(0,l):1,(0,r):1,(0,v):1},{(v,0):1})
    for q in rect(P,add(P,1)):
        A.boundary(q,{(0,'H0'):1},{('H0',0):1,('V0',0):1})
        B.boundary(q,{(0,'H0'):1,(0,'V0'):-1},{('H0',0):1})
    a,b=[l for _,l in sorted(scale,reverse=True)]
    aa=set(rect(a,add(a,1)));bb=set(rect(b,add(b,1)))
    assert A.twosteps()==aa and B.twosteps()==bb and D.twosteps()==aa|bb
    assert not D.points.get(add(a,-1))
    assert max([A.dim.get(add(t,1),0)+B.dim.get(add(t,-1),0)
                for t in {add(q,-1) for q in A.points}|{add(q,1) for q in B.points}])<=2
    return A,B,D,a,b

def transformation(X,Y,scalars):
    return {p:mm(Y.project.get(p,{}),mm({(i,i):scalars.get(i,1) for i in W},X.lift[p])) for p,W in X.points.items()}

def natural(X,Y,F,shift):
    n=0
    for p in X.points:
        for q in add(p,1,0),add(p,0,1):
            A=mm(Y.arrow(add(p,shift),add(q,shift)),F.get(p,{}))
            B=mm(F.get(q,{}),X.arrow(p,q))
            if A!=B:return False,(p,q,A,B)
            n+=1
    return True,n

def verify_thin():
    results={}
    for c in (0,1,-1,3):
        A,B,D,a,b=thin(c)
        counts=[X.audit(4) for X in [A,B,D]]
        # All checks over the integers. They imply the corresponding
        # commutativities over any field, including when some values vanish.
        F=transformation(A,D,{'V0':2})
        G=transformation(D,B,{'H0':2,'H-2L':1+c})
        R={p:D.arrow(p,add(p,2)) for p in A.twosteps()}
        T={p:D.arrow(p,add(p,2)) for p in B.twosteps()}
        checks=[]
        for X,Y,Z,d in [(A,D,F,0),(D,B,G,0),(D,A,R,2),(B,D,T,2)]:
            ok,n=natural(X,Y,Z,d)
            assert ok,n
            checks.append(n)
        for p in A.points:
            assert mm(G.get(p,{}),F[p])=={}
            assert mm(R.get(p,{}),F[p])==A.arrow(p,add(p,2))
        for p in B.points:
            assert mm(G.get(add(p,2),{}),T.get(p,{}))==B.arrow(p,add(p,2))
            assert mm(R.get(add(p,2),{}),T.get(p,{}))=={}
        for p in D.points:
            L=mm(F.get(add(p,2),{}),R.get(p,{}))
            H=mm(T.get(p,{}),G.get(p,{}))
            assert plus(L,H)==D.arrow(p,add(p,2))
        # A one-unit perturbation of the west value affects exactly the
        # interface equation, leaving all naturality equations intact.
        wrong=transformation(D,B,{'H0':3,'H-2L':1+c})
        assert natural(D,B,wrong,0)[0]
        bad={p for p in A.points if mm(wrong.get(p,{}),F[p])}
        assert bad==set(rect((0,0),(1,1)))
        results[c]=dict(live=[len(X.points) for X in (A,B,D)],arrows=counts,naturality=checks,
                        scales=[a,b],failed_return_for_mutant=sorted(bad))
    return results
def arithmetic(q):
    """Exhaustive tests of the nonzero arithmetic of section 6."""
    F=range(q);star=range(1,q)
    if q in (4,8):
        plus=lambda a,b:a^b
        neg=lambda a:a
        red=7 if q==4 else 11
        def mul(a,b):
            result=0
            while b:
                if b&1:result^=a
                a<<=1;b>>=1
                if a>=q:a^=red
            return result
    else:
        plus=lambda a,b:(a+b)%q
        neg=lambda a:(q-a)%q
        mul=lambda a,b:a*b%q
    sub=lambda a,b:plus(a,neg(b))
    inv={a:next(b for b in star if mul(a,b)==1) for a in star}
    def shifted(x,y,z,w):
        return plus(x,y)==plus(z,w) and any(
            t not in (neg(x),neg(z),neg(plus(x,y))) for t in star)
    # Compute the actual relations of both split tests.
    direct=[r for r in product(star,repeat=4) if shifted(*r)]
    permuted=[(y,x,z,w) for x,y,z,w in direct]
    assert direct
    split=set()
    for a,b in product(direct,permuted):
        w=tuple(plus(x,y) for x,y in zip(a,b))
        if 0 not in w:split.add(w)
    truth={(x,y,z,w) for x,y,z,w in product(star,repeat=4) if plus(x,y)==plus(z,w)}
    assert split==truth
    W=defaultdict(set);J=set()
    for d,e,r in product(F,F,star):
        p,t,s=plus(r,d),plus(r,e),plus(plus(r,d),e)
        if 0 in (p,t,s):continue
        valid=(inv[p],inv[t],inv[r],inv[s]) in split
        assert valid==(mul(plus(p,t),mul(d,e))==0)
        if valid:
            W[d,e].add(r)
            if plus(p,t):J.add((d,e))
    for d,e in product(F,F):
        outcome=len(W[d,e])>=2 and any((d,a) in J and (a,u) in J and
                    (a,sub(d,u)) in J and W[u,e] for a,u in product(F,F))
        assert outcome==(not d or not e),(q,d,e)
    # Q after the two-case disjunction. Verify partial operation and gluing.
    def hua(u,v):
        assert u!=v
        return sub(u,inv[plus(inv[u],inv[sub(v,u)])])
    starts=[(u,v,hua(u,v)) for u,v in product(star,repeat=2) if u!=v]
    Q={}
    for x,y,z in product(star,repeat=3):
        success=any(all(l or r for l,r in product(
            (x==y,z==x),(x==u,y==v,z==w))) for u,v,w in starts)
        assert success==(mul(mul(x,x),inv[y])==z)
        if success:Q[x,y]=z
    sq=lambda x:0 if not x else Q[x,1]
    for x,y,z in product(star,repeat=3):
        outcome=(Q[x,inv[sq(y)]]==sq(z) and
                  sq(plus(x,y))==plus(plus(sq(x),sq(y)),plus(z,z)))
        assert outcome==(mul(x,y)==z)
    # Product of two differences, with all nonzero representations.
    for xp,xm,yp,ym,zp,zm in product(star,repeat=6):
        answer=mul(sub(xp,xm),sub(yp,ym))==sub(zp,zm)
        test=(plus(plus(mul(xp,yp),mul(xm,ym)),zm)==
              plus(plus(mul(xp,ym),mul(xm,yp)),zp))
        assert answer==test
    return dict(field=q,ordinary_sums=len(truth),two_input_OR=q*q,
              nonzero_product=(q-1)**3,difference_product=(q-1)**6)

def ranks_of_changing_tip():
    # For all possible incoming coordinate subsets, independently compare
    # actual ranks before and after varying the coefficient from -1 to 1.
    D=thin(0)[2]; changed=(40,-400)
    Ds=[thin(c)[2] for c in (1,-1)]
    incoming=0; seen=set()
    for p in D.points:
        if p==changed or not le(p,changed):continue
        projection=D.arrow(p,changed)
        if not projection:continue
        incoming+=1
        for q in (2,3,5,7):
            rr=rank(mod(projection,q),q);seen.add((q,rr))
            for x in Ds:assert rank(mod(x.arrow(p,changed),q),q)==rr
    assert all(rank in (1,2) for q,rank in seen)
    return dict(incoming_nonzero=incoming,field_rank_pairs=sorted(seen))

if __name__=='__main__':
    print(json.dumps(dict(thin=verify_thin(),changing_tip=ranks_of_changing_tip(),
                         arithmetic=[arithmetic(q) for q in [4,5,7,8,11]]),indent=2))
