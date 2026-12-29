"""Independent finite checks on the proposed modifications to the Small.tex constructions.

Unit vectors commute on the full integer support. Row matrices are represented by a tuple
of columns. Empty tuple denotes the zero map (zero rows need no metadata).
"""
from itertools import product
from collections import defaultdict, Counter
import json

def plus(x,s,t=None):
    return x[0]+s,x[1]+(s if t is None else t)
def join(x,y):
    return max(x[0],y[0]),max(x[1],y[1])
def le(x,y):
    return x[0]<=y[0] and x[1]<=y[1]
def rect(x,y):
    return product(range(x[0],y[0]+1),range(x[1],y[1]+1))
def pt(i,j):
    return 200*i-20*j,200*j-20*i
def mat(rows):
    return tuple(tuple(x%p for x in c) for c in zip(*rows)) if any(x%p for r in rows for x in r) else ()
def ident(n):
    return tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
def mul(A,B):
    if not A or not B:return ()
    assert len(A)==len(B[0])
    if A==ident(len(A)):return B
    if B==ident(len(B)):return A
    return mat([[sum(x*y for x,y in zip(r,c)) for c in B] for r in zip(*A)])
def add(A,B):
    if not A:return B
    if not B:return A
    assert len(A)==len(B) and len(A[0])==len(B[0])
    return mat([[i+j for i,j in zip(a,b)] for a,b in zip(zip(*A),zip(*B))])

class Dgm:
    def __init__(self):
        self.L=defaultdict(set)
        self.Q={}
    def put(self,x,v):
        self.L[x].add(v)
    def install(self,x,ordering,P,I):
        assert set(ordering)==self.L[x],(x,ordering,self.L[x])
        self.Q[x]=(tuple(ordering),mat(P),mat(I))
    def finish(self):
        self.state={}
        for x,ls in self.L.items():
            one=ident(len(ls))
            self.state[x]=self.Q.get(x,(tuple(sorted(ls)),one,one))
        self.dims={x:len(q[2]) for x,q in self.state.items()}
        assert max(self.dims.values())<=2
    def at(self,x):
        return self.state.get(x,((),(),()))
    def arr(self,x,y):
        if x not in self.state or y not in self.state:return ()
        L,P,I=self.state[x]
        H,W,U=self.state[y]
        if self.state[x]==self.state[y]:return ident(len(I))
        T=mat([[int(i==j) for i in L] for j in H])
        return mul(W,mul(T,I))

def rawf(X,Y,coeff):
    out={}
    for t in set(X.state)&set(Y.state):
        L,P,I=X.at(t)
        J,W,U=Y.at(t)
        H=mat([[coeff.get((i,j),0) for i in L] for j in J])
        G=mul(W,mul(H,I))
        if G:out[t]=G
    return out

def verify(p0,a,b,L,R,coeff,guard=False,hidden=True):
    global p
    p=p0
    A,D,B=Dgm(),Dgm(),Dgm()
    CD=Counter()
    # Only the origin has a four-ray product constraint.
    # A horizontal and a vertical crossing enter the positive and negative splits.
    corners=defaultdict(list)
    tips=defaultdict(list)
    sites={}
    # Coordinates for two splits (+/-), two ordinary ties and two independent life squares.
    for i,j in product(range(-3,4),repeat=2):
        if i+j==0:continue
        pos=i+j>0
        X=A if pos else B
        c=pt(i,j)
        split=(i,j) in [(2,2),(-2,-2)]
        tie=(i,j) in [(3,3),(-3,-3)]
        life=(i,j) in [(3,2),(-3,-2)]
        tag=('p' if pos else 'n')
        h=tag+'h'+str(j)
        if (pos and j==2 and i>=2) or (not pos and j==-2 and i>=-2):h+='R'
        if guard and (i==0 or j==0) and not pos:continue
        if j==0:h='h'
        v=tag+'v'+str(i) if i!=0 else 'v'
        if split:
            boxes=[(h[:-1],plus(c,-8,0)),(h,plus(c,0,-8)),(v,plus(c,-2))]
        else:boxes=[(h,plus(c,-8,-2)),(v,plus(c,-2,-8))]
        for line,l in boxes:
            for E in (X,D):
                corners[E,line].append(l)
                if split or tie:tips[E,line].append(plus(c,1))
                if life and line==v:tips[E,line].append(plus(l,5))
        if split or tie:
            sites[c]=(pos,[v[0] for v in boxes],split)
    for line,extra in [('h',(-100,4)),('v',(4,-100))]:
        for X in (D,A,B):
            corners[X,line].append((0,0))
            tips[X,line].append((5,5))
        if not guard:
            for X in (B,D):corners[X,line].append(extra)
    for (X,line),low in corners.items():
        low.sort()
        assert all(t[0]<u[0] and t[1]>u[1] for t,u in zip(low,low[1:]))
        upper=[plus(t,1) for t in low]+[plus(join(t,u),1) for t,u in zip(low,low[1:])]+tips[X,line]
        for l in low:
            for u in upper:
                if le(l,u):
                    for x in rect(l,u):X.put(x,line)

    for c,(pos,ordering,split) in sites.items():
        X=A if pos else B
        for t in rect(c,plus(c,1)):
            if not split:
                for Y in (X,D):Y.install(t,ordering,[[1,1]],[[1],[0]])
            elif pos:
                A.install(t,ordering,[[1,0,1],[0,1,-1]],[[1,0],[0,1],[0,0]])
                D.install(t,ordering,[[1,1,1]],[[1],[0],[0]])
            else:
                D.install(t,ordering,[[1,1,0],[coeff,0,1]],[[0,0],[1,0],[0,1]])
                B.install(t,ordering,[[1,1,1]],[[1],[0],[0]])
    for t in rect(plus(pt(2,2),-2),plus(pt(2,2),-1)):
        assert D.L[t]=={'pv2'}
        if hidden:D.put(t,'zz')
    for t in rect((0,0),(5,5)):
        A.install(t,['h','v'],[[1,0]],[[1],[1]])
        B.install(t,['h','v'],[[1,-1]],[[1],[0]])
    for X in A,D,B:
        X.finish()
        for x in X.state:
            assert not X.arr(x,plus(x,6))
            y,z,q=plus(x,0,1),plus(x,1,0),plus(x,1)
            assert mul(X.arr(y,q),X.arr(x,y))==X.arr(x,q)==mul(X.arr(z,q),X.arr(x,z))
            CD["squares"]+=1
    for x in set(plus(t,-1) for t in A.state)|set(plus(t,1) for t in B.state):
        assert A.dims.get(plus(x,1),0)+B.dims.get(plus(x,-1),0)<=2
    cc={('pv2','zz'):1}
    vals=defaultdict(lambda:1,ph2=L,ph2R=R,pv2=L-R)
    vals.update({'h':a,'v':b})
    for line in {lab for labs in A.L.values() for lab in labs}:cc[line,line]=vals[line]
    F=rawf(A,D,cc)
    values=defaultdict(lambda:1,**{'nh-2':1,'nh-2R':1-coeff,'h':b,'v':a})
    G=rawf(D,B,{(line,line):values[line] for line in {lab for labs in B.L.values() for lab in labs}})
    # R and T at ordinary equalities and reference squares.
    Rm={};Tm={}
    for E,H in ((A,Rm),(B,Tm)):
        for x in E.state:
            if (f:=E.arr(x,plus(x,2))):H[x]=f
    # Positive split. The first column lifts 1, and the second repairs the A return.
    assert (L%p or R%p) and (a%p or b%p)
    u,v=(pow(L,-1,p),0) if L%p else (0,pow(R,-1,p))
    for x in rect(plus(pt(2,2),-2),plus(pt(2,2),-1)):
        if hidden:
            Rm[x]=mat([[u,1-(L-R)*u],[v,-1-(L-R)*v]])
        else:
            iv=pow(L-R,-1,p)
            Rm[x]=mat([[iv],[-iv]])
    for x in rect(plus(pt(-2,-2),-2),plus(pt(-2,-2),-1)):
        Tm[x]=mat([[0],[1]])
    # On Q take the inverse to the two columns F and T.
    u,v=(pow(a,-1,p),0) if a%p else (0,pow(b,-1,p))
    for x in rect((0,0),(3,3)):
        Rm[x]=mat([[u,v]])
        Tm[x]=mat([[v],[-u]])
    for X,Y,s,f in [(A,D,0,F),(D,B,0,G),(D,A,2,Rm),(B,D,2,Tm)]:
        for x in X.state:
            for k in [(1,0),(0,1)]:
                y=plus(x,*k)
                l=mul(Y.arr(plus(x,s),plus(y,s)),f.get(x))
                r=mul(f.get(y),X.arr(x,y))
                assert l==r,(s,x,y,l,r,X.at(x),X.at(y),Y.at(plus(x,s)),Y.at(plus(y,s)))
                CD['natural']+=1
    for x in A.state:
        assert mul(Rm.get(x),F.get(x))==A.arr(x,plus(x,2)),x
        assert not mul(G.get(x),F.get(x))
        CD['returns']+=1
    for x in B.state:
        assert mul(G.get(plus(x,2)),Tm.get(x))==B.arr(x,plus(x,2)),x
        assert not mul(Rm.get(plus(x,2)),Tm.get(x))
        CD['returns']+=1
    for x in D.state:
        h=add(mul(F.get(plus(x,2)),Rm.get(x)),mul(Tm.get(x),G.get(x)))
        assert h==D.arr(x,plus(x,2)),(x,h,D.arr(x,plus(x,2)))
        CD['returns']+=1
    # Shift probes at both possible floor values j = floor(e)-1 for 1 <= e < 3.
    for j in (0,1):
        for l in [(192,-22),(-22,192)]+([] if guard else [(-100,4),(4,-100)]):
            assert D.dims.get(plus(l,j))==1,l
        for v0,v1 in [((0,0),(192,0)),((0,0),(0,192))]+([] if guard else [((-100,4),(4,4)),((4,-100),(4,4))]):
            assert D.arr(plus(v0,j),plus(v1,j)),(j,v0,v1)
        for r in (2*j,2*j+1):
            assert B.arr((0,0),(r,r))
    return CD

def logic():
    counts=Counter()
    for x,y,z in product(range(2),repeat=3):
        d=x^y
        # Forced bit constraints from reading the terminal equations.
        test=(d^z)==1 and ((1-x) or (1-y))
        assert bool(test)==(x+y+z==1)
        if test:
            for e,r,t in [(x,y,d),(d,z,1),(y,1-y,1)]:
                assert (1-e) or (1-r)
                assert ((1-e)^(1-r))==t
            counts["binary_yes"]+=1
        else:
            counts["binary_no"]+=1
    for literals in product(range(2),repeat=3):
        attainable=False
        for selector in product(range(2),repeat=3):
            x,y,z=selector
            if not ((x^y^z)==1 and ((1-x) or (1-y))):continue
            if all((1-i) or j for i,j in zip(selector,literals)):
                attainable=True
        assert attainable==any(literals)
        counts["clauses"]+=1
    for q in (3,4,5,7):
        # Product of constituent signs, using polynomial-basis representation in F4.
        if q==4:
            add=lambda x,y:x^y
            def prod(x,y):
                val=(y if x&1 else 0)^((y<<1) if x&2 else 0)
                return val^(7 if val&4 else 0)
            neg=lambda x:x
        else:
            add=lambda x,y:(x+y)%q
            prod=lambda x,y:x*y%q
            neg=lambda x:(-x)%q
        sub=lambda x,y:add(x,neg(y))
        nz=range(1,q)
        assert {sub(i,j) for i,j in product(nz,repeat=2)}==set(range(q))
        for u,v,w,x,a,b in product(nz,repeat=6):
            row=[(1,prod(u,w)),(1,prod(v,x)),(1,b),(-1,prod(u,x)),(-1,prod(v,w)),(-1,a)]
            cur=1
            for sign,col in row:
                assert col!=0
                cur=sub(cur,col if sign==1 else neg(col))
                if not cur:counts["zero_segments"]+=1
            assert (cur==1)==(prod(sub(u,v),sub(w,x))==sub(a,b))
            counts["signed_products"]+=1
    return counts

if __name__=='__main__':
    runs=[]
    for vals in [(2,1,0,1,1,0),(2,0,1,0,1,1),(2,1,1,1,0,1),(3,1,2,1,2,2),(5,2,3,2,4,2),(2,1,0,1,1,0,True,True),(2,0,1,1,0,1,True,True),(3,1,2,0,2,1,False,False),(3,2,1,1,0,0,False,False),(5,4,3,0,1,4,False,False)]:
        runs.append((vals,verify(*vals)))
    print(json.dumps(dict(geometry=runs,totals=sum((v for t,v in runs),Counter()),logic=logic()),indent=1))
