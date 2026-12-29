"""Finite symbolic-grid check of the two-dimensional multiplier construction.
A six-site array uses one forward sum, one reverse coefficient, four equality
constraints, both ordinary and shifted tip squares, and all three delays.
"""
from verify import *
from functools import lru_cache
class Fold:
    def __init__(self,which,c):
        # which=0 for M, 1 for N.
        self.coeff=c;self.L=defaultdict(list);self.U=defaultdict(list)
        self.cap={};self.x=set();self.y=set();self.lines={}
        for i,j in product(range(3),range(2)):
            pos=(2000*i-200*j,2000*j-200*i)
            shift=1-which if i==1 and j==1 else which
            p=add(pos,shift);v='V%d'%i;l='L%d'%j;r='R%d'%j
            if i==1:
                t=[(l,add(p,-80,0)),(r,add(p,0,-80)),(v,add(p,-20,-20))]
                if j==0 and not which:
                    P={(0,l):1,(1,r):1,(0,v):1,(1,v):1}
                    I={(l,0):1,(r,1):1}
                elif j==1 and which:
                    P={(0,l):1,(1,l):c,(0,r):1,(1,v):1}
                    I={(r,0):1,(v,1):1}
                else:
                    P={(0,l):1,(0,r):1,(0,v):1}
                    I={(v,0):1}
            else:
                h=l if i==0 else r
                t=[(h,add(p,-80,-20)),(v,add(p,-20,-80))]
                P={(0,h):1,(0,v):1}
                I={(h,0):1}
            for label,lo in t:
                self.L[label].append(lo)
                self.U[label].extend([add(lo,8),add(p,1)])
            for w in rect(p,add(p,1)):
                self.cap[w]=({name for name,_ in t},P,I)
                self.x.update((w[0],w[0]+1));self.y.update((w[1],w[1]+1))
        for label,ls in self.L.items():
            seq=sorted(ls)
            self.U[label].extend(add(join(a,b),8) for a,b in zip(seq,seq[1:]))
            for x,y in ls:self.x.add(x);self.y.add(y)
            for x,y in self.U[label]:self.x.add(x+1);self.y.add(y+1)
    @lru_cache(None)
    def fibre(self,p):
        W=frozenset(key for key in self.L
                if any(le(t,p) for t in self.L[key]) and any(le(p,u) for u in self.U[key]))
        if p in self.cap:
            raw,P,I=self.cap[p]
            assert W==raw
            return P,I
        assert len(W)<=2
        if W not in self.lines:self.lines[W]=ids(W)
        return self.lines[W],self.lines[W]
    def arrow(self,p,q):
        return mm(self.fibre(q)[0],self.fibre(p)[1])

def shift(X,Y,p,d,s):
    U=X.fibre(p)[1]
    if not U:return {}
    V=Y.fibre(add(p,d))[0]
    return mod(mm(V,mm({(a,a):s[a] for a,_ in U},U)),7)

def test():
    M,N=Fold(0,0),Fold(1,5)
    s={'V0':1,'V1':3,'V2':2,'L0':1,'L1':1,'R0':2,'R1':2}
    t={a:pow(v,-1,7) for a,v in s.items()}
    one={a:1 for a in s}
    counts={}
    for d in [1,2,3]:
        xs=sorted({x-a for x in M.x|N.x for a in (0,d,2*d)})
        ys=sorted({y-a for y in M.y|N.y for a in (0,d,2*d)})
        corners=0;edges=0
        for X,Y,u,v in [(M,N,s,t),(N,M,t,s)]:
            if d==3:u=v=one
            for i,x in enumerate(xs):
                for j,y in enumerate(ys):
                    p=x,y
                    if not X.fibre(p)[0]:continue
                    corners+=1
                    f=shift(X,Y,p,d,u)
                    g=shift(Y,X,add(p,d),d,v)
                    assert mod(mm(g,f),7)==mod(X.arrow(p,add(p,2*d)),7),(p,d,f,g)
                    assert not X.arrow(p,add(p,22))
                    nxt=[]
                    if i+1<len(xs):nxt.append((xs[i+1],y))
                    if j+1<len(ys):nxt.append((x,ys[j+1]))
                    for q in nxt:
                        edges+=1
                        lhs=mm(shift(X,Y,q,d,u),X.arrow(p,q))
                        rhs=mm(Y.arrow(add(p,d),add(q,d)),f)
                        assert mod(lhs,7)==mod(rhs,7),(d,p,q,lhs,rhs)
                    if len(nxt)==2:
                        r=xs[i+1],ys[j+1]
                        for q in nxt:
                            assert mm(X.arrow(q,r),X.arrow(p,q))==X.arrow(p,r)
        counts[d]=dict(axis_lengths=(len(xs),len(ys)),returns=corners,naturality=edges)
    return counts
if __name__=='__main__':print(json.dumps(test(),indent=2))
