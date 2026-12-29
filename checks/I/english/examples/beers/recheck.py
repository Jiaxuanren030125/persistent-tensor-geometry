"""Independent verifier for the finite strict comparisons of the planar Rips construction.
No dependence on an earlier Rips script. Fractions and outward square-root bounds."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
import json

class R:
    def __init__(self,l,u=None):
        self.l=F(l); self.u=F(u if u is not None else l)
        assert self.l<=self.u
    def __add__(self,r):
        if not isinstance(r,R):r=R(r)
        return R(self.l+r.l,self.u+r.u)
    __radd__=__add__
    def __neg__(self):return R(-self.u,-self.l)
    def __sub__(self,r):return self+(-r)
    def __rsub__(self,r):return -self+r
    def square(self):
        a=self.l**2;b=self.u**2
        return R(min(a,b) if self.l*self.u>0 else 0,max(a,b))
    def __repr__(self):return f'[{float(self.l)},{float(self.u)}]'
    def __lt__(self,r):return self.u < (r.l if isinstance(r,R) else r)

def root(n):
    t=10**12
    a=isqrt(int(F(n)*t*t))
    return R(F(a,t),F(a+1,t))

def coords(s,v):
    if s==7:
        y,a,b,H=2,1,3,0
        P=[(-565,80),(0,1000),(root(2000**2-30**2)-565,-110),(0,-1000),
          (-1600,-1720),(-1950,25),(-1605,1720)]
        if v:P[H]=(-565,0);P[y]=(root(2000**2-110**2)-565,-110)
        star=(P[y][0],110);old=[6,5,4];x,h,g,t,B=2780,1700,30,1300,2125
    if s==8:
        y,a,b,H=7,2,6,1
        P=[(0,0),(807-root(599**2-1),19),(300,300),(-120,290),(-425,0),
            (-121,-289),(300,-299),(807,-17)]
        if v:P[H]=(807-root(599**2-F(35,2)**2),F(1,2))
        star=(807,18);old=[3,4,5];x,h,g,t,B=560,452,105,340,511
    if s==9:
        y,a,b,H=2,1,3,0
        P=[(20,-20),(1000,0),(root(2_000_000-1009**2)-20,1029),
            (0,1000),(-1000,1000),(-1100,0),(-1000,-1000),(0,-1100),(1000,-1000)]
        if v:P[H]=(0,0);P[y]=(root(2_000_000-1029**2),1029)
        star=(1029,P[y][0]);old=[4,5,6];x,h,g,t,B=2050,1000,40,1000,1444
    C=[old]
    for j in range(4):
        i=len(P);C.append([i,i+1,i+2])
        P.extend([(-x-j*t,h),(-x-j*t-g,0),(-x-j*t,-h)])
    return [[R(x) if not isinstance(x,R) else x for x in e] for e in P+[star]],a,b,y,H,C,B,x,h,g,t
def verify(s,v,reverse=False):
    p,A,B,Y,H,C,D,x,h,g,t=coords(s,v)
    star=len(p)-1
    if reverse:p[Y],p[star]=p[star],p[Y]
    def d(i,j):return (p[i][0]-p[j][0]).square()+(p[i][1]-p[j][1]).square()
    gamma=d(A,B)
    if not v:
        r=[d(i,j) for i,j in combinations([A,B,Y,H],2)]
        assert all(a<b or b<a for a,b in combinations(r,2))
    assert d(A,Y)<gamma and d(B,Y)<gamma
    assert d(A,Y)<d(B,Y) or d(B,Y)<d(A,Y)
    assert d(H,star).l<=gamma.l<=d(H,star).u
    if not v:assert gamma<d(H,Y)
    else:assert d(H,Y).l<=gamma.l<=d(H,Y).u
    # Common-neighbour test for the edge AB on the core alone.
    for r in range(star):
        if r in (A,B,Y):continue
        if r in (H,0):assert max(d(A,r).u,d(B,r).u)<gamma.l
        else:assert gamma.u<max(d(A,r).l,d(B,r).l)
    for z in (Y,star):
        for i in range(star):
            if i in (A,B,Y,H,0):continue
            assert d(z,0)<d(z,i) and d(0,i)<d(z,i),(s,v,z,i)
        if H!=0:
            assert d(z,H)<d(z,0) and d(0,H)<gamma
        for k in (0,H):
            assert d(k,A)<gamma and d(k,B)<gamma
    outside=[j for j in range(s) if j not in (0,A,B,Y,H)]
    assert all(min(d(Y,j).l,d(star,j).l)>gamma.u for j in outside)
    assert 2*t-g>D and x+2*t+min(q[0].l for q in p[:s])>max(D,600)
    assert max(d(A,Y).l,d(B,Y).l)>max(d(A,0).u,d(B,0).u)
    old={7:{(0,4):([3,5],(4,3)),(0,6):([1,5],(6,1)),(1,3):([0,2],(1,2))},
         8:{(0,2):([1,3],(2,1)),(0,4):([3,5],(4,3)),(0,6):([1,5],(6,1)),(2,6):([0,1,7],(2,7))},
         9:{(0,4):([3,5],(4,3)),(0,6):([5,7],(6,7)),(0,8):([1,7],(8,1)),(1,3):([0,2],(1,2))}}[s]
    rim=[j for j in range(1,s) if j!=Y]
    req={tuple(sorted(k)) for k in ([(0,r) for r in rim]+list(zip(rim,rim[1:]+rim[:1]))+[(A,Y),(B,Y),(A,B)])}
    links={e:old.get(e,([],None)) for e in req}
    for (a,b,c),(u,w,z) in zip(C,C[1:]):
        for i,j in [(a,u),(b,w),(c,z),(u,w),(w,z)]:links[i,j]=([],None)
        links[b,u]=([a,w],(a,u));links[b,z]=([c,w],(c,z))
    margins=[]
    for (i,j),(N,free) in links.items():
        if v and (i,j)==(A,B):continue
        r=d(i,j)
        assert r<(max(D,600) if (i,j) in req else D)**2
        for q in range(star):
            if q==i or q==j:continue
            m=(r.l-max(d(i,q).u,d(j,q).u)) if q in N else max(d(i,q).l,d(j,q).l)-r.u
            assert m>0,(s,v,i,j,q,m)
            margins.append(m)
        for a,b in combinations(N,2):
            m=r.l-d(a,b).u if (a,b)==(0,1) else d(a,b).l-r.u
            assert m>0,(s,v,i,j,a,b,m)
            margins.append(m)
        if free:
            a,b=free
            for q in range(star):
                if q in (a,b,i,j):continue
                m=max(d(a,q).l,d(b,q).l)-r.u
                assert m>0,(s,v,i,j,a,b,q,m)
                margins.append(m)
    count,lower=({7:(833,155999),8:(954,1262),9:(1026,159999)} if v else
                 {7:(867,35199),8:(992,1025),9:(1064,4646)})[s]
    assert len(margins)==count and min(margins)>lower
    # Delete precisely one labelled edge for each group of three new points.
    circuit=req-{tuple(sorted([A,Y])),tuple(sorted([B,Y]))}
    if s==8:circuit.remove((0,2))
    for (a,b,c),(u,w,z) in zip(C,C[1:]):
        for j,r,l,k in [(z,a,b,c),(u,a,z,b),(w,u,z,b)]:
            circuit.remove(tuple(sorted([r,l])))
            for node in (r,l,k):circuit.add(tuple(sorted([j,node])))
        assert (A,B) in circuit and len(circuit)==2*(z+1)-4
        assert circuit<=set(links)
    return {'s':s,'reflected':reverse,'symmetric':v,'edges':len(links),'strict':len(margins),
            'strict_lower_bound':lower}
def basecase():
    order=[(int(s[0]),int(s[1])) for s in
      '01 03 05 23 56 34 16 45 12 06 13 02 04 15 35 14 36 25 24 46 26'.split()]
    for u,other in [(1431,15084),(1436,4901)]:
        for v in (-110,110):
            pts=[(-565,80),(0,1000),(u,v),(0,-1000),(-1600,-1720),(-1950,25),(-1605,1720)]
            d={(i,j):sum((a-b)**2 for a,b in zip(pts[i],pts[j])) for i,j in combinations(range(7),2)}
            a=sorted(d.values())
            assert max(a)<4000**2
            assert min(y-x for x,y in zip(a,a[1:]))==(16025 if v<0 else other)
            assert d[0,2]==(u+565)**2+(v-80)**2
            if v<0:assert sorted(d,key=d.get)==order
            if v>0 and u==1436:
                b=order[:13];b[3],b[8]=b[8],b[3]
                assert sorted(d,key=d.get)[:13]==b
if __name__=='__main__':
    basecase()
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    out=[verify(s,v,rev) for s in (7,8,9) for v in (False,True) for rev in ([False,True] if v else [False])]
    print(json.dumps(out,indent=2))
    assert sum(a['strict'] for a in out)==8549
