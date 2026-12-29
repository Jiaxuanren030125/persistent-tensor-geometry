"""Finite independent checks for the size audit. Standard library only.

The examples here use prime fields 2, 3 and 5. Grades are doubled integer units,
so that every tested delay can include both integers and half integers.
"""
from itertools import product
from collections import Counter
import json


def vectors(p, n):
    return list(product(range(p), repeat=n))


def eye(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def vecsum(p, x, y):
    return tuple((a+b) % p for a,b in zip(x,y))


def sub(p, x, y):
    return tuple((a-b) % p for a,b in zip(x,y))


def act(p, cols, x):
    return tuple(sum(a*b for a,b in zip(row,x)) % p for row in zip(*cols))


def span(p, n, cols):
    s = {(0,)*n}
    for c in cols:
        if c not in s:
            s |= {tuple((a*t+b) % p for t,b in zip(c,x)) for a in range(1,p) for x in s}
    return s


def rank(p, rows):
    a = [list(r) for r in rows]
    cnt=0
    for i in range(len(a[0])):
        j=next((j for j in range(cnt,len(a)) if a[j][i]%p),None)
        if j is None:
            continue
        a[j],a[cnt]=a[cnt],a[j]
        s = pow(a[cnt][i]%p,-1,p)
        a[cnt]=[(x*s)%p for x in a[cnt]]
        for k in range(cnt+1,len(a)):
            f = a[k][i]%p
            if f:
                a[k]=[(x-f*y)%p for x,y in zip(a[k],a[cnt])]
        cnt+=1
    return cnt


def marker_equations(p,r):
    """Build simultaneous stabilizer equations without solving by permutations."""
    s=r//2
    I=eye(r)
    P=I[:s]
    Q=I[s:]
    annP=Q
    annQ=P
    pairs = [(P,annP),(Q,annQ)]
    if r%2==0:
        pairs.append(([vecsum(p,P[i],Q[i]) for i in range(s)],
                      [sub(p,P[i],Q[i]) for i in range(s)]))
        pairs.append(([vecsum(p,P[i],Q[i+1]) for i in range(s-1)],
                      [sub(p,P[i],Q[i+1]) for i in range(s-1)]+[P[-1],Q[0]]))
    else:
        for shift in range(2):
            pairs.append(([vecsum(p,P[i],Q[i+shift]) for i in range(s)],
                         [sub(p,P[i],Q[i+shift]) for i in range(s)]+[Q[-1 if shift==0 else 0]]))
    rows=[]
    for basis,ann in pairs:
        assert len(basis)+len(ann)==r
        assert not basis or rank(p,basis)==len(basis)
        assert rank(p,ann)==len(ann)
        for x in basis:
            for y in ann:
                assert sum(a*b for a,b in zip(x,y))%p==0
                rows.append(tuple((a*b)%p for a in y for b in x))
    assert rank(p,rows)==r*r-1


def smaller(x,y):
    return all(a<=b for a,b in zip(x,y))


def later(b,e):
    return tuple(x+e for x in b)


def joins(S):
    return tuple(map(max,zip(*S)))


class Module:
    def __init__(self,p,births,rel):
        self.p=p
        self.births=births
        self.rel=rel
        self.n=len(births)
        self._R={}
        for b,z in rel:
            assert self.active(b,z)

    def birth(self,z):
        return joins([b for b,a in zip(self.births,z) if a])

    def active(self,t,z):
        return all((not a) or smaller(b,t) for b,a in zip(self.births,z))

    def killed(self,t,z):
        t=tuple(t)
        if t not in self._R:
            self._R[t]=span(self.p,self.n,[x for b,x in self.rel if smaller(b,t)])
        return z in self._R[t]

    def augment(self,other,d,right):
        bases=[later(b,d) for b in other.births]
        if not right:
            births=self.births+bases
            rel=[(b,z+(0,)*other.n) for b,z in self.rel]+[(b,(0,)*self.n+e) for b,e in zip(bases,eye(other.n))]
        else:
            births=bases+self.births
            rel=[(b,(0,)*other.n+z) for b,z in self.rel]+[(b,e+(0,)*self.n) for b,e in zip(bases,eye(other.n))]
        return Module(self.p,births,rel)

    def records(self,D):
        out={}
        levels = {a:sorted({max(x-y for x,y in zip(b,a)) for b,z in self.rel}) for a in D}
        B=joins([t for t,x in self.rel])
        records=[]
        for i,z in enumerate(vectors(self.p,self.n)[1:]):
            b = self.birth(z)
            values=[]
            for a in D:
                s=next(s for s in levels[a] if self.killed(later(a,s),z))
                g=tuple(min(k,l) for k,l in zip(later(a,s),B))
                assert self.killed(g,z)
                assert smaller(b,g)
                records.append((g,z))
                values.extend((*g,s))
            out[z]=tuple([*b,*values])
        # Comparing relation spans at each birth suffices in both directions.
        back=Module(self.p,self.births,records)
        for t,z in self.rel:
            assert back.killed(t,z)
        return out


def lifts(p,A,B,d):
    choices = [[v for v in vectors(p,B.n) if B.active(later(a,d),v)] for a in A.births]
    for cols in product(*choices):
        if all(B.killed(later(a,d),act(p,cols,x)) for a,x in A.rel):
            yield cols


def returns(p,A,F,G,d):
    return all(A.killed(later(t,2*d),sub(p,act(p,G,act(p,F,x)),x)) for t,x in zip(A.births,eye(A.n)))


def transform(p,F,G,z):
    x=z[:len(F)]
    y=z[len(F):]
    mid=sub(p,x,act(p,G,y))
    return mid+vecsum(p,y,act(p,F,mid))


def inverse(p,F,G,z):
    x=z[:len(F)]
    y=z[len(F):]
    mid=sub(p,y,act(p,F,x))
    return vecsum(p,x,act(p,G,mid))+mid


def compare(p,A,B,d,limit):
    Av=A.augment(B,d,False)
    Bw=B.augment(A,d,True)
    D=sorted(set((0,b[1]-b[0]) for t in [Av,Bw] for b,z in t.rel))
    r=Av.records(D)
    s=Bw.records(D)
    count=0
    available=0
    for F,G in product(lifts(p,A,B,d),lifts(p,B,A,d)):
        if not returns(p,A,F,G,d) or not returns(p,B,G,F,d):
            continue
        available+=1
        if count>=limit:
            continue
        count+=1
        for z,record in r.items():
            image=transform(p,F,G,z)
            assert inverse(p,F,G,image)==z
            assert max(abs(x-y) for x,y in zip(record,s[image]))<=d
        for t,z in Av.rel:
            assert Bw.killed(later(t,d),transform(p,F,G,z))
        for t,z in Bw.rel:
            assert Av.killed(later(t,d),inverse(p,F,G,z))
    return [available,count,count*len(r)]


def suite():
    checks=[]
    for p in [2,3,5]:
        for r in range(2,15):
            marker_equations(p,r)
            checks.append((p,r))
    samples=[]
    for p in [2,3]:
        e,f=eye(2)
        for i in [0,1,2]:
            A=Module(p,[(0,2),(2,0)], [((2,4),(1,1)),((4,2),f),((6,6),e)])
            B=Module(p,[(i,2),(2,i)], [((2+i,4),(1,(1+i)%p)),((4,2+i),f),((6+i,6),e)])
            for d in [0,1,2,3,4,5,6]:
                a,b,c=compare(p,A,B,d,100000 if p==2 else 60)
                samples.append(dict(prime=p,variant=i,delay2=d,feasible_pairs=a,tested_pairs=b,vector_records=c))
    # Concrete failure of reusing the optimal-delay ghost layout at a longer shift.
    one=Module(2,[(0,0)],[((4,4),(1,))])
    A=one.augment(one,0,False)
    B=one.augment(one,0,True)
    assert A.killed((0,0),(0,1))
    assert not B.killed((2,2),(0,1))
    assert returns(2,one,[(0,)],[(0,)],2)
    return dict(marker_rank_checks=len(checks),comparison_profiles=len(samples),
              total_feasible_lift_pairs=sum(s['feasible_pairs'] for s in samples),
              total_sampled_lift_pairs=sum(s['tested_pairs'] for s in samples),
              total_vector_records=sum(s['vector_records'] for s in samples),
              longer_delay_counterexample=True,samples=samples)


if __name__=='__main__':
    print(json.dumps(suite(),indent=2))
