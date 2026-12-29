"""Exact finite regression tests for stabilization. Uses no external modules."""
from fractions import Fraction as F
from itertools import product
import heapq,random,json
from stabilization import match,ground,erase,link,coordinates,solve
def arc(x,r):return (x-r,x+r)
def brute(r,h):
    # Coordinates and radii are counted in quarter-units. Test endpoints and
    # step budgets are even, including the critical half-step radii on all paths.
    G={(x,y) for x in range(0,17) for y in range(1,17)}
    source=(0,r); total={(0,r):0};heap=[(0,source)]
    while heap:
        cost,u=heapq.heappop(heap)
        if cost>total[u]:continue
        for v in G:
            if abs(v[0]-u[0])+abs(v[1]-u[1])<=h:
                trial=cost+(2*u[1] if u!=source else 0)
                if trial<total.get(v,10**9):
                    total[v]=trial;heapq.heappush(heap,(trial,v))
    death=min(c+(2*y if (x,y)!=source else 0) for (x,y),c in total.items() if y<=h)
    return total,death

def rank(cols):
    piv={}
    for u in cols:
        while u:
            k=u&-u
            if k in piv:u^=piv[k]
            else:piv[k]=u;break
    return len(piv)
def random_matrix(n,m,rng):return [rng.randrange(1<<m) for _ in range(n)]
def apply(A,u):
    y=0
    while u:
        i=u&-u;u-=i;y^=A[i.bit_length()-1]
    return y
def interpolation_tests(rng):
    # Generate exact nontrivial comparisons from alternating chains of
    # arbitrary linear arrows. At time t the middle map lies on an offset chain.
    # A separate module with a short dying class supplies rank slack.
    count=0;strict=0
    for _ in range(2000):
        # An h-interleaving of arbitrary modules follows from an ambient
        # matrix filtration with the same generators and relation-free grades.
        # These are free upset sums at shifted grades, with a simultaneous cutoff.
        h=rng.randint(1,6); n=rng.randint(1,14)
        a=[rng.randint(-13,6) for _ in range(n)]
        b=[v+rng.randint(-h,h) for v in a]
        da=[max(7,v+rng.randint(1,21)) for v in a]
        db=[max(b[i]+1,da[i]+rng.randint(-h,h)) for i in range(n)]
        t=rng.randint(0,h); p=rng.randint(-13,22)
        def block(p,t):
            cols=[]
            for k,(birth,death) in enumerate(((a,da),(b,db))):
                s=p-t if k==0 else p-h+t
                for i in range(n):
                    if birth[i]<=s<death[i]:
                        v=(1<<i) if a[i]<=p+t<da[i] else 0
                        if b[i]<=p+h-t<db[i]:v|=1<<(i+n)
                        cols.append((i+n*k,v))
            return cols
        T=block(p,t);other=block(p-h,h-t);basis=[0]*(2*n)
        for x,y in T:basis[x]=y
        for _,y in other:assert apply(basis,y)==0
        m=rank([v for _,v in T])+rank([v for _,v in other])
        assert m<=len(T)
        strict+=int(m<len(T));count+=1
    return count,strict
def main():
    rng=random.Random(312178)
    tests=0
    for h in [2,4,6,8]:
        for r in range(2,17,2):
            table,death=brute(r,h)
            assert death==erase(F(r),F(h))
            for s,D in product(range(2,17,2),range(0,17,2)):
                a=arc(F(0),F(r));b=arc(F(D),F(s))
                expect=min(table[D,s],death+erase(F(s),F(h)))
                assert link(a,b,F(h))==expect,(h,r,s,D,expect,link(a,b,F(h)))
                tests+=1
    triples=0
    for d in [1,2,3,4,10]:
        for _ in range(1200):
            arcs=[arc(F(rng.randint(-40,40),7),F(rng.randint(1,85),11)) for q in range(3)]
            x,y,z=arcs
            assert ground(x,y,d)<=ground(x,z,d)+ground(z,y,d)
            triples+=1
    for i in range(100):
        def bc():return [arc(F(rng.randint(-8,8)),F(rng.randint(1,18),3)) for j in range(rng.randrange(6))]
        M,N,Z=bc(),bc(),bc()
        d1=solve(dict(M=M,N=N,step='1/33'))
        d2=solve(dict(M=Z+M,N=Z+N,step='1/33'))
        assert d1['limit']==d2['limit']
        d3=solve(dict(M=M*2,N=N*2,step='1/33'))
        assert F(d3['limit'])==2*F(d1['limit'])
    print(json.dumps(dict(path_pairs=tests,triangles=triples,translations=100,doublings=100,
            block_compositions=interpolation_tests(rng),example=solve(dict(M=[[0,4],[2,6]],N=[[1,5]]))),indent=2))
if __name__=='__main__':main()
