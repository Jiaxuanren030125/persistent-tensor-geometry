"""Independent exact finite tests of metric and simplicial constructions.

Only the Python standard library is used. All filtration endpoints below are
integers in radius units. Rank calculations are by sparse prime-field elimination.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from math import ceil, comb
from fractions import Fraction as Q

totals = Counter()

def leq(a, b):
    return all(i <= j for i, j in zip(a, b))

def sup(x, y):
    return max(abs(i-j) for i, j in zip(x,y))

def check_metric(n, dist):
    assert all(dist(i,i)==0 for i in range(n))
    assert all(0<dist(i,j)==dist(j,i) for i,j in combinations(range(n),2))
    for i,j,k in combinations(range(n),3):
        tri = [dist(i,j),dist(i,k),dist(j,k)]
        assert 2*max(tri) <= sum(tri)
    totals["metric_tables"] += 1

def cliques(n, edge, size):
    nbr = {i:{j for j in range(i+1,n) if edge(i,j)} for i in range(n)}
    output = []
    def visit(face, avail):
        if len(face)==size:
            output.append(face)
            return
        if len(face)+len(avail) < size:
            return
        for j in avail:
            visit(face+(j,), avail & nbr[j])
    visit((),set(range(n)))
    return frozenset(output)

def layer(n, edge, h):
    return cliques(n,edge,h+1), cliques(n,edge,h+2)

@lru_cache(maxsize=4096)
def rank_boundary(cols, ignore, p):
    pivots = {}
    for simplex in sorted(cols):
        col = {}
        for i in range(len(simplex)):
            row = simplex[:i]+simplex[i+1:]
            if row not in ignore:
                col[row]=(-1)**i % p
        while col:
            pivot = max(col)
            if pivot not in pivots:
                c = pow(col[pivot],-1,p)
                pivots[pivot] = {r:c*v%p for r,v in col.items()}
                break
            k = col[pivot]
            for r,v in pivots[pivot].items():
                new = (col.get(r,0)-k*v)%p
                if new:
                    col[r]=new
                else:
                    col.pop(r,None)
    return len(pivots)

def rank_image(S,T,p):
    k_s, high_s = S
    k_t, high_t = T
    assert k_s <= k_t and high_s <= high_t
    # Boundaries of T supported on k_s are cycles already in S.
    return (len(k_s) - rank_boundary(k_s,frozenset(),p)
            - rank_boundary(high_t,frozenset(),p)
            + rank_boundary(high_t,k_s,p))

def test_shells():
    for h,C in [(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(3,2)]:
        pts = [x for x in product(range(C+1),repeat=h+1)
               if 0 in x or C in x]
        n=len(pts)
        assert n==(C+1)**(h+1)-(C-1)**(h+1)
        @lru_cache(None)
        def D(i,j):
            return sup(pts[i],pts[j])
        check_metric(n,D)
        for k in range(1,h+1):
            levels=[layer(n,lambda i,j:D(i,j)<=a,k) for a in range(C)]
            for s in range(C):
                for t in range(s,C):
                    for p in (2,3):
                        observed=rank_image(levels[s],levels[t],p)
                        assert observed==int(k==h and s>=1),(h,C,k,s,t,p,observed)
                        totals["shell_image_ranks"]+=1

def test_cycles():
    for j in range(1,61):
        r=Q(1)+Q(j,7)
        C=ceil(r)
        n=3*C-2
        @lru_cache(None)
        def D(i,j):
            k=min(abs(i-j),n-abs(i-j))
            return max(1,r*min(1,Q(k,C))) if k else 0
        check_metric(n,D)
        delta=(r-1)/2
        block = (int(C*delta/r)+1) if r>=3 else 1
        labels = [i//block for i in range(n)]
        assert len(set(labels))==ceil(n/block)
        assert len(set(labels))<=7
        assert max(abs(D(i,j)-((r+1)/2 if labels[i]!=labels[j] else 0))
                   for i,j in combinations(range(n),2))==(r-1)/2
        assert ceil((n-1)/3)<r<=ceil(n/3)
        A=layer(n,lambda i,j:D(i,j)<=1,1)
        B=layer(n,lambda i,j:D(i,j)<r,1)
        for p in (2,3):
            assert rank_image(A,B,p)==rank_image(B,B,p)==1
            totals["joint_optimal_cycle_tests"]+=1
        if 2<r<3:
            steps=[1,delta,1,delta,1,delta,1]
            labels=[0,1,1,2,2,3,3]
            assert n==7
            @lru_cache(None)
            def F(i,j):
                if j<i: return F(j,i)
                cost=sum(steps[i:j])
                return min(r,cost,sum(steps)-cost)
            check_metric(n,F)
            assert max(abs(F(i,j)-((r+1)/2 if labels[i]!=labels[j] else 0))
                       for i,j in combinations(range(n),2))==delta
            S=layer(n,lambda i,j:F(i,j)<=1,1)
            T=layer(n,lambda i,j:F(i,j)<r,1)
            for p in (2,3):
                assert rank_image(S,T,p)==rank_image(T,T,p)==1
                totals["alternating_seven_cycle_tests"]+=1
        if r>=3:
            k=(C-1)//2
            @lru_cache(None)
            def E(i,j):
                t=min(abs(i-j),n-abs(i-j))
                return min([r]+[a*delta+max(0,t-a*k) for a in range(4)])
            check_metric(n,E)
            labels=[i//(k+1) for i in range(n)]
            assert len(set(labels))==ceil(n/(k+1))<=6
            assert max(abs(E(i,j)-((r+1)/2 if labels[i]!=labels[j] else 0))
                       for i,j in combinations(range(n),2))==delta
            assert layer(n,lambda i,j:E(i,j)<r,1)==B
            totals["optimized_zero_partner_tests"]+=1
        if r>3:
            L=ceil(delta)
            z=8*L
            # Eight symbolic endpoints, represented by two halves of each group.
            W=[[r if i!=j else 0 for i in range(z)] for j in range(z)]
            for i in range(z):
                for k in range(z):
                    if i//(2*L)==k//(2*L) and i!=k:
                        W[i][k]=delta
                W[i][(i+1)%z]=W[(i+1)%z][i]=1
            for k in range(z):
                for i,j0 in combinations(range(z),2):
                    W[i][j0]=W[j0][i]=min(W[i][j0],W[i][k]+W[k][j0])
            check_metric(z,lambda i,j:W[i][j])
            assert max(abs(W[i][j]-((r+1)/2 if i//(2*L)!=j//(2*L) else 0))
                       for i,j in combinations(range(z),2))==delta
            S=layer(z,lambda i,j:W[i][j]<=1,1)
            T=layer(z,lambda i,j:W[i][j]<r,1)
            for p in (2,3):
                assert rank_image(S,T,p)==rank_image(T,T,p)==1
                totals["minimum_four_label_tests"]+=1

def test_transfer():
    # A five-edge graph with two independently attached triangles.
    grades={(0,):(2,2),(1,):(2,2),(2,):(2,2),(3,):(2,2),
            (0,1):(2,2),(1,2):(2,2),(2,3):(2,3),(0,3):(2,3),
            (0,2):(3,2),(0,1,2):(3,3),(0,2,3):(4,4)}
    grades2={s:((a+(1 if s in ((0,1),(0,1,2)) else 0)),
                b-(1 if s in ((2,3),(0,3)) else 0))
             for s,(a,b) in grades.items()}
    C,U=3,5
    def supp(x): return tuple(i for i,r in enumerate(x) if r)
    pts=[x for x in product(range(C+1),repeat=4)
         if max(x)==C and supp(x) in grades]
    n=len(pts)
    grid=list(product(range(1,6),repeat=2))
    tables=[]
    for gr in (grades,grades2):
        assert all(leq(gr[s],gr[t]) for s in gr for t in gr if set(s)<=set(t))
        labels=[gr[supp(x)] for x in pts]
        @lru_cache(None)
        def D(i,j,k):
            if i==j: return 0
            return max(C*labels[i][k],C*labels[j][k],U*sup(pts[i],pts[j]))
        for k in range(2):
            check_metric(n,lambda i,j:D(i,j,k))
        tables.append({(i,j,k):D(i,j,k) for i,j in combinations(range(n),2)
                       for k in range(2)})
        for mode in ("tuple","marked"):
            def table(t):
                if (t[0]>=U and (mode=="marked" or t[1]>=U)):
                    return None
                def edge(i,j):
                    if D(i,j,0)>C*t[0]: return False
                    if mode=="tuple": return D(i,j,1)<=C*t[1]
                    return max(labels[i][1],labels[j][1]) <= t[1]
                return layer(n,edge,1)
            sampled={t:table(t) for t in grid}
            source={t:tuple(frozenset(s for s,g in gr.items()
                      if len(s)==j and leq(g,t)) for j in (2,3)) for t in grid}
            for s,t in product(grid,repeat=2):
                if not leq(s,t) or sampled[t] is None: continue
                for p in (2,3):
                    left=rank_image(source[s],source[t],p)
                    right=rank_image(sampled[s],sampled[t],p)
                    assert left==right,(mode,s,t,p,left,right)
                    totals["transfer_image_ranks"]+=1
    assert max(abs(tables[0][e]-tables[1][e]) for e in tables[0])<=C

def test_cubes():
    q=(23,27,31,35)
    for h in (1,2):
        n=7+2*(h-1)
        for u in product(range(3),repeat=4):
            if h==2 and sum(u)%4: continue
            D=[[40 if i!=j else 0 for j in range(n)] for i in range(n)]
            def put(i,j,w): D[i][j]=D[j][i]=w
            for r in range(2):
                put(0,3+r,20)
                put(1+r,3+r,20)
                put(0,5+r,20)
            for k,(r,c) in enumerate(product(range(2),repeat=2)):
                put(1+r,5+c,q[k]-u[k])
                put(3+r,5+c,q[k]+u[k])
            for i in range(7,n):
                for j in range(7): put(i,j,20)
            check_metric(n,lambda i,j:D[i][j])
            levels={s:layer(n,lambda i,j:D[i][j]<=s,h)
                    for s in sorted({19,20}|{x+y*z for x,y in zip(q,u)
                                               for z in (-1,1)})}
            for s,t in product(levels,repeat=2):
                if s>t: continue
                expected=sum(x-y<=s<=t<x+y for x,y in zip(q,u))
                for p in (2,3):
                    observed=rank_image(levels[s],levels[t],p)
                    assert expected==observed,(h,u,s,t,p,observed)
                    totals["cube_image_ranks"]+=1

def test_growth_formula():
    for R in range(13):
        growth=[2*i+1 for i in range(R+2)]
        growth[-1]-=1
        for h in range(1,10):
            assert growth[-1]==2*comb(R+h,h)+comb(R+h,h-1)-1
            totals["ball_recurrences"]+=1
            growth=[sum(growth[:j+1]) for j in range(len(growth))]

def test_small_partner():
    for h in (1,2,3):
        for r in (Q(5,2),Q(3),Q(13,4),Q(5)):
            if h==3 and r>3:
                continue
            C=ceil(r)
            e=r-1
            pts=[x for x in product(range(C+1),repeat=h+1)
                 if 0 in x or C in x]
            n=len(pts)
            def choose(x):
                k=next(i for i,j in enumerate(x) if j==0 or j==C)
                return tuple(x[i] if i==k else 1 for i in range(h+1))
            reps=[pts.index(choose(x)) for x in pts]
            assert len(set(reps))==2*(h+1)
            sig=[C in pts[i] for i in reps]
            @lru_cache(None)
            def D(i,j):
                s=sup(pts[i],pts[j])
                return r if s==C and sig[i]!=sig[j] else min(s,e)
            if n<=65:
                check_metric(n,D)
            for i,j in combinations(range(n),2):
                if sig[i]==sig[j]:
                    assert D(i,j)<=e
                else:
                    assert 1<=D(i,j)<=r
                if D(i,j)<r:
                    assert D(i,reps[j])<r and D(j,reps[i])<r
                    assert D(reps[i],reps[j])<r
                if i in reps and j in reps:
                    assert (D(i,j)==r)==(sup(pts[i],pts[j])==C)
            if h==1:
                S=layer(n,lambda i,j:D(i,j)<=1,h)
                T=layer(n,lambda i,j:D(i,j)<r,h)
                for p in (2,3):
                    assert rank_image(S,T,p)==rank_image(T,T,p)==1
                    totals["small_partner_image_ranks"]+=1
            totals["small_partner_retractions"]+=1

if __name__=="__main__":
    test_growth_formula()
    test_transfer()
    test_shells()
    test_cycles()
    test_cubes()
    test_small_partner()
    for k,v in sorted(totals.items()):
        print(f"{k} = {v}")
    print("PASS")

