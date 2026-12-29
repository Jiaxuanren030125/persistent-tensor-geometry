"""Finite exact checks for Global.tex. Python 3.10+, standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, floor, inf
import sys

def simple(lo, hi):
    k = floor(lo)
    if ceil(lo) <= hi:
        return Q(ceil(lo))
    return k + 1 / simple(1 / (hi-k), 1 / (lo-k))

@cache
def site(n, m):
    a = Q(2)**(-n)
    if n < 0 or simple(a*(m-Q(1,4)), a*(m+Q(1,4))).denominator <= 2**(n//2):
        return a*(m+Q(1,2))
    return a*m

@cache
def index(n, x):
    if abs(x) == inf:
        return x
    m = floor(x*Q(2)**n)
    return next(j for j in range(m-1, m+3) if site(n,j) >= x)

def r(n):
    j = (n+1).bit_length()-1
    return Q(1, 2**j*(j+1)*(j+2))

def sites():
    count = 0
    for n in range(11):
        a, B = Q(2)**(-n), 2**(n//2)
        for m in range(-120,121):
            x = site(n,m)
            assert a/2 <= site(n,m+1)-x <= 3*a/2
            lo, hi = a*(m-Q(1,4)), a*(m+Q(1,4))
            den = simple(lo,hi).denominator
            assert den <= a.denominator*4
            for q in range(1,B+1):
                assert min(abs(x-Q(i,q)) for i in (floor(x*q),ceil(x*q))) >= a/4
                if q < den:
                    assert ceil(lo*q) > hi*q
                count += 1
    return count

# A one-dimensional input is a tuple of (birth, death, multiplicity).
def code(bars):
    return tuple(sorted((x,y,c) for (x,y),c in Counter(bars).items()))

@cache
def durations(X, n):
    a = Q(2)**(-n)
    cuts = {x for b,d,c in X for x in (b,d) if abs(x) < inf}
    T = {Q(0), a/4}
    for x in cuts:
        m = floor(x/a)
        T.update(t for j in range(m-2,m+3) if 0 < (t:=abs(x-site(n,j))) < a/4)
    assert len(T) <= 2+len(cuts)
    T = sorted(T)
    D, previous = {}, None
    for l,u in zip(T,T[1:]):
        t, active = (l+u)/2, Counter()
        for b,d,c in X:
            i,j = index(n,b+t), index(n,d-t)
            if i < j:
                active[i,j] += c
        label = tuple(sorted(active.items()))
        assert label == previous or label not in D  # no return after a change
        D[label] = D.get(label,0)+u-l
        previous = label
    assert sum(D.values()) == a/4
    return D

def metrics(X,Y,extra=0):
    cuts = {x for A in (X,Y) for b,d,c in A for x in (b,d) if abs(x)<inf}
    N = 2*(max([1]+[x.denominator for x in cuts])-1).bit_length()+2+extra
    coarse = -(4*ceil(max([1]+list(map(abs,cuts))))).bit_length()-extra
    assert len(durations(X,N)) == len(durations(Y,N)) == 1
    assert (durations(X,N) == durations(Y,N)) == (X == Y)
    a = Q(2)**(-N)
    dup = Q(X != Y)*a/8
    dur = inf if durations(X,coarse)!=durations(Y,coarse) else dup
    ab = Q(X != Y)*a*r(N)/8
    sq = Q(X != Y)*a*a*r(N)/96
    for n in range(coarse+1,N):
        b,c = durations(X,n),durations(Y,n)
        alpha = Q(2)**(-n-2)
        for L in b.keys()|c.keys():
            x,y = b.get(L,Q(0)), c.get(L,Q(0))
            z = abs(x-y)
            dur = max(dur,z/2)
            if n<0:
                continue
            dup = max(dup,z/2)
            ab += (r(n)-r(n+1)/2)*abs(x*x-y*y)/(4*alpha)
            energy = min(x,y)*z*z + z**3/3
            assert energy == (x**3+y**3-min(x,y)**2*(3*max(x,y)-min(x,y)))/3
            assert z**3/3 <= energy <= (x+y)*z*z/2
            sq += (r(n)-r(n+1)/4)*energy/(4*alpha)
    assert dup <= dur and ab <= dup and 4*sq <= ab and ab*ab <= 2*sq <= 2*dup*dup
    return dur,dup,ab,sq

def bottleneck(A,B):
    def pad(X):
        marks = [(x,y) for x,y,c in X for _ in range(c)]
        return marks+[(Q(0),Q(0))]*(2-len(marks))
    def cost(I,J):
        a,b = I
        c,d = J
        return min(max(abs(a-c),abs(b-d)),max((b-a)/2,(d-c)/2))
    a,b = pad(A)
    c,d = pad(B)
    return min(max(cost(a,c),cost(b,d)),max(cost(a,d),cost(b,c)))

def pairs():
    ends = list(map(Q,(-1,Q(-1,3),0,Q(1,2),1,2)))
    bars = list(combinations(ends,2))
    objects = [code(T) for i in range(3) for T in combinations_with_replacement(bars,i)]
    count = 0
    for X,Y in combinations(objects,2):
        dur,dup,ab,sq = metrics(X,Y)
        delta = bottleneck(X,Y)
        C = 1+min(len({x for b,d,c in A for x in (b,d)}) for A in (X,Y))
        u,n = min(1,delta),0
        while Q(2)**(1-n)>=u:
            n += 1
        assert dur<=delta<=32*C*dur and u<=32*C*dup
        assert sq >= u*u*r(n)/(64*C)**2
        if count%113 == 0:
            assert metrics(X,Y,3) == (dur,dup,ab,sq)
        count += 1
    huge = 2**500+27
    tails = [(), ((-inf,inf,huge),), ((Q(0),inf,huge),),
             ((Q(1,5),inf,huge),), ((-inf,Q(0),3),), ((-inf,Q(7),3),)]
    for X,Y in combinations_with_replacement(tails,2):
        a = metrics(X,Y)
        assert a == metrics(X,Y,2)
        assert (a[0]==0) == (X==Y)
        same = X==Y or {X,Y} in ({tails[2],tails[3]},{tails[4],tails[5]})
        assert (a[0]<inf)==same
        count += 1
    return count

# Rows are closed integer boxes after rounding.
def le(x,y):
    return all(a<=b for a,b in zip(x,y))

def antichains(boxes):
    low,high = map(set,zip(*boxes))
    return (tuple(sorted(x for x in low if not any(y!=x and le(y,x) for y in low))),
            tuple(sorted(x for x in high if not any(y!=x and le(x,y) for y in high))))

def parts(boxes):
    rest = set(boxes)
    while rest:
        group = {rest.pop()}
        while adj := {b for b in rest if any(le(b[0],c[1]) or le(c[0],b[1]) for c in group)}:
            group |= adj
            rest -= adj
        yield antichains(group)

def boxes():
    count = 0
    for d,rng in ((2,3),(3,2)):
        grid = list(product(range(rng),repeat=d))
        for mask in range(1,1<<len(grid)):
            S = {p for i,p in enumerate(grid) if mask>>i&1}
            allpairs = {(x,y) for x in S for y in S if le(x,y)}
            if any(le(x,z) and le(z,y) for x,y in allpairs for z in set(grid)-S):
                continue
            assert set(parts(allpairs)) == set(parts((x,x) for x in S))
            count += 1
    assert count == 213
    assert antichains([((-inf,3),(2,inf)),((-4,3),(2,8))]) == (((-inf,3),),((2,inf),))
    U,V = [(-1,Q(7,5)),(Q(7,5),-1)], [(0,3),(3,0),(Q(8,5),Q(8,5))]
    for t,expected in ((Q(1,20),1),(Q(1,5),2)):
        eroded = []
        for x,y in product(U,V):
            lo = tuple(index(0,z+t) for z in x)
            hi = tuple(index(0,z-t)-1 for z in y)
            if le(lo,hi):
                eroded.append((lo,hi))
        assert len(list(parts(eroded))) == expected
    return count+3

def examples():
    for m in (2,3,6,8,15):
        Z = [(-Q(j,m),Q(2)) for j in range(1,2*m+1)]
        X,Y = code(Z+[(Q(0),Q(1))]),code(Z)
        assert metrics(X,Y)[0] <= Q(1,2*m)
    for k in (5,6,7,8):
        h,m = Q(1,k),k*k
        W = [(Q(0),Q(j,2*m)) for j in range(1,m+1)]
        J = (Q(1,2)-h,Q(1,2)+h)
        _,dup,_,sq = metrics(code(W+[J]),code(W+[J,J]))
        a = (r(0)-r(1)/4)*h**3/(6*Q(1,4))
        assert dup == h/2 and a<=sq<=a+Q(1,16*m*m)
    return 9

def profiles():
    for i in range(10):
        X = code([(Q(0),Q(2)**(-i))])
        _,_,_,sq = metrics(X,())
        assert r(i+3)/64**2 <= sq*4**(i+1) <= r(i)/24
        a = Q(2)**(-i)
        windows = [(site(i,j)-a/4,site(i,j)) for j in range(2**i)]
        assert 0<=windows[0][0] and windows[-1][1]<=1
        assert all(u[1]<=v[0] for u,v in zip(windows,windows[1:]))
        assert sum(y-x for x,y in windows)==Q(1,4)
        birth = sum(windows[-1])/2
        h = a/100
        A,B = (durations(code([(x,Q(2))]),i) for x in (birth,birth+h))
        assert A.keys()==B.keys() and len(A)==2
        assert {abs(A[L]-B[L]) for L in A} == {h}
    return 10

def echelon(rows):
    """Rational row reduction. Return nonzero rows and pivot columns."""
    rows = [list(map(Q,row)) for row in rows]
    pivots = []
    for j in range(len(rows[0]) if rows else 0):
        i = len(pivots)
        h = next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if h is None:
            continue
        rows[h],rows[i] = rows[i],rows[h]
        rows[i] = [x/rows[i][j] for x in rows[i]]
        for k in range(len(rows)):
            if k!=i and rows[k][j]:
                rows[k] = [x-rows[k][j]*y for x,y in zip(rows[k],rows[i])]
        pivots.append(j)
    return rows[:len(pivots)],pivots

def hom(A,B):
    """Hom basis on a quiver with two arms 0,1 mapping into the tip 2."""
    unknown = [(v,i,j) for v in range(3) for i,b in enumerate(B)
               for j,a in enumerate(A) if v in a and v in b]
    equations = []
    for v in (0,1):
        for i,b in enumerate(B):
            for j,a in enumerate(A):
                if v in a and 2 in b:
                    equations.append([int(key==(2,i,j))-int(key==(v,i,j)) for key in unknown])
    rows,pivots = echelon(equations)
    for j,key in enumerate(unknown):
        if j not in pivots:
            yield {key:Q(1), **{unknown[p]:-row[j] for row,p in zip(rows,pivots)}}

def trace_pairs():
    types = [(0,),(1,),(2,),(0,2),(1,2),(0,1,2)]
    atoms = [a for n in (1,2) for a in combinations_with_replacement(types,n)]
    count = 0
    for A,B in combinations_with_replacement(atoms,2):
        F,G = list(hom(A,B)),list(hom(B,A))
        # Duplicating the three cells on a common grid changes the trace weights.
        for weights in ((1,1,1),(2,5,7)):
            table = [[sum(weights[v]*value*g.get((v,j,i),0)
                          for (v,i,j),value in f.items()) for g in G] for f in F]
            assert len(echelon(table)[1]) == sum(A.count(t)*B.count(t) for t in types)
            count += 1
    return count

def empirical():
    """Integrate squared average hinge differences by exact linear interpolation."""
    T = [Q(i,3) for i in range(4)]
    vectors = [(1,0,0), (0,1,0), (0,0,1), (Q(1,3),Q(2,3),0),
               (0,Q(1,3),Q(2,3)), (Q(2,3),0,Q(1,3))]
    N = 3
    data = []
    for A in combinations_with_replacement(vectors,N):
        curves = [[sum((max(p[l]-t,0) for p in A),Q(0))/N for t in T] for l in range(3)]
        data.append((A,curves))
    count = bad = 0
    for (A,f),(B,g) in combinations(data,2):
        energy = 0
        for x,y in zip(f,g):
            delta = [a-b for a,b in zip(x,y)]
            e = sum((a*a+a*b+b*b)/9 for a,b in zip(delta,delta[1:]))
            assert e >= abs(delta[0])**3/3
            energy += e
        if not any(all(any(u*v for u,v in zip(p,q)) for p,q in zip(A,permutation))
                   for permutation in permutations(B)):
            C = max(sum(bool(x) for x in p) for p in A)
            assert energy >= Q(1,3*C*C*N**4)
            bad += 1
        count += 1
    return count,bad

def sharp_means():
    count = 0
    for n,m,tail in product((2,4),(2,3,4,7,11),(Q(4),inf)):
        a,N = Q(2)**(-n),2*m-1
        alpha = a/4
        data = Counter()
        for bg in (1,2):
            for long in (False,True):
                for i in range(0 if long else 1,m):
                    vals = [(3*m+i,i),(2*m+i-(not long),m-i-long)]
                    if long:
                        vals.append((i+1,1))
                    vals = [(v,d) for v,d in vals if d]+[(0,0)]
                    X = [(-tail,tail,bg)]
                    t = 0
                    for (v,d),(nextv,_) in zip(vals,vals[1:]):
                        t += alpha*d/m
                        X.append((a/2-t,a/2+t,v-nextv))
                    assert t==alpha
                    for L,b in durations(tuple(X),n).items():
                        data[L,b] += 1 if long==(bg==1) else -1
        residual = [(L,b,k) for (L,b),k in data.items() if k]
        assert len({L for L,b,k in residual})==len(residual)==2*m
        assert all(b==alpha/m and abs(k)==1 for L,b,k in residual)
        assert sum(k*k*b**3 for L,b,k in residual)/(12*alpha*N*N)==alpha**2/(6*m*m*N*N)
        count += 1
    return count

def reference_checks():
    """Optional comparison with the separate variable-dimensional evaluator."""
    import boxed
    from random import Random
    def lists(X):
        return [dict(count=c,boxes=[[[x if x!=-inf else None],[y if y!=inf else None]]])
                for x,y,c in X]
    bars = list(combinations(map(Q,(-2,Q(-1,3),0,Q(2,5),2)),2))
    codes = [code(b) for b in combinations_with_replacement(bars,2)]
    count = 0
    for k,X in enumerate(codes):
        for Y in ((), X, codes[(13*k+5)%len(codes)]):
            out = boxed.compare(1,lists(X),lists(Y))
            assert metrics(X,Y) == tuple(out[z] for z in
                ("duration","bounded_duration","absolute","hilbert_squared"))
            count += 1
    for d in (1,2,3,12,64):
        k = 2**501+11
        lo,hi = [None]*d,[None]*d
        whole = [dict(count=k,boxes=[[lo,hi]])]
        halves = [[lo,[0]+hi[1:]], [[0]+lo[1:],hi]]
        refined = [dict(count=c,boxes=halves) for c in (k-1,1)]
        assert boxed.compare(d,whole,refined)["duration"]==0
        assert boxed.compare(d,whole,[])["duration"]==inf
        for h in (Q(1,13), Q(1,23)):
            A = [dict(count=k,boxes=[[[0]*d,hi]])]
            B = [dict(count=k,boxes=[[[h]*d,hi]])]
            out = boxed.compare(d,A,B)
            assert 0<out["duration"]<=h and 0<out["hilbert_squared"]<=h*h
        count += 4
    a,b,p = [[0,1],[1,2]],[[1,0],[2,1]],[[1,1],[2,2]]
    M,N = [dict(boxes=[a,b,p]),dict(boxes=[p])],[dict(boxes=[a,p]),dict(boxes=[b,p])]
    out = boxed.compare(2,M,N)
    assert out['duration']==Q(1,8) and out['hilbert_squared']==Q(1,192)
    rng = Random(281)
    for d in (2,3,5,9):
        for j in range(5):
            boxes = [[[Q(rng.randint(-4,4),4) for i in range(d)],
                      [2]*d if j%2 else [None]*d] for k in range(4)]
            h = Q(1,7)
            lifted = [[[v if v is None else v+h for v in pt] for pt in b] for b in boxes]
            split = []
            for lo,hi in boxes:
                split.extend([[lo,[Q(3,2)]+hi[1:]],[[Q(3,2)]+lo[1:],hi]])
            x,y,z = ([dict(count=2**57+j,boxes=data)] for data in (boxes,lifted,split))
            out = boxed.compare(d,x,y)
            assert 0<out["duration"]<=h and 0<out["hilbert_squared"]<=h*h
            assert boxed.compare(d,x,z)["duration"]==0
            count += 2
    return count+1

if __name__ == '__main__':
    print("site and denominator checks", sites(), flush=True)
    print("convex support, tail and split checks", boxes(), flush=True)
    print("characteristic-zero Hom trace ranks", trace_pairs(), flush=True)
    print("scale profiles", profiles(), flush=True)
    print("empirical mean tests, including Hall deficiencies", empirical(), flush=True)
    print("sharp one-scale empirical examples", sharp_means(), flush=True)
    print("finite and infinite interval pairs", pairs(), flush=True)
    print("linear cut loss and sharp power examples", examples(), flush=True)
    if "--boxed" in sys.argv:
        print("additional reference evaluator checks", reference_checks(), flush=True)

