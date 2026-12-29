"""Finite independent checks of specific ingredients of RESULT.md, not proof of any theorem.
Run with python verify.py. Python 3.10+, standard library. Costs tested by integer arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from random import Random

rng = Random(2931876)


def square(a, b):
    return sum((x-y)**2 for x, y in zip(a, b))


def close(d1, d2, t):
    # |sqrt(d1)-sqrt(d2)| <= t.
    v = d1+d2-t*t
    return v <= 0 or v*v <= 4*d1*d2


def compatible(X, Y, e, f, tolerance):
    i,j = e
    k,l = f
    return close(square(X[i],X[k]),square(Y[j],Y[l]),tolerance)


def witness(X,Y,relation,tolerance):
    return all(compatible(X,Y,e,f,tolerance) for e,f in combinations(relation,2))


def perfect(sources, targets, accepts):
    # Indexed copies for integer masses. Entries of a returned plan are in original indices.
    fit = [[j for j,y in enumerate(targets) if accepts(x,y)] for x in sources]
    matches = {}
    def place(i,seen):
        for j in fit[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in matches or place(matches[j],seen):
                matches[j] = i
                return True
        return False
    if all(place(i,set()) for i in range(len(sources))):
        return [(sources[i],targets[j]) for j,i in matches.items()]


def test_plane():
    # Data already in the good frame. Exercise constructions for both signs, including
    # independent local reversals and translations. Multiplicity models rational weights.
    g, M, t = F(21,10), F(29,4), 8
    A, K = M+g, 2*(M+2*g)
    assert (40-1)**2 > 4*((2*g)**2+4*A**2)
    assert (48-1)**2 > 4*((2*g)**2+K**2)
    counts = Counter()
    big = 1000000
    for test in range(300):
        pairs = [((x,0),(x,0),1) for x in (0,7*big)]
        for b in range(1,7):
            sign, shift = rng.choice([-1,1]), rng.randrange(-200,201)
            wide = rng.randrange(2)
            for k in range(rng.randrange(4,8)):
                u = b*big+rng.randrange(-5,6)
                v = 7*k+(k%2)*300*wide
                y = u+rng.randrange(-2,3), sign*v+shift+rng.randrange(-2,3)
                mult = 1 if test%2==0 else rng.randrange(1,4)
                pairs.append(((u,v),y,mult))
        pairs.sort()
        X = [x for x,y,a in pairs]
        Y = sorted(y for x,y,a in pairs)
        n = len(X)
        assert len(set(X))==len(set(Y))==n
        true = {i:Y.index(y) for i,(x,y,a) in enumerate(pairs)}
        assert witness(X,Y,true.items(),t)
        assert max(square(x,y) for x,y in combinations(X,2))==(7*big)**2
        source = [i for i,(x,y,a) in enumerate(pairs) for _ in range(a)]
        target = sorted(true[i] for i in source)
        order = range(n)
        gates = [[j for j in order if abs(Y[j][0]-p)<=g*t] for p,h in X]
        wide = {i for i,G in enumerate(gates)
                if max(Y[j][1] for j in G)-min(Y[j][1] for j in G)>K*t}
        counts["wide_rows"] += len(wide)
        counts["narrow_rows"] += n-len(wide)
        def choices(U,V):
            result = {}
            for i,(p,h) in enumerate(U):
                cap = max(v-abs(u-p) for u,v in V)
                for s in (-1,1):
                    envelope = max(s*v-abs(u-p) for u,v in U)
                    val = cap-envelope+s*h
                    result[i,s] = [j for j,(w,h2) in enumerate(V)
                                   if abs(w-p)<=g*t and abs(h2-val)<=A*t]
            return result
        forward, reverse = choices(X,Y), choices(Y,X)
        reps = set()
        forced = {}
        for i,j in true.items():
            sgns = set()
            p,h = X[i]
            a,b = Y[j]
            for k,l in true.items():
                u,v = X[k][0]-p,X[k][1]-h
                w,z = Y[l][0]-a,Y[l][1]-b
                if abs(v)>abs(u)+M*t or abs(z)>abs(w)+M*t:
                    assert v*z
                    sgns.add(1 if v*z>0 else -1)
            assert len(sgns)<=1
            if sgns:
                forced[j] = next(iter(sgns))
            for s in sgns or (-1,1):
                assert j in forward[i,s] and i in reverse[j,s]
                reps.add((i,rng.choice(forward[i,s])))
                reps.add((rng.choice(reverse[j,s]),j))
        assert witness(X,Y,reps,40*t)
        # Sweep possible block boundaries.
        boundaries = {0,n}
        for w in range(1,n):
            if all(not(gates[i][0]<w<=gates[i][-1]) for i in wide):
                boundaries.add(w)
        cuts = sorted(boundaries)
        offset = 0
        plans = []
        for a,b in zip(cuts,cuts[1:]):
            T = [j for j in target if a<=j<b]
            S = source[offset:offset+len(T)]
            offset+=len(T)
            counts["blocks"] += 1
            opts = {}
            if b>a+1:
                assert len({forced[j] for j in range(a,b)})==1
            for sign in (-1,1):
                opts[sign] = perfect(S,T,lambda i,j: j in gates[i] and
                                     (i not in wide or j in forward[i,sign]))
            if all(opts.values()):
                counts["both_signs_available"] += 1
            opt = opts[forced[a] if b>a+1 else 1]
            assert opt is not None
            plans.extend(opt)
        assert sorted(i for i,j in plans)==source and sorted(j for i,j in plans)==target
        assert witness(X,Y,plans,48*t)
        counts["trials"]+=1
        counts["nonuniform_trials"]+=test%2
    return counts


def criterion(parent,x,y):
    D = [a-b for a,b in zip(x,y)]
    cost = [0]*len(D)
    for i in reversed(range(1,len(D))):
        cost[parent[i]] += max(-D[i],0)
        D[parent[i]] += D[i]
    return D[0]==0 and all(a>=w+max(d,0) for a,w,d in zip(x,cost,D))


def test_bags():
    # Independent Hall inequalities for all bag subsets, including empty bag cases.
    counts = Counter()
    for n in range(1,6):
        vectors = list(product(range(3),repeat=n))
        subsets = [set(i for i in range(n) if mask>>i&1) for mask in range(1,1<<n)]
        for p in product(*(range(i) for i in range(1,n))):
            parent = [-1]+list(p)
            counts["rooted_parent_arrays"]+=1
            neigh = [{j for j in range(n) if j in U or parent[j] in U
                     or any(parent[i]==j for i in U)} for U in subsets]
            demand = {x:[sum(x[i] for i in U) for U in subsets] for x in vectors}
            supply = {x:[sum(x[i] for i in U) for U in neigh] for x in vectors}
            for x in vectors:
                for y in vectors:
                    if sum(x)!=sum(y):continue
                    hall = all(a<=b for a,b in zip(demand[x],supply[y]))
                    assert hall==criterion(parent,x,y)
                    counts["equal_total_tests"]+=1
                    counts["feasible"]+=int(hall)
    return counts
def test_hard():
    counts = Counter()
    for g in range(2,10):
        m = 1<<(6*g-1).bit_length()
        def deduct(p,x):
            r=(x-p*(m//2))%m
            return min(g,r,m-r)
        assert (m//2)*(m//2-1)%m == m//2
        assert deduct(1,m//2-1)<=1
        for r in range(m):
            for z in range(m):
                if deduct(1,r-z)<g:
                    assert 3*r//m!=3*z//m
                for pi in (0,1):
                    assert abs(deduct(pi,r)-deduct(1-pi,r+z))<=deduct(1,z)
                    counts["cyclic_identities"]+=1
    # A single subdivided original edge and its two terminal paths form a line of positions.
    g,m,l,q,B = 2,16,4,3,200
    s = 4*q+2
    c = 2*q
    N = s*(2*m+1)
    V = [(v,k,a) for v in range(s) for k in (0,1) for a in range(m)] + [
         (v,2,0) for v in range(s)]
    def loc(v):
        return (2*s+v+1)*B**(l+1)
    outer = {}
    def merge(a,b):
        if b-a==1:return 0
        w=(a+b)//2
        k=1+max(merge(a,w),merge(w,b))
        for i in range(a,w):
            for j in range(w,b):
                outer[i,j] = (loc(s-1)*B**k, a)
        return k
    top = loc(s-1)*B**merge(0,s)
    L = 200*N*g*(top+1)
    def pair(theta,x,y):
        if x==y:return 0,0
        (i,k,u),(j,h,v) = sorted([x,y])
        if i==j:
            if k==2 or h==2:H=loc(i)
            elif k!=h:H=loc(i)//B
            else:
                t=((u^v)&-(u^v)).bit_length()
                H=B**(l-t)*(2 if k==1 and i in {0,s-1} else 1)
            return L*H,0
        H,a=outer[i,j]
        f=0
        if k==2 and i==a:f=g
        if k!=2 and h!=2 and j==i+1:
            if i==c:f=deduct((theta+k+h)%2,v-u)
            elif (k,u)==(h,v):f=g
        return L*H,f
    def dist(theta,x,y):
        d,e=pair(theta,x,y)
        return d-e
    def perm(x):
        i,k,u=x
        return i,k,(u+(m//2-1))%m if k<2 and i>c else u
    assert set(map(perm,V))==set(V)
    changes = Counter()
    for x in V:
        r0 = [dist(0,x,y) for y in V]
        r1 = [dist(1,x,y) for y in V]
        rp = [dist(1,perm(x),perm(y)) for y in V]
        assert sorted(r0)==sorted(r1)==sorted(rp)
        diff = [w-z for w,z in zip(r0,rp)]
        assert sum(diff)==0 and max(map(abs,diff))<=1
        changes.update(diff)
        # Graph connector halves leave equal total unmatched slots per core.
        assert sum(max(0,d) for d in diff)==sum(max(0,-d) for d in diff)
        for power in (1,2):
            for t in (0,1):
                assert sum(pair(t,x,y)[0]**power-dist(t,x,y)**power for y in V)<=L**power
        counts["rows"]+=1
    assert changes[1]==changes[-1]>0
    counts["shifted_distances"] = 2*changes[1]
    # For each possible terminal-free flip check all pairs of labels at each seen position.
    flips = {}
    for k in range(1,q+1):
        for U in combinations(range(s),k):
            for root in U:
                bits = {}
                for i in U:
                    a=i
                    while a-1 in U:a-=1
                    b=i
                    while b+1 in U:b+=1
                    bit = int(a<=c<b and i>c)
                    if a<=root<=b and a<=c<b and root>c:bit^=1
                    bits[i]=bit
                assert not bits[root] and all(not bits[i] for i in U if i in {0,s-1})
                for i,j in product(U,repeat=2):
                    flips[i,j,bits[i],bits[j]]=True
                counts["rooted_position_sets"]+=1
    def flip(x,h):return (x[0],x[1]^h,x[2]) if x[1]<2 else x
    items = [[x for x in V if x[0]==i] for i in range(s)]
    for i,j,h,k in flips:
        for x,y in product(items[i],items[j]):
            assert dist(0,x,y)==dist(1,flip(x,h),flip(y,k))
            counts["flip_distance_tests"]+=1
    return counts


def test_circular():
    # Arbitrary cyclic appurtenance with ties, guaranteed gated bijection, arbitrary
    # designation of wide arcs. Test all shifts and check reservation of all wide rows.
    counts = Counter()
    for trial in range(900):
        n = rng.randrange(5,25)
        L = rng.randint(16,20)*4
        radius = rng.randrange(2,L//8)
        X = sorted(rng.randrange(L) for _ in range(n))
        true_pairs = sorted(((x+rng.randrange(-radius,radius+1))%L,i) for i,x in enumerate(X))
        Y = [y for y,_ in true_pairs]
        true = {i:j for j,(y,i) in enumerate(true_pairs)}
        gates = [{j for j,y in enumerate(Y) if min((y-x)%L,(x-y)%L)<=radius} for x in X]
        wide = [i for i in range(n) if rng.choice([0,1])]
        classes = list(range(n))
        for i in wide:
            C={classes[j] for j in gates[i]}
            classes = [min(C) if j in C else j for j in classes]
        if classes[0]==classes[-1] and len(set(classes))>1:
            counts["wraparound_blocks"]+=1
        def solve(k):
            S = sorted(range(n),key=lambda i:i not in wide)
            return perfect(S,range(n),lambda i,j:j in gates[i] and (i not in wide or j==true[i])
                               and classes[(i+k)%n]==classes[j]) is not None
        feasible = next((k for k in range(n) if solve(k)),None)
        assert feasible is not None
        counts["nonzero_shift_required"]+=int(feasible!=0)
        counts["trials"]+=1
    assert counts["nonzero_shift_required"]>0
    return counts


def test_powers():
    counts = Counter()
    # Exact cost of the flip construction on every simple graph of order five.
    N = 5
    edges = list(combinations(range(N),2))
    for mask in range(1<<len(edges)):
        graph = [e for i,e in enumerate(edges) if mask>>i&1]
        best = len(graph)
        objective = 8*len(graph)
        for bits in product((0,1),repeat=N):
            uncut = sum(bits[i]==bits[j] for i,j in graph)
            errors = sum(2*int((a==b) != ((a^bits[i])!=(b^bits[j]))) for i,j in graph
                         for a,b in product((0,1),repeat=2))
            assert errors==8*uncut
            best=min(best,uncut)
            objective=min(objective,errors)
            counts["colouring_checks"]+=1
        assert 8*best==objective
        counts["graphs"]+=1
    return counts

if __name__=="__main__":
    out = {"planar":test_plane(),"bags":test_bags(),"hierarchy":test_hard(),"circle":test_circular(),"finite_powers":test_powers()}
    print(json.dumps(out,indent=2,sort_keys=True))
