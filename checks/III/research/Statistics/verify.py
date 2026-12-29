"""Finite audits for Statistics.tex. Run with Python 3.10+ and no extra packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, prod


def rank(columns, prime):
    """Column elimination over a prime field."""
    basis = {}
    for col in columns:
        x = list(col)
        for i in range(len(x)):
            c = x[i] % prime
            if not c:
                continue
            if i not in basis:
                basis[i] = [(t * pow(c, -1, prime)) % prime for t in x]
                break
            x = [(t - c*u) % prime for t, u in zip(x, basis[i])]
    return len(basis)


def matvec(matrix, x, q):
    return tuple(sum(t*col[i] for t, col in zip(x, matrix)) % q
                 for i in range(len(x)))


def hom(A, B, C, q):
    """Dimension of solutions gA = Ag and gB = Cg in m^2 scalar variables."""
    m = len(A)
    def col(i, j):
        def entry(P, Q, u, v):
            return ((u == i) * P[v][j] - (v == j) * Q[i][u]) % q
        return [entry(P, Q, u, v) for P, Q in [(A, A), (B, C)]
                for u, v in product(range(m), repeat=2)]
    return m*m - rank((col(i, j) for i, j in product(range(m), repeat=2)), q)


def tensor(vs):
    return [prod(t) for t in product(*vs)]


def gadgets(q, m):
    """Verify source intersections, powers and all Hom spaces for small m."""
    U = list(product(range(q), repeat=m))
    E = [tuple(int(i == j) for i in range(m)) for j in range(m)]
    A = [tuple((col[i] + (i == j+1)) % q for i in range(m))
         for j, col in enumerate(E)]
    Cs = [(E[-1],) + cols for cols in product(U, repeat=m-1)
          if rank((E[-1],) + cols, q) == m]
    assert len(Cs) == prod(q**m - q**i for i in range(1, m))
    for C, D in product(Cs, repeat=2):
        assert hom(A, C, D, q) == int(C == D)
    for C in Cs:
        zero = U[0]
        def src(x):
            return (x+zero+zero, zero+x+zero, zero+zero+x,
                    x+x+zero, x+zero+x, x+matvec(A,x,q)+matvec(C,x,q))
        spaces = [set(V) for V in zip(*(src(x) for x in U))]
        assert all(len(V & W) == 1 for V, W in combinations(spaces, 2))
        for j in (2, 3):
            cols = (tensor(vs) for basis in zip(*(src(x) for x in E))
                    for vs in product(basis, repeat=j))
            assert rank(cols, q) == 6*m**j
    return len(Cs)**2


def sample(bar, t, z, b):
    lo, hi = bar
    i, j = ceil((lo+t-z)/b), ceil((hi-t-z)/b)
    return (i, j) if i < j else None


def labels(bars, t, z, b):
    return tuple(sorted(el for bar in bars if (el := sample(bar, t, z, b))))


def check_towers():
    """Each coarse eroded interval is obtained by eroding the fine lattice label."""
    count = 0
    for d, factor, mult in [(1,8,4),(2,16,4),(3,32,6),(4,32,4)]:
        v = F(2*d*mult, factor-1)
        assert 1 < v < F(3,2)
        for a in [F(0), F(1,7), F(1,5)]:
            h = F(1)
            b = 2*d*h
            for i in range(6):
                z1 = i*b*factor/6
                z0 = z1 % b
                shift = (z1-z0)/b
                for x,y in combinations(range(-8,17),2):
                    bar = (x*b, y*b)
                    direct = sample(bar, v*factor*h+a, z1, b*factor)
                    fine = sample(bar, v*h+a, z0, b)
                    derived = sample(fine, mult, shift, factor) if fine else None
                    assert direct == derived
                    count += 1
    return count


def check_blocks():
    """Check the disjoint windows and inclusion of every eligible sampled string."""
    count = 0
    for h in [F(1),F(9,8),F(3,2),F(63,32)]:
        b = F(2)
        for K in [1,2,4,8,16,32,64]:
            width = max(1,K//4)
            assert b*width >= K*h/8
            for first in range(width):
                last = width-1
                for n in range(K,2*K):
                    assert last*b >= first*b-h
                    assert last*b+3*K*h/8 <= first*b+(n-1)*b+h
                    count += 1
    return count


def check_coupling():
    """An explicit simultaneous maximum match compared with all permutations."""
    bars = list(combinations(range(5),2))
    barcodes = [tuple(bar for bar, keep in zip(bars, mask) if keep)
                for mask in product([0,1], repeat=len(bars))]
    # Test a chain with a factor of four. Here v=4/3 and l=2.
    h0, v, z = F(1,16), F(4,3), F(1,3)
    levels = [h0*4**j for j in range(3)]
    lbls = [tuple(labels(X, h*v, z % (2*h), 2*h) for h in levels) for X in barcodes]
    for j in range(len(levels)-1):
        hist = {v[j]:v[j+1] for v in lbls}
        assert all(hist[v[j]] == v[j+1] for v in lbls)
    checks = 0
    for seed in range(6):
        n = 6
        ls = [lbls[(seed*33 + 109*i) % len(lbls)] for i in range(n)]
        rs = [lbls[(seed*12 + 79*i) % len(lbls)] for i in range(n)]
        left = set(range(n))
        right = set(range(n))
        pairs = []
        for j in range(len(levels)):
            for x in sorted(left):
                y = next((r for r in sorted(right) if ls[x][j] == rs[r][j]), None)
                if y is not None:
                    left.remove(x)
                    right.remove(y)
                    pairs.append((x,y))
            a, b = Counter(v[j] for v in ls), Counter(v[j] for v in rs)
            assert len(left) == sum((a-b).values())
        pairs.extend(zip(sorted(left), sorted(right)))
        for j in range(len(levels)):
            optimum = min(sum(ls[i][j]!=rs[t][j] for i,t in enumerate(p))
                          for p in permutations(range(n)))
            assert sum(ls[x][j]!=rs[y][j] for x,y in pairs) == optimum
            checks += 1
    return len(barcodes), checks


def shift(x, k):
    return tuple(t+k for t in x)


grid = list(product(range(3), repeat=2))
arrows = [(x,y) for x,y in product(grid, repeat=2)
          if all(u <= v for u,v in zip(x,y))]


def morphisms(X, Y, k):
    """All F_2 natural maps between rank-one rectangle diagrams at integer delay k."""
    sites = [x for x in X if shift(x,k) in Y]
    for bits in product([0,1], repeat=len(sites)):
        f = {x for x,b in zip(sites,bits) if b}
        if all(((x in f) and (shift(y,k) in Y)) == ((y in f) and (x in X))
               for x,y in arrows):
            yield f


def interleaved(X,Y,k):
    def returns(P,f,g):
        return all((shift(x,2*k) in P) == (x in f and shift(x,k) in g) for x in P)
    for f,g in product(morphisms(X,Y,k), morphisms(Y,X,k)):
        if returns(X,f,g) and returns(Y,g,f):
            return True
    return False


def check_rectangles():
    """Compare exact discrete comparisons with rectangle endpoint and extinction costs."""
    boxes = [((a,b,c,d), {(x,y) for x,y in grid if a<=x<b and c<=y<d})
             for (a,b),(c,d) in product(combinations(range(4),2), repeat=2)]
    boxes.append(((0,0,0,0),set()))
    def radius(bounds):
        a,b,c,d = bounds
        return F(min(b-a,d-c),2)
    count = 0
    for (x,X),(y,Y) in product(boxes, repeat=2):
        expected = max(radius(x),radius(y))
        if X and Y:
            expected = min(expected,max(abs(a-b) for a,b in zip(x,y)))
        actual = next(k for k in range(3) if interleaved(X,Y,k))
        assert ceil(expected) == actual
        count += 1
    return count


def check_mixtures():
    """Total variation and signs for small finite supports, using rational arithmetic."""
    m = 4
    for n in range(1,m+1):
        tv = F(0)
        for word in product(range(2*m),repeat=n):
            k = len(set(word))
            null = F(1,(2*m)**n)
            alt = F(comb(2*m-k,m-k),comb(2*m,m)*m**n)
            tv += abs(null-alt)/2
        assert tv <= F(comb(n,2),m)
    vectors = [(i-m, 2*i+1) for i in range(m)]
    average = F(0)
    for signs in product([-1,1],repeat=m):
        square = sum(sum(s*x[j] for s,x in zip(signs,vectors))**2 for j in range(2))
        average += F(square,2**m)
    assert average == sum(x*x+y*y for x,y in vectors)
    return tv, average


def check_exponents():
    """The exponents at the one-dimensional transition satisfy the scaling identities."""
    count = 0
    for i,j,p,k in product(range(1,13),range(8),range(1,7),range(1,9)):
        s,alpha,eta = F(i,8),F(j,8),F(k,4)
        xi = 2*s+alpha
        if xi >= 1:
            beta,theta = 1+alpha/xi,1/xi
        else:
            beta,theta = 2*(1+alpha)/(1+xi),2/(1+xi)
        assert beta+2*s*theta == 2
        assert ((beta+theta/eta <= 2) == (2*s*eta >= 1))
        assert ((eta >= theta*p/beta) == (p/beta <= F(p,2)+s*eta))
        count += 1
    return count



def sparse_calendars():
    """The kept shells project to one another, including the phase shift."""
    count = 0
    for d in (1,2,3,4,5):
        for idx in range(256):
            T, z = F(d*(2*idx+1),512), F(7*d,9)
            kept = []
            for j in range(9):
                h = F(1,2**j)
                t = h + (T-h) % (d*h)
                if t >= 2*h:
                    continue
                b = 2*d*h
                zz = (z+t) % b
                for tc,zc,bc in kept:
                    delta = tc-t
                    assert bc % b == 0 and (zc-delta-zz) % b == (zc+delta-zz) % b == 0
                    count += 1
                kept.append((t,zz,b))
            if d == 1:
                assert len(kept) == 9
    return count


def exact_cost(X,Y):
    """Integrate the 1-D label mismatch by rational affine chambers on [0,4)."""
    if X == Y:
        return F(0)
    # Distinct integer-grid barcodes disagree at every t < 1/8.
    cost = F(2,3)*F(1,8)**2
    cuts = {p for bar in X+Y for p in bar}
    for j in range(-3,1):
        a = F(2)**j
        b = 2*a
        lines = {(F(0),0),(b,0)}
        for x in cuts:
            for u in range(ceil(x/b)-3,ceil(x/b)+3):
                for s in (-1,1):
                    lines.add((x-b*u,s))
        times = {a,2*a}
        for (x,s),(y,r) in combinations(lines,2):
            if s != r and a < (y-x)/(s-r) < 2*a:
                times.add((y-x)/(s-r))
        times = sorted(times)
        for lo,hi in zip(times,times[1:]):
            t = (lo+hi)/2
            levels = sorted({x+s*t for x,s in lines if 0 <= x+s*t <= b})
            for left,right in zip(levels,levels[1:]):
                z = (left+right)/2
                if labels(X,t,z,b)!=labels(Y,t,z,b):
                    cost += (hi-lo)*(right-left)
    return cost


def empirical_check():
    """Check exact one-dimensional costs and the endpoint on small laws."""
    for t in (F(1,2),F(1),F(2)):
        X = ((0,2*t),)
        assert exact_cost(X,()) == F(5,12)*t*t
        assert exact_cost(X*3,X*2) == F(5,12)*t*t
    modules = [(),((0,1),),((0,2),),((0,3),),((1,2),),((3,4),)]
    def dist(X,Y):
        if not X and not Y:
            return F(0)
        cap = max(F(b-a,2) for a,b in X+Y)
        if not X or not Y:
            return cap
        return min(cap,max(abs(a-b) for a,b in zip(X[0],Y[0])))
    H = {(X,Y):exact_cost(X,Y) for X,Y in product(modules,repeat=2)}
    samples = [tuple(modules[i] for i in ids)
               for ids in product(range(len(modules)),repeat=2) if ids[0]<=ids[1]]
    for left,right in product(samples,repeat=2):
        d2 = sum((H[x,y]-H[x,w]/2-H[z,y]/2)/4
                 for (x,z),(w,y) in product(zip(left,right),repeat=2))
        W22 = min(sum(dist(x,y)**2 for x,y in zip(left,p))/2 for p in permutations(right))
        assert (d2 == 0) == (left == right)
        assert d2 >= W22/(54*2)
    return len(samples)**2



def pooled(X,h):
    """Law of the full indexed one-parameter label over a uniform phase at time h."""
    zcuts = sorted({F(0),h} | {x % h for bar in X for x in bar})
    P = Counter()
    for a,b in zip(zcuts,zcuts[1:]):
        P[labels(X,h,(a+b)/2,h)] += (b-a)/h
    return P


def anchors(X,h,v):
    return sum(max(0,ceil((b-v)/h)-ceil((a+v)/h)) for a,b in X)


def cutoff(X,h,l):
    changes = {h*ceil(a/h)-a for a,b in X} | {b % h for a,b in X}
    cuts = sorted({h/8,h/4} | {v for v in changes if h/8<v<h/4})
    threshold = 2**l/h**2
    return sum(8*(b-a)/h for a,b in zip(cuts,cuts[1:])
               if anchors(X,h,(a+b)/2) <= threshold)


def pair_prob(P,Q):
    return sum(v*Q[k] for k,v in P.items())


def lift_inner(P,Q):
    x,y,z = pair_prob(P,P),pair_prob(Q,Q),pair_prob(P,Q)
    value = z*(8-x-y)/(2*(2*x+2*y-x*y))
    kernel = z*(F(1,4)+(1-x/4)*(1-y/4)/(1-(1-x/2)*(1-y/2)))
    assert value == kernel
    assert 2-2*value == ((x-y)**2+(8-x-y)*(x+y-2*z))/(2*(2*x+2*y-x*y))
    return value


def check_lift():
    """Evaluate the Lipschitz Gram matrix including both infinite geometric tails."""
    modules = [(),((0,1),),((0,2),),((0,3),),((1,4),),((0,4),)*3,((0,4),)*8,((0,4),)*32]
    a,b,L,J = 3,8,8,9
    S,T = F(1,2**(2*a)), F(1,2**(2*b))
    # For these integer data the anchors are bounded by 160/h and the cut spacing is 1.
    assert 2**L >= 160 and 2**J >= 160 and 4*F(1,2**J) < F(1,2)
    n = len(modules)
    gram = [[F(int(i==j))*T**J/(1-S)/(1-T) for i in range(n)] for j in range(n)]
    for j in range(J):
        h = F(1,2**j)
        Ps = [pooled(X,h) for X in modules]
        ws = [[cutoff(X,h,l) for l in range(L)] for X in modules]
        for X,P,w in zip(modules,Ps,ws):
            assert sum(P.values()) == lift_inner(P,P) == 1
            nh = 1+anchors(X,h,h/4)
            assert pair_prob(P,P) >= F(1,32*nh)
            assert all(not f or nh<=1+2**l/h**2 for l,f in enumerate(w))
            # Extra erosion between two adjacent dyadic levels.
            push = Counter()
            for label,mass in P.items():
                for bit in (0,1):
                    parent = tuple(sorted(y for x in label if (y:=sample(x,1,F(bit),2))))
                    push[parent] += mass/2
            assert push == pooled(X,2*h)
        for i,k in product(range(n),repeat=2):
            weight = sum(S**l*ws[i][l]*ws[k][l] for l in range(L)) + S**L/(1-S)
            gram[i][k] += T**j*weight*lift_inner(Ps[i],Ps[k])
    assert gram[0][0] == 1/(1-S)/(1-T)
    assert all(gram[i][k]==gram[k][i] for i,k in product(range(n),repeat=2))
    # The fine diagonal tail makes this finite Gram matrix strictly positive definite.
    for i in range(n):
        assert gram[i][i]>0
        for k in range(i+1,n):
            mult = gram[k][i]/gram[i][i]
            for c in range(i,n):
                gram[k][c] -= mult*gram[i][c]
    for X in [((F(1,10), F(17,13)),)*r for r in (1,2,4,8,16)]:
        for j in range(5):
            h = F(1,2**j)
            e = h/200
            Y = tuple((x,y+e) for x,y in X)
            for l in range(5):
                assert abs(cutoff(X,h,l)-cutoff(Y,h,l)) <= 8*e/h
            drop = sum(max(0,b-a-2*(h-e))-max(0,b-a-2*(h+e)) for a,b in X)
            assert drop <= 4*e*anchors(X,h,h/4)
    return n,J


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled.")
    print("Hom pairs checked", sum(gadgets(*x) for x in [(2,2),(2,3),(3,2)]))
    print("Nested label equalities", check_towers())
    print("Block checks", check_blocks())
    print("Barcodes and optimal matching checks", check_coupling())
    print("Ordered grid rectangle pairs", check_rectangles())
    print("Subset TV at n=4 and sign average", check_mixtures())
    print("Exponent identities", check_exponents())
    print("Kept-shell phase checks", sparse_calendars())
    print("Empirical pairs with exact kernel costs", empirical_check())
    print("Lipschitz kernel matrix size and explicit levels", check_lift())
    print("All finite checks passed. No asymptotic or formal proof is claimed.")

