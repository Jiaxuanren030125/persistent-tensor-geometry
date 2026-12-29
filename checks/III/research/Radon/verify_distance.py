"""Exact finite checks for Radon-Distance.tex. Run with python -B verify_distance.py."""
from fractions import Fraction as F
from itertools import combinations, product


def difference_tests():
    cases = 0
    pairs = list(combinations(range(4), 2))
    for values in product(range(-1, 3), repeat=8):
        a, b = values[:4], values[4:]
        lhs = (max(a)-min(a)) * (max(b)-min(b))
        rhs = max(abs((a[i]-a[j])*(b[i]-b[j])) for i,j in pairs)
        assert lhs <= 8*rhs
        cases += 1
    return cases


def cyclic_value(P, Q, weights):
    """Four-place contrast and independently computed double centring."""
    n = len(weights)
    W = sum(weights)
    def centred(A):
        rows = [sum(x*w for x,w in zip(row,weights)) for row in A]
        mean = sum(r*w for r,w in zip(rows,weights))
        return [[W*W*x-W*(rows[i]+rows[j])+mean for j,x in enumerate(row)]
                for i,row in enumerate(A)]

    A, B = centred(P), centred(Q)
    via_pairs = sum(weights[i]*weights[j]*A[i][j]*B[i][j]
                    for i,j in product(range(n),repeat=2))
    via_cycle = 0
    for i,j,k,l in product(range(n),repeat=4):
        u = P[i][j]-P[j][k]+P[k][l]-P[l][i]
        v = Q[i][j]-Q[j][k]+Q[k][l]-Q[l][i]
        via_cycle += u*v*weights[i]*weights[j]*weights[k]*weights[l]
    assert via_cycle*W*W == 4*via_pairs
    return F(via_cycle,4*W**4)


def empirical_spikes():
    count = 0
    for n in range(2,33):
        for a in (1,7,2**n):
            P = [[0,a],[a,0]]
            p = F(1,n)
            value = cyclic_value(P,P,[n-1,1])
            assert value == 4*p*p*(1-p)**2*a*a
            count += 1
    return count


def covariance_test():
    count = 0
    for m in range(3,9):
        x = [(i**2-10,(-2)**i) for i in range(m)]
        y = [(i%3,4*i-3, (-3)**(m-i)) for i in range(m)]
        w = [1+(i*i)%7 for i in range(m)]
        W = sum(w)
        def kernel(z):
            return [[sum((a-b)**2 for a,b in zip(r,s)) for r in z] for s in z]
        value = cyclic_value(kernel(x),kernel(y),w)
        cov2 = sum((F(sum(a*b*u for a,b,u in zip(r,s,w)),W)
                    -F(sum(a*u for a,u in zip(r,w))*sum(b*u for b,u in zip(s,w)),W*W))**2
                   for r in zip(*x) for s in zip(*y))
        assert value == 4*cov2
        count += 1
    return count


def triangle(a,b,c,k):
    """a**(1/k) <= b**(1/k)+c**(1/k), exactly for k=1,2,3."""
    if a <= b+c:
        return True
    if k == 2:
        return (a-b-c)**2 <= 4*b*c
    if k == 3:
        return (a-b-c)**3 <= 27*a*b*c
    return False


def metric_tables():
    # The fourth entry in a point is its duplicate index.
    pts = [(0,0,0,0)]+list(product((1,2,3), (0,1), (-1,1), (0,1)))
    cases = 0
    for exponent,rule in [(1,'adjacent'),(2,'signed'),(3,'signed'),
                           (2,'positive'),(3,'positive'),(2,'negative'),(3,'negative')]:
        def dist(x,y):
            if x == y:
                return 0
            a,t,s,_ = x
            b,u,v,_ = y
            power = 2**(2*a*exponent) if a else 0
            if a != b:
                return power + (2**(2*b*exponent) if b else 0)
            if rule == 'positive':
                return 5*power//2
            if rule == 'negative':
                return 3*power//2
            if t == u:
                return 2*power
            sign = -1 if rule == 'adjacent' else s*v
            return 2*power + sign*power//2
        D = [[dist(x,y) for y in pts] for x in pts]
        for i,j,k in product(range(len(pts)),repeat=3):
            assert triangle(D[i][j],D[j][k],D[k][i],exponent)
            cases += 1
    return cases


def anchored_counterexample():
    # Squared powers for the countable anchored example. Duplicate points at
    # each high radius force testing both large and zero diagonal distances.
    pts = [(0,0)]+[(-i,0) for i in range(1,6)]+list(product(range(1,7),(0,1)))
    def sq(x,y):
        if x == y:
            return F(0)
        i,j = x[0],y[0]
        if i>0 and j>0:
            return F(4**i+4**j)
        if i<=0 and j<=0:
            return sum((F(1,-u) if u else 0) for u in (i,j))**2
        h,l = max(i,j),min(i,j)
        return (2**h + max(0,F(1,h)-(F(1,-l) if l else 0)))**2
    D = [[sq(x,y) for y in pts] for x in pts]
    cnt = 0
    for i,j,k in product(range(len(pts)),repeat=3):
        assert triangle(D[i][j],D[j][k],D[k][i],2)
        cnt += 1
    return cnt


def signed_interactions():
    # Central, left, right and zero as four distinct types, with signed
    # interactions or one fixed negative sign. Weighting is uniform here.
    X = [(0,0), (1,1), (1,-1), (2,1), (2,-1), (0,0), (0,0)]
    Y = [(0,0), (1,-1), (1,1), (0,0), (0,0), (2,1), (2,-1)]
    count=0
    for signed in (True,False):
        def residual(a,b):
            if not a[0] or not b[0]:
                return 0
            if a==b:
                return -4
            if a[0]==b[0]:
                return 0
            return a[1]*b[1] if signed else -1
        P = [[residual(x,y) for x in X] for y in X]
        Q = [[residual(x,y) for x in Y] for y in Y]
        signs = []
        for l,c,r in product([3,4],[1,2],[5,6]):
            assert Q[l][c] == P[c][r] == 0
            signs.append(-P[l][c]*Q[c][r])
            count += 1
        assert set(signs) == ({-1,1} if signed else {-1})
        cyclic_value(P,Q,[1,2,2,1,1,1,1])
    # For opposite residuals verify the positive diagonal and divergent
    # negative series coefficients at the first twenty exact scales.
    for n in range(1,21):
        m = w = 2**n
        p = F(1,w)
        assert 4*p*p*w*w/m == F(4,m)
        assert p*p*w*w*(1-F(1,m))/4 >= F(1,8)
        count += 1
    return count


def hilbert_scales():
    cases = 0
    for m in (4,16,64):
        rows = [[(-1)**((i&j).bit_count()) for j in range(m)] for i in range(m)]
        for i,j in product(range(m), repeat=2):
            assert sum(a*b for a,b in zip(rows[i],rows[j])) == int(i==j)*m
            cases += 1
    for n in range(1,41):
        c,l = F(1,4*2**(3*n)), F(1,4*2**n)
        a2,b2,m = 2**(4*n),2**(5*n),2**(4*n)
        assert c*c*a2*a2/m == F(1,16*2**(2*n))
        assert l*l*b2/m == F(1,16*2**n)
        assert c*l*l*a2*b2/m == F(1,64)
        cases += 1
    return cases


def joint_minima():
    cases = 0
    for k in range(1,11):
        cells = [(i,j,(i+3*j+2*k)%7) for i,j in product(range(k+1),repeat=2)]
        for alpha in (1,2):
            diag = sum(p*p*2**(alpha*(i+j)) for i,j,p in cells)
            exact = sum(p*q*2**(alpha*(min(i,a)+min(j,b)))
                        for i,j,p in cells for a,b,q in cells)
            assert diag <= exact <= 36*diag
            cases += 1
    return cases


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    total = 0
    for test in [difference_tests,empirical_spikes,covariance_test,metric_tables,
                 anchored_counterexample,signed_interactions,hilbert_scales,joint_minima]:
        n = test()
        total += n
        print(f"PASS  {n:6}  {test.__name__}")
    print(f"PASS  {total:6}  finite cases across all groups")


if __name__ == '__main__':
    main()
