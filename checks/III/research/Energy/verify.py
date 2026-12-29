"""Finite checks for Energy.tex. Uses only Python's standard library.

Rational checks verify finite examples and algebraic normalizations.
Floating checks probe sharp bounds away from limiting degeneracies.
No finite computation proves a statement about all probability laws.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import cos, exp, expm1, gamma, log1p, pi, sin, sqrt


def check(condition, where):
    if not condition:
        raise AssertionError(where)


def energy_on_log_radii(a, v, same_sign=True):
    # K_a(x,y) divided by (|x||y|)^a, v = |log |x| - log |y||.
    if v == 0 and same_sign:
        return 2.0
    z = exp(-v)
    return exp(-a * v) - exp(a * v) * expm1(
        2 * a * log1p(-z if same_sign else z)
    )


def endpoint():
    # Exact, at a=1/2 on the dyadic sublattice 2^(2j).
    for n in (1, 2, 5, 17, 48):
        p = [Q(1, n * 2**j) for j in range(1, n + 1)]
        r = [4**j for j in range(1, n + 1)]
        check(sum(p) <= 1, "probability")
        check(sum(q * 2**j for j, q in enumerate(p, 1)) == 1, "transport")
        d2 = sum(p[i] * p[j] * (r[i] + r[j] - abs(r[i] - r[j]))
                 for i, j in product(range(n), repeat=2))
        exact = Q(2, n) + Q(4, n*n) * sum(
            Q(n-k, 2**k) for k in range(1, n)
        )
        check(d2 == exact and Q(2, n) <= d2 <= Q(6, n), "dyadic shells")
    for a in (.08, .25, .49, .5, .54, .8, .97):
        for n in (2, 10, 80, 400):
            d2 = 2 / n + 2 / n**2 * sum(
                (n-k) * energy_on_log_radii(a, k * log1p(1))
                for k in range(1, n)
            )
            bound = 2/n * (1 + 1/(2**a - 1) + max(1, 2*a)/(2**(1-a)-1))
            check(2/n <= d2 <= bound, ("endpoint", a, n))


def sharp_constants():
    for a in (.1, .3, .49, .5, .51, .67, .88, .96):
        upper = 2 if a <= .5 else 2*a*gamma(1-a)*gamma(2*a)/gamma(1+a)
        lower = 2 - 2**a
        if a >= .5:
            line_lower = 2 - 2**(2*a - 1)
        else:
            # Partial sum below the exact lower coefficient.
            binom = 1.0
            line_lower = 1.0
            for k in range(1, 4097):
                binom *= (2*a-k+1)/k
                if k % 2 == 0:
                    line_lower -= binom * a / (k-a)
        check(lower <= line_lower <= upper, ("line ordering", a))
        # Equal transformed mass over log-radius intervals of different lengths.
        for n, h in [(1, .1), (10, .5), (50, .05), (128, .4), (500, .2)]:
            radii = [k*h for k in range(n)]
            w = [n] + [2*(n-k) for k in range(1, n)]
            target = sum(c*exp(-a*z) for c, z in zip(w, radii))
            same = sum(c*energy_on_log_radii(a, z) for c, z in zip(w, radii))
            opp = sum(c*energy_on_log_radii(a, z, False) for c, z in zip(w, radii))
            check(line_lower-1e-9 <= (same+opp)/(2*target), ("line lower", a, n))
            check(same <= (upper+1e-9)*target, ("sharp upper", a, n))
        circle_lower = 2 - 4**a * gamma(a+.5)/(sqrt(pi)*gamma(1+a))
        check(lower <= circle_lower <= line_lower + 1e-6, ("circle", a))
        for t in (.01, .1, .3, .6, .8, .95):
            m = sum((1-2*t*cos(2*pi*k/2048)+t*t)**a for k in range(2048))/2048
            check(1-(m-1)/t**(2*a) >= circle_lower-1e-8, ("circle average", a, t))


def critical_log():
    for n in (0, 1, 4, 12, 32, 63):
        # For j <= n use the exact phase modulo 2*pi.
        z = sum(5**j * sin(pi / (2*5**j)) for j in range(n+1))
        check(n+1-1e-12 <= z <= (pi/2)*(n+1), ("critical slope", n))


def persistence():
    # Squared point distance on the repeated cube family is constant
    # off the diagonal. For L=1 the powered-kernel Gram matrix is I+11^t.
    for n, m in ((1, 3), (4, 4), (4, 21)):
        diff = [Q(int(i<n), n)-Q(1, m) for i in range(m)]
        quadratic = sum(diff[i]*diff[j]*(1+(i==j))
                        for i, j in product(range(m), repeat=2))
        check(quadratic == Q(1, n)-Q(1, m), "replication limit")
    for a in (.08, .5, .85):
        for t in (1, 1.5, 2):
            # Order is 0, C+D, C, D and L=1.
            d = [[0, t, 1, 1], [t, 0, 1, 1], [1, 1, 0, t], [1, 1, t, 0]]
            signs = [1, 1, -1, -1]
            d2 = -sum(signs[i]*signs[j]*d[i][j]**a
                      for i, j in product(range(4), repeat=2))/4
            check(abs(d2-(2-t**a)) < 1e-12 and d2 > 0, "additive data")
    e1, e2 = (1, 0), (0, 1)
    line_ranks = lambda u, v: (int(any(u)), int(any(v)))
    determinant = lambda u, v: u[0]*v[1]-v[0]*u[1]
    check(line_ranks(e1, e1) == line_ranks(e1, e2), "individual ranks")
    check((determinant(e1, e1), determinant(e1, e2)) == (0, 1), "sum rank")
    b = [[0, 1], [1, 0]]
    check(dcov(b, b, [1, 1]) == Q(1, 4), "binary covariance")


def oscillations():
    choices = list(product((-3, 0, 2), repeat=4))
    for u, v in product(choices, repeat=2):
        osc = (max(u)-min(u))*(max(v)-min(v))
        b = max(abs((u[i]-u[j])*(v[i]-v[j])) for i, j in combinations(range(4), 2))
        check(osc <= 5*b, "row and column splitting")


def is_power_metric(matrix, power):
    # Values are distances for power 1 and squares for power 2.
    for i, j, k in product(range(len(matrix)), repeat=3):
        a, b, c = matrix[i][j], matrix[i][k], matrix[k][j]
        check(a >= 0 and a == matrix[j][i] and matrix[i][i] == 0, "symmetry")
        if a > b+c:
            check(power == 2 and (a-b-c)**2 <= 4*b*c, "triangle")


def dcov(dx, dy, mass):
    # Primitive integer weights, both expectation formulas evaluated exactly.
    n = len(mass)
    total = sum(mass)

    def centered(d):
        row = [sum(w*x for x, w in zip(r, mass)) for r in d]
        mean = sum(x*w for x, w in zip(row, mass))
        return [[d[i][j]*total**2 - (row[i]+row[j])*total + mean
                 for j in range(n)] for i in range(n)]

    def hat(d, i, j, k, l):
        return d[i][j]-d[j][k]+d[k][l]-d[l][i]

    a, b = centered(dx), centered(dy)
    tilde = Q(sum(mass[i]*mass[j]*a[i][j]*b[i][j]
                  for i, j in product(range(n), repeat=2)), total**6)
    raw = sum(mass[i]*mass[j]*mass[k]*mass[l] * hat(dx, i, j, k, l) *
              hat(dy, i, j, k, l) for i, j, k, l in product(range(n), repeat=4))
    check(tilde == Q(raw, 4*total**4), "hat and tilde")
    return tilde


def sharp_projection():
    # Compute the ratio directly on all four-tuples, with p=1/m.
    x, y = [0, 1, 0], [0, 0, 1]
    def hat(v, i, j, k, l):
        return (abs(v[i]-v[j])-abs(v[j]-v[k])
                + abs(v[k]-v[l])-abs(v[l]-v[i]))
    for m in (3, 8, 25, 1000):
        w = [m-2, 1, 1]
        p = Q(1, m)
        raw = Q(sum(w[i]*w[j]*w[k]*w[l]*abs(hat(x, i, j, k, l)*hat(y, i, j, k, l))
                    for i, j, k, l in product(range(3), repeat=4)), m**4)
        centered = sum(4*w[i]*w[j]*abs((x[i]-p)*(x[j]-p)*(y[i]-p)*(y[j]-p))
                       for i, j in product(range(3), repeat=2)) / m**2
        check(centered / raw == (3-4*p)**2/4, "sharp projection")


def covariance_examples():
    # A bounded dependent perturbation with common Bernoulli marginals.
    pts = list(product((0, 1), repeat=2))
    mats = [[[abs(x[k]-y[k]) for y in pts] for x in pts] for k in range(2)]
    check(dcov(*mats, [3, 1, 1, 3]) == 4*Q(1, 8)**2, "Gaussian contrast")
    for n in (2, 3, 10, 35):
        d = [[0, n*n], [n*n, 0]]
        check(dcov(d, d, [n-1, 1]) == 4*(n-1)**2, "repeated index")
    # Core and tails for the finite-value counterexample at gamma=2.
    pts = [-1, -2, -3, -4, 8, 8, 16, 16, 16]

    def form(f):
        def squared(x, y):
            if x < 0 and y < 0:
                return 4
            if x > 0 and y > 0:
                return x*x+y*y
            return (max(x, y)+f[-1-min(x, y)])**2
        return [[0 if i == j else squared(x, y) for j, y in enumerate(pts)]
                for i, x in enumerate(pts)]

    a, b = form([1, -1, 0, 0]), form([0, 0, 1, -1])
    is_power_metric(a, 2)
    is_power_metric(b, 2)
    dcov(a, b, [15]*4 + [24]*2 + [4]*3)
    # Negative example gamma=2, two levels, the second metric collapses each level.
    levels = [2]*4 + [4]*4
    a = [[0 if i == j else 4*x*x if x == y else x*x+y*y
          for j, y in enumerate(levels)] for i, x in enumerate(levels)]
    b = [[0 if x == y else x*x+y*y for y in levels] for x in levels]
    is_power_metric(a, 2)
    is_power_metric(b, 2)
    check(dcov(a, b, [4]*4+[1]*4) < 0, "negative covariance")
    # At gamma=1 disjoint exceptional edges give a negative shared-index term.
    groups = list("AAAAABBBBBCCCCC")
    def grouped(pair):
        return [[0 if i == j else 1 if {x, y} == set(pair) else 2
                 for j, y in enumerate(groups)] for i, x in enumerate(groups)]
    a, b = grouped("AB"), grouped("AC")
    is_power_metric(a, 1)
    is_power_metric(b, 1)
    dcov(a, b, [1]*len(groups))


if __name__ == "__main__":
    for case in (endpoint, sharp_constants, critical_log, persistence, oscillations, sharp_projection, covariance_examples):
        case()
        print("PASS", case.__name__)

