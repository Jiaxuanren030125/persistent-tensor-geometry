"""Independent finite regression checks for Primes.tex. Run python -B verify.py.

No external packages or downloaded files are required. A JSON record goes to
stdout. Integers and rationals certify the finite identities. The real-valued
samples describe sizes only. No asymptotic or external theorem is inferred.
"""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import gcd, lcm, log, prod
import json


def primes_of(n):
    assert n > 0
    d, factors = 2, {}
    while d * d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            factors[d] = e
        d += 1 if d == 2 else 2
    if n != 1:
        factors[n] = 1
    return factors


def v(n, p):
    if isinstance(n, Fr):
        return v(n.numerator, p) - v(n.denominator, p)
    assert n
    f = 0
    while n % p == 0:
        f += 1
        n //= p
    return f


def det(A):
    """Fraction-free elimination. Supports integer and rational inputs."""
    n = len(A)
    assert all(len(row) == n for row in A)
    if n == 0:
        return 1
    a = [row[:] for row in A]
    div, sign = 1, 1
    for i in range(n - 1):
        j = next((r for r in range(i, n) if a[r][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for r in range(i + 1, n):
            h = a[r][i]
            for c in range(i + 1, n):
                b = pivot * a[r][c] - h * a[i][c]
                if isinstance(b, int) and isinstance(div, int):
                    assert b % div == 0
                    a[r][c] = b // div
                else:
                    a[r][c] = Fr(b, div)
            a[r][i] = 0
        div = pivot
    return sign * a[-1][-1]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mult(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)]
            for row in A]


def linear(A, a, b):
    return [[c * a + b * (i == j) for j, c in enumerate(row)]
            for i, row in enumerate(A)]


def companion(X, slopes):
    """Matrix of y in B[y]/prod(y-s_i*x) in a triangular monomial basis."""
    n, d = len(X), len(slopes)
    out = [[0] * (n * d) for _ in range(n * d)]
    for i in range((d - 1) * n):
        out[i + n][i] = 1
    # Compute monic relation coefficients directly in the commuting ring B.
    blocks = [eye(n)]
    for s in slopes:
        nxt = [[[0] * n for _ in range(n)] for _ in range(len(blocks) + 1)]
        for j, coeff in enumerate(blocks):
            Xc = mult(X, coeff)
            for r in range(n):
                for c in range(n):
                    nxt[j][r][c] -= s * Xc[r][c]
                    nxt[j + 1][r][c] += coeff[r][c]
        blocks = nxt
    assert blocks[d] == eye(n)
    for h in range(d):
        for i in range(n):
            for j in range(n):
                out[h * n + i][(d - 1) * n + j] = -blocks[h][i][j]
    return out


def closing_matrix(t, fixed, reverse):
    rows = [[(x, 1)] + [(1, y) for y in others] for x, others in zip(t, fixed)]
    if reverse:
        rows = [[(-b, -a) for a, b in row] for row in reversed(rows)]
    X = [[1]]
    for row in rows[:-1]:
        X = companion(X, [Fr(a, b) for a, b in row])
    M = eye(len(X))
    for a, b in rows[-1]:
        M = mult(M, linear(X, a, -b))
    return M


def branches(t, fixed):
    for labels in product(*[(0, *row) for row in fixed]):
        k = prod(x for x, c in zip(t, labels) if not c)
        g = prod(c for c in labels if c)
        yield labels, abs(k-g)


def query(labels, t):
    """Expand every marked-line term separately in a receiving terminal row.

    Coordinates 0,1 denote e_*,d. Consecutive pairs c_i,b_i follow.
    Only all-zero scalar rows are removed, both here and on the extra M block.
    """
    r = 2 + 2 * len(t)
    e = eye(r)
    def add(*args):
        return [sum(row) for row in zip(*args)]
    coords = [e[0] for _ in t]
    rows, marked = [], {}
    for i, fixed in enumerate(labels):
        h = (i + 1) % len(t)
        if fixed:
            rows.append({i: 1, h: -fixed})
            continue
        c, b = e[2 + 2*i:4 + 2*i]
        w = len(coords)
        marked[w] = add(e[1], c)
        coords.extend([add(e[1], c, [t[i] * u for u in b]), e[1], c,
                       add(e[0], c), add(e[0], b)])
        f, z, y, a = w + 1, w + 2, w + 3, w + 4
        rows.extend([{y: 1, i: -1, z: -1}, {w: 1, f: -1, z: -1, a: -1, h: 1}])
    Q = [[row.get(i, 0) * col[j] for i, col in enumerate(coords)]
         for row in rows for j in range(r)]
    Q = [row for row in Q if any(row)]
    assert len(Q) == len(coords)
    # The M summands at input markers vanish except on the varying arms.
    M = [[row.get(i, 0) * col[j] for i, col in marked.items()]
         for row in rows for j in range(r)]
    assert all(set(row) <= {0, 1} and sum(row) <= 1 for row in M)
    if marked:
        assert [list(col).count(1) for col in zip(*M)] == [2] * len(marked)
    return Q


def cyclic():
    families = [
        ((3,), (5,)), ((3, 5), ()), ((11,), (31,)),
        ((), (3, 5), (7,)), ((3,), (5,), (7,)), ((3,), (), (5,), (7,))
    ]
    trials, expanded, checks, assignments = 0, 0, 0, 0
    examples = []
    for fixed in families:
        us = list(product(range(5 if len(fixed) == 2 else 3), repeat=len(fixed)))
        if fixed == ((11,), (31,)):
            us.append((0, 8))
        for powers in us:
            if not any(powers):
                continue
            trials += 1
            t = tuple(1 << z for z in powers)
            bs = list(branches(t, fixed))
            F = prod(b for _, b in bs)
            for labels, d in bs:
                assert abs(det(query(labels, t))) == d
                expanded += 1
            forward, backward = (closing_matrix(t, fixed, k) for k in [False, True])
            d0, d1 = abs(det(forward)), abs(det(backward))
            # The first denominator contains only odd primes and the second only 2.
            assert d0 and d1
            assert Fr(F, d0).denominator == 1 and Fr(F, d0).numerator % 2
            m = Fr(F, d1)
            assert m.denominator == 1 and (m.numerator & (m.numerator - 1)) == 0
            for p, e in primes_of(F).items():
                assert v(d0 if p == 2 else d1, p) == e
                checks += 1
            if len(fixed) == 2 and (powers in [(1,1),(1,2),(3,4)] and
               fixed == ((3,), (5,)) or powers == (0, 8) and fixed == ((11,), (31,))):
                p = {(1, 1): 3, (1, 2): 7, (3, 4): 3, (0, 8): 5}[powers]
                counts = []
                for k in range(1, 4):
                    h = p ** k
                    answers = [x for x in range(h) if
                               (t[0]-x)*(1-fixed[0][0]*x) % h == 0 and
                               (t[1]*x-1)*(x-fixed[1][0]) % h == 0]
                    assignments += h
                    counts.append(len(answers))
                vs = min(v(z, p) for row in backward for z in row if z)
                smith = [vs, v(d1, p)-vs]
                examples.append(dict(fixed=fixed, powers=powers, p=p, F=F,
                                     branches=[b for _, b in bs], counts=counts,
                                     smith_p=smith))
    assert [(a["counts"], a["smith_p"]) for a in examples] == [
        ([1, 1, 0], [0, 2]), ([2, 0, 0], [1, 1]), ([1, 0, 0], [0, 1]),
        ([1, 5, 0], [1, 3])]
    return dict(trials=trials, marked_matrices=expanded, local_determinants=checks,
                assignments=assignments, examples=examples)


def prescribed():
    counts = 0
    for p in (2, 3, 5, 7, 11):
        B, C = next((a,b) for a,b in product(range(p), repeat=2)
                    if all((z*z+a*z+b) % p for z in range(p)))
        for k in range(1, 5):
            for e in range(k+1):
                if e == k:
                    a, b = 0, 0
                elif e % 2:
                    a, b = 0, -p**e
                else:
                    a, b = p**(e//2)*B, p**e*C
                for j in range(1, k+1):
                    assert any((z*z+a*z+b) % (p**j) == 0 for z in range(p**j)) == (j<=e)
                    counts += 1
    return counts
def gram():
    """Every connected SPD integral matrix of orders 1..4 with diagonal <=3."""
    from math import isqrt
    counts = {}
    U = [1, 3]
    while len(U) <= 35:
        U.append(3 * U[-1] - U[-2])
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        total, maximum, equal = 0, 0, 0
        for diag in product(range(1, 4), repeat=n):
            bounds = [isqrt(diag[i]*diag[j]-1) for i, j in edges]
            for coeffs in product(*(range(-b,b+1) for b in bounds)):
                A = [[a * int(i == j) for j in range(n)] for i, a in enumerate(diag)]
                for (i, j), b in zip(edges, coeffs):
                    A[i][j] = A[j][i] = b
                active = {0}
                for _ in range(n-1):
                    active |= {j for i in active for j, a in enumerate(A[i]) if a}
                if len(active) != n:
                    continue
                if any(det([row[:k] for row in A[:k]]) <= 0 for k in range(3,n)):
                    continue
                D = det(A)
                if D <= 0:
                    continue
                assert D <= U[n]
                # The inverse estimate for vectors supported on a single index.
                for i in range(n):
                    minor = [row[:i]+row[i+1:] for j,row in enumerate(A) if j != i]
                    assert det(minor) * U[n] >= U[n-1] * D
                total += 1
                equal += D == U[n]
                maximum = max(maximum, D)
        assert maximum == U[n]
        counts[n] = dict(connected_spd=total, equality=equal, maximum=maximum)
    for n in range(1,36):
        A = [[3*int(i == j) + int(abs(i-j)==1) for j in range(n)] for i in range(n)]
        assert det(A) == U[n]
    return counts


def fibonacci_query(N):
    """Construct a list of signed sparse scalar rows introducing fresh variables."""
    assert N >= 2
    values, rows = [1], []
    def add(i,j=None):
        assert 0 <= i < len(values)
        if j == i:
            j = add(i)
        r = {len(values):1, i:-1}
        s = values[i]
        if j is not None:
            assert 0 <= j < len(values)
            r[j] = -1
            s += values[j]
        rows.append(r)
        values.append(s)
        return len(values)-1

    def group(U):
        if not U:
            return None
        acc = U[0]
        for k in U[1:]:
            acc = add(acc,k)
        return acc

    def scale(i,c):
        assert c>0
        acc=i
        for b in bin(c)[3:]:
            acc = add(acc,acc)
            if b == "1":
                acc = add(acc,i)
        return acc

    add(0)
    while values[-1] <= N:
        add(len(values)-1,len(values)-2)
    t = len(values)-2
    bits = [0]*(t+1)
    rem = N
    for i in range(t,0,-1):
        if values[i] <= rem:
            bits[i] = 1
            rem -= values[i]
    assert rem == 0
    k = max(1, (t.bit_length()-1)//2)
    groups = {}
    for i in range(1, t+1, k):
        pattern = tuple(bits[i:i+k])
        if any(pattern):
            groups.setdefault(pattern,[]).append(i)
    summands = []
    for pattern, indices in groups.items():
        a, b, c, d = 1, 0, 0, 1
        m = n = 0
        for bit in pattern:
            m += bit*a
            n += bit*b
            a,b,c,d = c,d,a+c,b+d
        if m:
            summands.append(scale(group(indices),m))
        if n:
            summands.append(scale(group([i+1 for i in indices]),n))
    z = group(summands)
    assert values[z] == N
    rows.append({z:1})
    assert len(rows) == len(values)
    for i, row in enumerate(rows):
        assert 1 <= len(row) <= 3 and set(row.values()) <= {1,-1}
        residual = sum(values[j]*u for j,u in row.items())
        assert residual == (N if i == len(rows)-1 else 0)
        if i < len(rows)-1:
            assert max(row) == i+1 and row[i+1] == 1
    if len(rows) <= 25:
        A = [[r.get(j,0) for j in range(len(rows))] for r in rows]
        assert abs(det(A)) == N
    return len(rows)


def sparse():
    checks = 0
    for z in range(2, 1025):
        fibonacci_query(z)
        checks += 1
    samples = []
    for n in (2, 4, 8, 16, 32, 64, 128, 256):
        values = [(1 << s)+1 for s in range(1,n+1)]
        Q = lcm(*values)
        r = fibonacci_query(Q)
        checks += 1
        # Independently evaluate the product of even-indexed cyclotomics.
        cyclotomic = {}
        for j in range(1,2*n+1):
            q = (1 << j)-1
            div = prod(cyclotomic[d] for d in range(1,j) if j%d == 0)
            assert q % div == 0
            cyclotomic[j] = q // div
        P = prod(cyclotomic[2*j] for j in range(1,n+1))
        assert P % Q == 0
        samples.append(dict(N=n, lcm_bits=Q.bit_length(), rows=r,
                            rows_over_N_squared=r/(n*n)))
    return dict(exact_checks=checks, examples=samples)


def rank_two():
    """Compare direct tables with the order criterion, including prime two."""
    primes = [x for x in range(2,220) if len(primes_of(x)) == 1 and x in primes_of(x)]
    direct = 0
    admissible = 0
    for b in range(2,12):
        for a in range(1,b):
            if gcd(a,b)!=1:
                continue
            for N in range(1,10):
                for p in primes:
                    mod = p*p
                    cols = [(pow(a,2*i+1,mod),pow(b,2*i+1,mod)) for i in range(N+1)]
                    nondeg = all(x%p and y%p and (x-y)%p for x,y in cols)
                    dets = [x*w-y*z for (x,y),(z,w) in combinations(cols,2)]
                    condition = nondeg and any(c%p == 0 for c in dets) and all(c%mod for c in dets)
                    order = None
                    if a*b%p:
                        order = next((i for i in range(1,2*N+1)
                                      if pow(a,i,p) == pow(b,i,p)),None)
                    by_order = bool(order and order%2 == 0 and
                                    pow(a,order,mod) != pow(b,order,mod) and
                                    (order//2)*p > N)
                    assert condition == by_order
                    admissible += condition
                    direct += 1
    samples = []
    for N in (2,4,8,16,32):
        depths = {}
        for s in range(1,N+1):
            for p,e in primes_of(2**s+1).items():
                depths[p] = max(depths.get(p,0),e)
        assert prod(p**e for p,e in depths.items()) == lcm(*(2**s+1 for s in range(1,N+1)))
        lags = set()
        for p,e in depths.items():
            s = next(s for s in range(1,N+1) if (2**s+1)%p == 0)
            assert (e==1) == ((2**s+1)%(p*p)!=0 and p*s>N)
            if e==1:
                lags.add(s)
        samples.append(dict(N=N, exceptional=len(depths), shallow=sum(z==1 for z in depths.values()),
                            lags=sorted(lags), ratio=sum(log(p) for p,e in depths.items() if e==1)/
                            (N*N*log(2))))
    return dict(tests=direct, admissible=admissible, tables=samples)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print(json.dumps(dict(cyclic=cyclic(), prescribed_depth_tests=prescribed(),
                          connected_gram=gram(), sparse=sparse(), rank_two=rank_two(),
                          scope="Finite checks only. Decimal ratios are descriptive.",
                          result="PASS"), indent=2))
