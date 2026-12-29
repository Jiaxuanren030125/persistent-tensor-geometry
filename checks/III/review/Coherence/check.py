"""Independent finite tests for the Coherence audit. Run with python -B check.py."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def partite_examples():
    # Complete (r+1)-partite chamber law on parts of sizes 1,2,...,2.
    # Forget the whole singleton value. Count the ones in each other part.
    ratios = []
    for r in range(1, 9):
        pairs = list(combinations(range(r), 2))
        optimum = F(2)
        for one in product(range(3), repeat=r):
            errors = min(sum(one), 2*r-sum(one))
            if not errors:
                continue
            bad = sum(one[i]*(2-one[j])+one[j]*(2-one[i]) for i, j in pairs)
            rho = F(bad, 4*comb(r+1, 2))
            dist = F(errors, 2*(r+1))
            optimum = min(optimum, rho/dist)
        assert optimum == F(r-1, r)
        ratios.append(str(optimum))
    # Three singleton parts. The six lines have only the full relation.
    lines = (1, 2, 4, 8, 16, 31)
    def span(cols):
        s = {0}
        for c in cols:
            s |= {a ^ c for a in s}
        return s
    assert all(len(span(c)) == 32 for c in combinations(lines, 5))
    labels = (0, 1 ^ 8, 1 ^ 8 ^ 2 ^ 16)
    for e, (u,v) in enumerate(((0,1), (1,2), (2,0)), 3):
        assert labels[u] ^ labels[v] in span((lines[u], lines[v], lines[e]))
        assert labels[u] ^ labels[v] not in span((lines[u], lines[v]))
    return ratios


def partite_inequality():
    # Per-block optimization in the audit. Integer coordinates in units of 1/m.
    tests = 0
    for k in range(3, 8):
        r, m = k-1, 4
        for x in product(range(m+1), repeat=k):
            t = sum(x)
            if t <= 1:
                continue
            edge = t*t - sum(a*a for a in x)
            p = x[0]  # worst possible parent mass for the current vector
            if k*p <= t:
                a, b = r*t*t, k*(t-p)
            else:
                a, b = (r-1)*t + k*p, r
            assert edge*b <= a*(t-p)
            assert a >= 2*p*b
            assert a*(k*m-p) <= b*((r-1)*t*m + k*m*m)
            tests += 1
    return tests


def symplectic(l):
    # V is the direct sum of two l-bit vectors. Check the two-graph.
    n = 1 << (2*l)
    def alt(x, y):
        return (((x >> l) & y) ^ ((y >> l) & x)).bit_count() % 2
    # Only low l bits remain after the shift in each summand.
    pairs = list(combinations(range(n), 2))
    orth = [sum((not alt(x,y)) << y for y in range(n)) for x in range(n)]
    assert all((orth[x] ^ orth[y]).bit_count() == n//2 for x,y in pairs)
    deg = Counter()
    ntri = 0
    missed_away = False
    for a,b,c in combinations(range(n), 3):
        bit = alt(a,b) ^ alt(b,c) ^ alt(c,a)
        assert bit == alt(a^c, b^c)
        if not bit:
            deg.update(((a,b), (a,c), (b,c)))
            ntri += 1
        elif a:
            missed_away = True
    assert missed_away and all(deg[p] == n//2 - 2 for p in pairs)
    assert ntri*3 == len(pairs)*(n//2 - 2)
    # Exhaust all potentials after deleting 0, modulo the overall constant.
    if n == 16:
        keep = [(x,y) for x,y in pairs if x]
        z = sum(alt(x,y) << i for i,(x,y) in enumerate(keep))
        stars = [sum((u in e) << i for i,e in enumerate(keep)) for u in range(2,n)]
        best = len(keep)
        for mask in range(1 << len(stars)):
            if mask:
                z ^= stars[(mask & -mask).bit_length()-1]
            best = min(best, z.bit_count())
        assert best == 42
    else:
        best = None
    return n, ntri, best


def fitting():
    # Two-grade module F2^4 -> F2^2 is projection to the last two bits.
    # Matrices are tuples of output column images.
    identity = (1,2,4,8)
    def apply(a,x):
        v = 0
        for i in range(4):
            if x >> i & 1:
                v ^= a[i]
        return v
    tested = completed = 0
    for a in product(range(4),range(4),range(16),range(16)):
        if not (a[2] >> 2 and a[3] >> 2 and (a[2] ^ a[3]) >> 2):
            continue
        v = [apply(a,x) for x in range(16)]
        p = [v[v[v[y]]] for y in v]
        kernel = [i for i,y in enumerate(p) if y == 0]
        image = set(p)
        projection = {i ^ j: i for i,j in product(kernel, image)}
        assert len(projection) == 16
        out = [y ^ projection[i] for i,y in enumerate(v)]
        assert len(set(out)) == 16
        assert all(x >> 2 == y >> 2 for x,y in zip(v,out))
        assert all(out[i] == apply(tuple(out[e] for e in identity),i) for i in range(16))
        tested += 1
        completed += len(set(v)) < 16
    assert (tested,completed) == (1536, 960)
    return tested, completed


def block(j):
    # Margulis graph on side^2 vertices, each replaced by an 8- or 16-cycle.
    size = 1 << j
    k = 8 if j % 2 else 16
    side = 1 << ((j - k.bit_length() + 1)//2)
    assert side*side*k == size
    edges = set()
    def add(i,v):
        edge = (min(i,v),max(i,v))
        assert i != v and edge not in edges
        edges.add(edge)
    for x,y in product(range(side), repeat=2):
        a = (x*side+y)*k
        for i in range(k):
            add(a+i, a+(i+1)%k)
        for p,(u,v) in enumerate(((x+2*y,y),(x,y+2*x),(x+2*y+1,y),(x,y+2*x+1))):
            b = ((u%side)*side+v%side)*k
            add(a+p,b+p+4)
    return edges


def temporal():
    L = 2**13 - 1
    edges = {(i//2,i) for i in range(2,L+1)}
    for j in range(3,13):
        edges |= {(a+2**j,b+2**j) for a,b in block(j)}
    deg = Counter(x for e in edges for x in e)
    assert min(deg) == 1 and max(deg.values()) == 6 and max(deg) == L
    return L, len(edges), max(deg.values())


def mixing_counterexample():
    # Five equal parts and one parity constraint on the chamber.
    m = 10
    counts = [Counter() for _ in range(5)]
    hit = joint = total = 0
    for a in product(range(m), repeat=4):
        t = (*a, -sum(a) % m)
        for i in range(5):
            u = t[:i]+t[i+1:]
            counts[i][u] += 1
            # f specifies vertex (0,0). g predicts it from the remaining four.
            f = i == 0 and t[i] == 0
            g = i == 0 and sum(u) % m == 0
            assert f == g
            hit += f
            joint += f and g
            total += 1
    assert all(len(d) == m**4 and max(d.values()) == 1 for d in counts)
    p = F(hit,total)
    lam = p*p
    rhs_sq = 4*(8*p*p+15*lam*p)*(1+lam)*p
    assert p == F(joint,total) == F(1,5*m) and p*p > rhs_sq
    return p, rhs_sq/(p*p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization.")
    print("Partite minimum ratios", partite_examples())
    print("Block bounds tested", partite_inequality())
    print("Symplectic order, triangles, minimum errors after deletion", symplectic(2), symplectic(3))
    print("Fitting lifts, singular inputs", fitting())
    print("Temporal indices, edges, maximum degree", temporal())
    print("Four-tuple test, actual mean, squared predicted-to-actual ratio", mixing_counterexample())
    print("PASS")
