"""Finite checks for Removal.tex. Python 3.10+, standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod, comb

MOD = 5


def rank(cols):
    """Sparse column elimination over F_5."""
    pivots = {}
    for vector in cols:
        v = {i: x % MOD for i, x in vector.items() if x % MOD}
        while v:
            i = min(v)
            if i not in pivots:
                inv = pow(v[i], -1, MOD)
                pivots[i] = {j: a * inv % MOD for j, a in v.items()}
                break
            a = v[i]
            for j, b in pivots[i].items():
                v[j] = (v.get(j, 0) - a * b) % MOD
                if not v[j]:
                    del v[j]
    return len(pivots)


def lines(lam):
    return ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, lam, 4))


def directions():
    for lam in (2, 3):
        for tri in combinations(lines(lam), 3):
            assert rank(map(lambda x: dict(enumerate(x)), tri)) == 3
    for d in (2, 3):
        for lams in product((2, 3), repeat=d):
            cols = []
            for i in range(5):
                vec = [prod(t) for t in product(*(lines(x)[i] for x in lams))]
                cols.append(dict(enumerate(vec)))
            assert rank(cols) == 5
    # For a block of a natural map the images of marked directions
    # must be in their named lines, or zero when the label differs.
    for a, b, row, col in product((2, 3), (2, 3), range(2), range(2)):
        equations = []
        for t, source in enumerate(lines(a)):
            target = lines(b)[t]
            must_vanish = (t == 0 and not row) or (t == 4 and not col)
            for test in product(range(5), repeat=3):
                if must_vanish or sum(x*y for x, y in zip(test, target)) % MOD == 0:
                    equations.append({3*i+j: test[i]*source[j]
                                      for i, j in product(range(3), repeat=2)})
        assert 9-rank(equations) == int(a == b and row and col)
    print("20 independent triples, 12 tensor lists, 16 natural-map block systems")


def square(n, i, u):
    a = 8*n - 4*i
    return Q(a) + Q(1, 2) - u, Q(64*n*n, a) - Q(1, 2) + u


def geometry():
    for n in range(1, 81):
        marks = [square(n, i, u) for i in range(n) for u in range(2)]
        assert all(1 < x < 20*n-1 and 1 < y < 20*n-1 for x, y in marks)
        for (x, y), (a, b) in zip(marks, marks[1:]):
            assert x-a >= 1 and b-y >= 1
        for i in range(n):
            assert sum(prod(square(n, i, u)) for u in range(2)) == 128*n*n-Q(1, 2)
            # Advancing the decoder by exactly one half merges each pair.
            u, v = marks[2*i]
            seen = [(x, y) for x, y in marks if x >= u-1 and y >= v-1]
            suffix = marks[2*i+1:]
            lower_x = min(x for x, y in suffix)-1
            lower_y = min(y for x, y in suffix)-1
            assert seen == marks[2*i:2*i+2]
            assert all(x >= lower_x and y >= lower_y for x, y in seen)
            for selected in (marks[2*i:2*i+1], marks[:2*i], marks[2*i+1:]):
                if not selected:
                    continue
                tx = min(x for x, _ in selected)-Q(999, 1000)
                ty = min(y for _, y in selected)-Q(999, 1000)
                assert [(x, y) for x, y in marks if x >= tx and y >= ty] == selected
    print("80 sizes checked for paired locations, equal areas, buffered intervals and the half-shift")


def bit_test(A, i, j, noise):
    n = 2
    F, O, big = [], [], []
    # Each arrow has one column for each incident physical cell.
    # A coordinate is (output block, physical cell, direction).
    def add(name, cell, vec, coeffs):
        col = {(b, cell, k): v*c for b, c in enumerate(coeffs)
               for k, v in enumerate(vec) if v*c}
        big.append(col)
        if name == "F":
            F.append({t: x for t, x in col.items() if t[0] < 2})
        else:
            O.append(col)
    coeffs = ((1, 1, 1), (1, 2, 0), (1, 4, 0), (-1, 0, 0), (0, -1, 0))
    for r, c in product(range(2*n), repeat=2):
        cell = r*(2*n)+c
        lam = 2 if A[(r//2)*n+c//2] ^ (r % 2) ^ (c % 2) else 3
        for t, v in enumerate(lines(lam)):
            if t in (1, 2, 3) or (t == 0 and r == 2*i) or (t == 4 and c == 2*j):
                add("F", cell, v, coeffs[t])
            if t in (1, 2) or (t == 0 and r != 2*i) or (t == 4 and c != 2*j):
                add("O", cell, v, (0, 0, 1))
    if noise:
        for cc in coeffs:
            add("F", -1, (1,), cc)
        for _ in range(6):
            add("O", -1, (1,), (0, 0, 1))
    f = rank(F)
    assert rank(big)-f-rank(O) == A[n*i+j]
    if not noise:
        assert len(F)-f == A[n*i+j]
    else:
        # Without the quotient a common interval makes every bit positive.
        assert rank(big[:len(big)-6])-rank(O[:-6])-f == A[n*i+j]+1


def profiles(n):
    k = n//2
    intervals = [(2*i+1, 2*(n-k+i)) for i in range(k)]
    intervals.append((2*k+(n % 2), 2*n-1))
    return [tuple(int(a <= t <= b) for a, b in intervals) for t in range(2*n)]


def incidence(p):
    return [Counter({p[2*i]: 1, p[2*i+1]: -1}) if p[2*i] != p[2*i+1] else {}
            for i in range(len(p)//2)]


def table(A, rows, cols):
    n = len(rows)//2
    return Counter((rows[r], cols[c]) for r, c in product(range(2*n), repeat=2)
                   if A[(r//2)*n+c//2] ^ (r % 2) ^ (c % 2))


def reconstruction():
    for A in product(range(2), repeat=4):
        for i, j, noise in product(range(2), repeat=3):
            bit_test(A, i, j, noise)
    for n in range(1, 101):
        assert rank(incidence(profiles(n))) == n
    for n in range(1, 4):
        p = profiles(n)
        r = incidence(p)
        base = table([0]*(n*n), p, p)
        seen = set()
        for A in product(range(2), repeat=n*n):
            cnt = table(A, p, p)
            key = frozenset(cnt.items())
            assert key not in seen
            seen.add(key)
            check = base.copy()
            for i, j in product(range(n), repeat=2):
                for u, d in r[i].items():
                    for v, e in r[j].items():
                        check[u, v] += d*e*A[i*n+j]
            assert cnt == check
    intervals = [tuple(int(a <= i <= b) for i in range(4))
                 for a in range(4) for b in range(a, 4)]
    for x, y in product(intervals, repeat=2):
        seen = {}
        for A in product(range(2), repeat=4):
            key = tuple(A[2*i+j] for i, j in product(range(2), repeat=2)
                        if x[2*i] != x[2*i+1] and y[2*j] != y[2*j+1])
            cnt = table(A, x, y)
            assert seen.setdefault(key, cnt) == cnt
    print("128 block-rank tests, 100 full-rank designs, 530 tables, 1600 locality checks")



def frame_and_propagation():
    S = [[int(i != j) if i < 32 or j < 59 else ((i-32) >> (63-j)) & 1
          for j in range(64)] for i in range(64)]
    for a in (S, list(zip(*S))):
        assert len(set(map(tuple, a))) == 64
        assert min(map(sum, a)) >= 48
        assert min(sum(r[:32]) for r in a) >= 31
    assert len({tuple(r[59:]) for r in S[32:]}) == 32
    K = (1, 0, 1, 1)
    for b, d, x, y in product(range(2), repeat=4):
        panels = ((1, b, 1, 1), (1, 0, 1, d), (b, x, 1, 1), (y, d, 1, 1))
        assert (K not in panels) == (b == x == 1 and d == y == 0)
    print("64 by 64 frame, all 16 propagation assignments")


def tree(h, row):
    """Compressed physical order with keys (depth, sign, index)."""
    marks = {}
    def add(i, s, p):
        nonlocal cursor
        marks[i, s, p] = (cursor, 1 << (h-i))
        cursor += 1 << (h-i)
    def visit(i, p):
        if i == h:
            add(i, 0, p)
        else:
            add(i, -1 if row else 1, p)
            visit(i+1, 2*p)
            visit(i+1, 2*p+1)
            add(i, 1 if row else -1, p)
    cursor = 0
    visit(0, 0)
    assert cursor == (2*h+1) << h
    return marks


def bodies(h, cut=None, dummy=False, erased=False):
    R, C = tree(h, True), tree(h, False)
    m = 1 << h
    def key(i, s, p):
        return i, s if i < h else 0, p
    def val(row, col):
        i, s, p = row
        j, d, q = col
        if (s and d and s != d) or i-j not in (0, 1):
            return 0
        a = p >> (i-j)
        strict = d == -1 or (cut is not None and j >= cut)
        return int(a < q if strict else a <= q)
    # Use all admissible bodies, without assuming the terminal location.
    witnesses = Counter()
    for i in range(1, h+1):
        for s in (-1, 1):
            child = [key(i, s, p) for p in range(1 << i)]
            parent = [key(i-1, s, q) for q in range(1 << (i-1))]
            for p, a, b in product(child, parent, parent):
                x, y = (p, a) if s == 1 else (a, p)
                assert R[x][0] >= R[y][0] or val(x, b) >= val(y, b)
            if (s == 1 and i == cut) or (erased and i == h and s == -1):
                continue
            for p, q, b in product(child, child, parent):
                if p[2] % 2 != q[2] % 2:
                    continue
                x, y = (b, q) if s == 1 else (q, b)
                if C[x][0] >= C[y][0]:
                    continue
                if dummy and any(t[:2] == (h-1, -1) for t in (x, y)):
                    continue
                if val(p, x) == 1 and val(p, y) == 0:
                    witnesses[i, s, p[2], q[2], b[2]] += R[p][1]*C[x][1]*C[y][1]
    if cut is None and not dummy and not erased:
        assert witnesses == {(h, -1, p, p, p//2): 2 for p in range(m)}
        assert sum(witnesses.values())*m**129 == 2*m**130
    else:
        assert not witnesses
    if cut:
        deltas = []
        for c in C:
            def orig(r):
                i, s, p = r
                j, d, q = c
                if (s and d and s != d) or i-j not in (0, 1):
                    return 0
                z = p >> (i-j)
                return int(z < q if d == -1 else z <= q)
            count = sum(R[r][1] for r in R if orig(r) != val(r, c))
            assert count*(1 << cut) <= 2*m
            deltas.append(count*C[c][1])
        assert sum(deltas)*(1 << cut) <= 4*m*m


def positions(h):
    m = 1 << h
    R = tree(h, True)
    w = [(2*j+1) << j for j in range(h+1)]
    b = 2*m-2
    def addr(mask):
        return sum(w[j] for j in range(h) if mask >> j & 1)
    offsets = [addr(mask) for mask in range(m)]
    assert len(set(offsets)) == m and max(offsets) < w[h]
    for p, a in enumerate(offsets):
        assert b+a == R[h, 0, p][0]
    for j in range(h):
        # Difference histogram counts the overlap for every translate.
        U = [x for (i, s, p), (z, n) in R.items()
             if i == h-j and s <= 0 for x in range(z, z+n)]
        assert len(U) == m
        hist = Counter(x-y for x in U for y in U if x-y >= 1 << j)
        assert max(hist.values(), default=0) <= m//2
    for ell in {h, h-(h.bit_length()-1)}:
        E = sum(1 << t for t in range(0, ell, 2))
        F = m-1-E
        targets = {b + addr(E | (mask & F)) for mask in range(m)}
        grids = []
        for j in range(h+1):
            sums = {b+addr(E | ((mask & F) >> j << j)) for mask in range(m)}
            grid = set()
            for z in sums:
                lo = max(0, z-w[j])
                hi = min(2*w[h]-1, z+2*w[j])
                first = (lo+(1 << j)-1) >> j << j
                grid.update(range(first, hi+1, 1 << j))
            grids.append(grid)
        for digits, a in enumerate(offsets):
            p = E & ~digits
            assert a+R[h, 0, p][0] in targets
            for j in range(h+1):
                for s in ((-1, 1) if j else (0,)):
                    x, n = R[h-j, s, p >> j]
                    assert any(u in grids[j] for u in range(x+a, x+a+n))
    return m


def occupancy(k):
    # Compare exact transcript likelihood ratios, including singular outcomes.
    M, Z, U = k-1, k, 2*k-1
    for q in range(U+1):
        no, yes = Counter(), Counter()
        for pos in permutations(range(U), M):
            raw = [0]*U
            for label, i in enumerate(pos, 1):
                raw[i] = label
            no[tuple(raw[:q])] += 1
            for erase in range(1, M+1):
                yes[tuple(v if v != erase else 0 for v in raw[:q])] += 1
        for seen, count in no.items():
            x = M-sum(v > 0 for v in seen)
            assert Q(yes[seen], M*count) == Q(x*(Z+1), M*(U-q-x+1))


def triples():
    m = 4
    for r in range(m+1):
        for c in range(2*m+1):
            total = 0
            for rows in combinations(range(m), r):
                for cols in combinations(range(2*m), c):
                    total += sum(p in cols and (m+2*(p//2)+s) in cols
                                 for p in rows for s in range(2))
            assert Q(total, comb(m, r)*comb(2*m, c)) == Q(r*c*(c-1), m*(2*m-1))



def compress(A):
    A = [r for i, r in enumerate(A) if i == 0 or r != A[i-1]]
    keep = [j for j in range(len(A[0]))
            if j == 0 or any(row[j] != row[j-1] for row in A)]
    return tuple(tuple(row[j] for j in keep) for row in A)


def has(A, H):
    for R in combinations(range(len(A)), len(H)):
        for C in combinations(range(len(A[0])), len(H[0])):
            if all(A[x][y] == H[i][j] for i, x in enumerate(R) for j, y in enumerate(C)):
                return True
    return False


def rectangles():
    # All compressed patterns through size 3 by 3 against 2 by 2 hosts.
    cases = 0
    for cells in product(range(2), repeat=4):
        A = (cells[:2], cells[2:])
        B = tuple(tuple(A[x//3][y//3] for y in range(6)) for x in range(6))
        for a, b in product(range(1, 4), repeat=2):
            for bits in product(range(2), repeat=a*b):
                H = tuple(bits[i*b:(i+1)*b] for i in range(a))
                assert has(A, compress(H)) == has(B, H)
                cases += 1
    for n in (8, 16, 31, 40):
        for k in range(n//8+1):
            for x in range(2*n):
                hits = Counter(min(n-1-v, max(u, u+x-s))
                               for s, u, v in product(range(n), range(k+1), range(k+1)))
                bound = Q(1, n)+Q(2, k+1)
                assert Q(max(hits.values()), sum(hits.values())) <= bound
    # A grade splitting two labels starts at a second and ends at a first.
    # Under every such observation list, constant columns cancel.
    n = 4
    paired = [(2*i+1, 2*j) for i, j in combinations(range(n), 2)]
    for mask in range(1 << len(paired)):
        rho = [tuple(a <= x <= b for k, (a, b) in enumerate(paired) if mask >> k & 1)
               for x in range(2*n)]
        assert Counter(rho[::2]) == Counter(rho[1::2])
    print(f"{cases} repetition cases, exact trimming marginals, 64 paired families")



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization flags.")
    directions()
    geometry()
    reconstruction()
    frame_and_propagation()
    nc = 0
    for h in range(1, 6):
        bodies(h)
        bodies(h, dummy=True)
        bodies(h, erased=True)
        for t in range(1, h+1):
            bodies(h, cut=t)
        nc += 3+h
    print(f"{nc} exhaustive compressed body censuses, including 15 distinct cuts")
    N = sum(positions(h) for h in range(1, 10))
    print(f"{N} translations for both digit partitions and the height grids")
    for k in range(2, 6):
        occupancy(k)
    triples()
    rectangles()
    print("Slot likelihoods K=2..5 and all 4096 axis samples for four leaves")
    print("PASS. These finite checks are not a proof of the asymptotic results.")

