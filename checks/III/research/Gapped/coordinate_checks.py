"""Independent finite checks of Sections 5 and 6. No packages, Python 3.10+.
All comparisons here use integers, including enclosures for six distillation scores.
This does not solve large constrained invertibility instances or verify NP hardness.
"""
from itertools import product
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Enable Python assertions.")


def balanced_example():
    # Three-by-three inverse pair from Bjerkevik and Botnan, Example 11.
    A = [[1, 1, 1], [1, 0, 1], [1, 1, 0]]
    B = [[-1, 1, 1], [1, -1, 0], [1, 0, -1]]
    V = range(6)
    d = [[3*(i != j) for j in V] for i in V]
    for i, j in product(range(3), repeat=2):
        assert sum(A[i][k]*B[k][j] for k in range(3)) == int(i == j)
        assert sum(B[i][k]*A[k][j] for k in range(3)) == int(i == j)
        if A[j][i]:
            d[i][j+3] = 1
        if B[i][j]:
            d[j+3][i] = 1
    for k, i, j in product(V, repeat=3):
        d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    h = list(zip(*d))
    P = [h[i] + (3*(i//3),) for i in V]
    Q = [h[i] + (3*(1-i//3),) for i in V]
    assert all(sorted(a) == sorted(b) for a, b in zip(zip(*P), zip(*Q)))
    neighbors = set()
    for i, j in product(V, repeat=2):
        forward = max(y-x for x, y in zip(P[i], Q[j]))
        back = max(x-y for x, y in zip(P[i], Q[j]))
        if i < 3 and j >= 3:
            assert (forward <= 1) == bool(A[j-3][i])
            assert (back <= 1) == bool(B[i][j-3])
        if i in [1, 2] and max(forward, back) < 3:
            neighbors.add(j)
    assert neighbors == {3}
    print("Seven-coordinate balanced example has distance scales 1 and 3")


def variable_gadget():
    # The sign equations force any extra d slot in these two rows to vanish.
    # Exhaust the remaining two-by-three times three-by-two identity over small fields.
    for p in (2, 3, 5):
        values = range(p)
        feasible = set()
        for a, b, c, d, x, y, u, v in product(values, repeat=8):
            if ((a*x+b*u-1) % p or b*v % p or d*u % p or (c*y+d*v-1) % p):
                continue
            feasible.update((r, s) for r, s in product(values, repeat=2)
                            if r*x % p == s*y % p == 0)
        assert feasible == {(r, s) for r, s in product(values, repeat=2) if not r*s}
    print("Sign gadget admits exactly the required row-zero pairs over F2, F3 and F5")


def clone(triples):
    # Fresh occurrences. The two colors are 0 and 1.
    colors, classes, clauses = {}, {}, []
    for triple in triples:
        row = []
        for j, lit in enumerate(triple):
            i = len(colors)+1
            colors[i] = int(j == 2)
            classes.setdefault(abs(lit), []).append(i)
            row.append(i if lit > 0 else -i)
        clauses.append(row)
    occurrences = len(colors)
    for group in classes.values():
        if len(group) == 1:
            continue
        for a, b in zip(group, group[1:]+group[:1]):
            now = a
            while now == a or colors[now] == colors[b]:
                i = len(colors) + 1
                colors[i] = 1-colors[now]
                clauses.append([-now, i])
                now = i
            clauses.append([-now, b])
    assert all(len({colors[abs(x)] for x in row}) == 2 for row in clauses)
    return colors, clauses, occurrences


def construct(triples):
    colors, cs, old = clone(triples)
    signs = [z for i in colors for z in (i, -i)]
    clauses = [('C', i) for i in range(len(cs))]
    core = [0]+signs
    Y0 = core+clauses
    d = "d"
    # Desired supports. These are independent of the geometric orders below.
    a = {0: {d, *signs}}
    b = {0: {d}}
    for s in signs:
        b[s] = {s, ("mid", abs(s))}
        a[s] = b[s] | {d}
    for C, literals in zip(clauses, cs):
        a[C] = {d}
        b[C] = {d, *literals}
    urow = {y: [] for y in Y0}
    ucol = {y: [] for y in Y0}
    for y, z in product(Y0, repeat=2):
        if (y in core and z in core) or y == 0 or y == z:
            continue
        x = ("u", y, z)
        urow[y].append(x)
        ucol[z].append(x)
        a[y].add(x)
        b[z].add(x)
    extra = [("zero", j) for j in range(len(Y0))]
    first = []
    for i in colors:
        first += urow[i] + [i, ("mid", i), -i] + urow[-i]
    for C in clauses:
        first += urow[C]
    first += extra
    N = len(first)+1
    R = N+2
    Y = Y0 + [("extra", j) for j in range(N-len(Y0))]
    P = {x: [j, R-j] for j, x in enumerate(first, 1)}
    P[d] = [R, R]
    Q = {}

    def interval(items, selected):
        indices = [j for j, v in enumerate(items, 1) if v in selected]
        if not indices:
            return (1, 0)
        assert indices == list(range(indices[0], indices[-1]+1))
        return indices[0], indices[-1]

    for y in Y:
        if y == 0 or y not in a:
            Q[y] = [R, R]
            continue
        l, u = interval(first, a[y])
        Q[y] = [R+l, 2*R-u]

    # Orient the red pairs, insert correction blocks at internal and external ends.
    left = {i: i for i in colors}
    outside = {}
    for C, lits in zip(clauses, cs):
        if len(lits) == 3:
            i, j, selected = lits
            left[abs(i)], left[abs(j)] = -i, j
        else:
            selected = next(t for t in lits if abs(t) > old)
        assert selected not in outside
        outside[selected] = ucol[C]
    lists = [[], []]
    for i, side in colors.items():
        s = left[i]
        lists[side] += (outside.get(s, []) + [s] + ucol[s] + [("mid", i)]
                        + ucol[-s] + [-s] + outside.get(-s, []))
    lists[0] += extra
    lists[1] += ucol[0]
    assert set(lists[0]+lists[1]) == set(first)
    assert len(lists[0])+len(lists[1]) == N-1 == len(set(first))
    for slots in lists:
        D = len(slots)
        active = {x: j for j, x in enumerate(slots, 1)}
        for x in P:
            if x == d:
                xy = [R+1, R]
            elif x in active:
                j = active[x]
                xy = [R+1+j, R+1+D+1-j]
            else:
                xy = [int(x in signs), 0]
            P[x] += xy
        for y in Y:
            if y not in b:
                Q[y] += [R, R]
                continue
            l, u = interval(slots, b[y])
            if y == 0:
                assert u in (0, D)
                Q[y] += [R+1, 1+D+1-l if u else 1]
            elif u:
                Q[y] += [1+u, 1+D+1-l]
            else:
                Q[y] += [int(y not in signs), 1]
    assert len(P) == len(Q) == N
    assert all(len(p) == 6 and 0 <= min(p) <= max(p) <= 2*R
               for p in list(P.values()) + list(Q.values()))

    # Verify every allowed AND forbidden slot through threshold bitsets.
    X = list(P)
    allbits = (1 << N)-1
    Xidx = {x: i for i, x in enumerate(X)}
    high, low = [], []
    for j in range(6):
        by_value = [0]*(2*R+1)
        for i, x in enumerate(X):
            by_value[P[x][j]] |= 1 << i
        ascending, descending = {}, {}
        acc = 0
        for v, mask in enumerate(by_value):
            descending[v] = allbits ^ acc
            acc |= mask
            ascending[v] = acc
        high.append(descending)
        low.append(ascending)
    for y in Y:
        if y in a:
            want_a = sum(1 << Xidx[x] for x in a[y])
            want_b = sum(1 << Xidx[x] for x in b[y])
        else:
            want_a = want_b = allbits
        # Repeated free rows have identical criteria, but each is tested here.
        actual_a = actual_b = allbits
        for i, value in enumerate(Q[y]):
            if value > R:
                actual_a &= high[i].get(value-R, 0)
            if value < R:
                actual_b &= low[i].get(value+R, 0)
        assert want_a == actual_a and want_b == actual_b
    return R, list(P.values()) + list(Q.values())


def score_bounds(z, B):
    # t_j = numerator / 2^(128 B). Strip this denominator from all amplitudes.
    U = 1 << (128*B)
    nums = [(U >> (B*(1 << j))) + (1 << j)*z[j]
            - ((1 << (j-1))*z[j-1] if j else 0) for j in range(6)]
    v = [prod(nums[j] if i >> j & 1 else U for j in range(6))
         for i in range(64)]
    assert all(x > y > 0 for x, y in zip(v, v[1:]))
    total = sum(x*x for x in v)
    out = []
    for m in range(1, 7):
        h = (1 << m)-1
        tail = sum(x*x for x in v[h:])
        assert v[h-1]**2 > tail
        a = sum(v[:h]) + isqrt(tail)
        out.append((a*a, (a+1)**2, total << m))
    return out


def chart(R, points):
    B = R.bit_length() + 16
    U = 1 << (128*B)
    base = score_bounds([0]*6, B)
    count = 0
    for z in points:
        scores = score_bounds(z, B)
        for j, ((a, b, d), (u, v, w)) in enumerate(zip(scores, base)):
            # Entire normalized interval U*(F-Fbase)-z lies within [-1/100,1/100].
            e = d*w
            assert 100*(U*(a*w - v*d)-z[j]*e) >= -e
            assert 100*(U*(b*w - u*d)-z[j]*e) <= e
        count += 1
    return count


if __name__ == "__main__":
    balanced_example()
    variable_gadget()
    samples = [
        [(1, -2, 3)],
        [(1, 1, 1), (-1, -1, -1)],
        [(1, -2, 3), (-3, 2, 4), (-4, 1, -1)],
    ]
    for sample in samples:
        R, pts = construct(sample)
        n = R-2
        selected = pts if n <= 50 else [pts[j] for j in (0, 1, n//2, n-1, n, n+3, -1)]
        count = chart(R, selected + [[2*R+1]*6])
        print(f"Order {n} checks all {2*n*n} support slots and {count} exact six-score enclosures")
