"""Independent rational stress tests for REPORT.md. Run python -B verify.py."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import lcm


def transport(R, g, power, copies):
    """Enumerate all partial matchings, including unmatched real occurrences."""
    left = [(x, R) for x in (0, 0, g) if x < R] * copies
    right = sorted([(x, R+1) for x in (-1, g-1, g-1) if x < R+1] * copies)

    @lru_cache(None)
    def radius(bar):
        return Q(bar[1]-bar[0], 2)

    @lru_cache(None)
    def deletion(bar):
        return 2 * radius(bar)**(power+1) / (power+1)

    @lru_cache(None)
    def pair(i, j):
        distance = abs(Q(sum(i)-sum(j), 2))
        return abs(deletion(i)-deletion(j)) + 2*min(radius(i), radius(j))**power*distance

    @lru_cache(None)
    def solve(m, remaining):
        if not m:
            return sum(map(deletion, remaining), Q(0))
        src = left[m-1]
        costs = [deletion(src) + solve(m-1, remaining)]
        for i, dst in enumerate(remaining):
            if i and dst == remaining[i-1]:
                continue
            costs.append(pair(src, dst) + solve(m-1, remaining[:i]+remaining[i+1:]))
        return min(costs)

    average = sum((2*radius(b)**power for b in left+right), Q(0))/2
    return average/copies, solve(len(left), tuple(right))/copies


def interpolation(R, g):
    """Integrate the three layer lengths at all their breakpoints."""
    def mass(s):
        a = max(0, R+2-2*s)
        c = max(0, R+2-g-2*s)
        return a + max(c, R) + c

    cuts = sorted({Q(0), Q(1)} | {x for x in (Q(R+2, 2), Q(R+2-g, 2), 1-Q(g, 2)) if 0 < x < 1})
    return sum((b-a)*(mass(a)+mass(b))/2 for a, b in zip(cuts, cuts[1:]))


def test_costs():
    total = 0
    for copies in (1, 2, 3, 5):
        for R in (3, Q(13, 4), 32, 2**22):
            for j in range(17):
                g = Q(j, 8)
                A, D = transport(R, g, 1, copies)
                assert D == A-g*(2-g)/4 == interpolation(R, g)
                total += 1
        for i in range(-16, 25):
            R = Q(i, 8)
            A, D = transport(R, 2, 1, copies)
            gap = max(0, -R*(R+2)/4, R*(2-R)/4)
            assert D == A - (3 if R >= 0 else 1)*gap
            assert interpolation(R, 2) == A-gap
            total += 1
        assert transport(3, 2, 2, copies) == (Q(31, 2), Q(89, 6))
        total += 1
    # Simpson's rule is exact on the indicated piecewise quadratic pieces.
    def integrate(f, a, b):
        return Q(b-a, 6)*(f(Q(a)) + 4*f(Q(a+b, 2)) + f(Q(b)))

    edge = sum(integrate(lambda R: interpolation(R, 2), a, b) for a, b in ((-2, 0), (0, 2), (2, 3)))
    seam = 10*integrate(lambda g: transport(5, g, 1, 1)[0]-interpolation(5, g), 0, 2)
    assert edge == Q(89, 6)
    assert seam == Q(10, 3)
    assert seam + 2*(Q(31, 2)-edge) == Q(14, 3)
    print(f"{total} transport cases, tail cost {edge}, total deficit {Q(14, 3)}")


def test_crossings(wide):
    """Maximize the birth-strip overlap, without optimizing any mass term."""
    total = 0
    for h in (Q(1, 9), Q(2, 17), Q(3, 25), Q(5, 41), Q(7, 64), Q(5, 48), Q(1, 16)):
        d = lcm(8, h.denominator)
        step = int(h*d)
        lo, hi = (step, d) if wide else (d//8, 3*d//8)
        for start, end in ((0, -d), (0, d), (2*d, d)):
            dp = {start: 0}
            for count in range(1, (2*d-1)//step+1):
                nxt = {}
                for x, score in dp.items():
                    if count > 1:
                        score += max(0, min(x+step, hi)-max(x, lo))
                    for y in range(x-step, x+step+1):
                        nxt[y] = max(nxt.get(y, -1), score)
                dp = nxt
                if count*step >= d:
                    assert dp[end] <= count*step-d + (hi-lo if start < end else 0)
                    total += 1
    print(f"{total} maximum-overlap cases, wide={wide}, including nonreciprocal delays")


def test_wider_windows():
    L = 2**22
    H = 12*L

    def fibre(x, y):
        assert max(x, y) < H
        active = [i for i in range(6) if x >= i*L and y >= (5-i)*L]
        assert active
        i = active[0]
        return 6 if len(active) > 1 or min(x-i*L, y-(5-i)*L) >= 2 else i

    total = 0
    for h in (Q(1, 9), Q(1, 1024), Q(124, 1000)):
        for s, r, t in product((2, L//4, L-2), (h, Q(1, 2), 1-Q(1, 2**40)), (0, Q(L, 3), L)):
            for i in range(7):
                x, y = (8*L+s, 8*L) if i == 6 else (i*L+s, (5-i)*L)
                assert fibre(x+r-h, y+r-h) == i == fibre(x+r+1, y+r+1)
                for delta in (r+2*t+h, r+2*t+1):
                    assert fibre(x+delta, y+delta) in (i, 6)
                total += 1
    assert fibre(4, 5*L+2) == 6  # r=1 would lose the narrow M source
    assert Q(15, 8)*(4*L-6) > 7*L+2
    assert L*(L-4) - Q(14, 3) > Q(387*L**2+34, 388)
    print(f"{total} widened source or sink tests")


def test_interpolation():
    """Check inclusions in the flags F(U_i) < W_i < V, in units of 1/8."""
    D = 8
    L = 2**22*D
    H = 12*L

    def cuts(s):
        return {H+D-s} | {i*L+u for i in range(6) for u in (s-D, D+s, D-s, 3*D-s)}

    def grade(x, y):
        ids = [i for i in range(6) if min(x-i*L, y-(5-i)*L) >= 0]
        if not ids:
            return (-1, 0)
        i = ids[0]
        return (6, 3) if len(ids)>1 or min(x-i*L, y-(5-i)*L)>=2*D else (i, 1)

    @lru_cache(None)
    def X(x, y, s):
        if max(x, y) >= H+D-s:
            return (-1, 0)
        i, m = grade(x+D-s, y+D-s)
        j, n = grade(x-D+s, y-D+s)
        if m==3 or n==3:
            return (6, 3)
        assert not (m and n) or i==j
        return (j, 2) if n else (i, m)

    def inc(u, v):
        return not u[1] or v[1]==3 or (u[0]==v[0] and u[1]<=v[1])

    cells = covers = 0
    for s, v in product(range(D+1), repeat=2):
        d = abs(s-v)
        a = sorted(cuts(s) | {x-d for x in cuts(v)} | {x-2*d for x in cuts(s)})
        a = [min(a)-1]+a
        for i, j in product(range(len(a)), repeat=2):
            x, y = a[i], a[j]
            u, w, r = X(x, y, s), X(x+d, y+d, v), X(x+2*d, y+2*d, s)
            if u[1] and w[1]:
                assert inc(u, w)
            if u[1] and r[1]:
                assert w[1] and inc(u, w) and inc(w, r)
            for i2, j2 in [(i+1, j), (i, j+1)]:
                if max(i2, j2) >= len(a):
                    continue
                x2, y2 = a[i2], a[j2]
                u2, w2 = X(x2, y2, s), X(x2+d, y2+d, v)
                if u[1] and w2[1]:
                    assert w[1] and u2[1] and inc(u, u2) and inc(w, w2) and inc(u2, w2)
                covers += 1
            cells += 1
    print(f"81 ordered time pairs, {cells} interpolation return cells, {covers} directed covers")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    test_costs()
    test_crossings(False)
    test_crossings(True)
    test_wider_windows()
    test_interpolation()
