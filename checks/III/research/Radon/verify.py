"""Finite exact checks for Radon.tex. Run with Python 3.10+ without optimization.

No external packages, random numbers, internet, files or shell calls are used.
These checks do not certify the measure theory or any asymptotic theorem.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, floor, prod


def partitions(n):
    """All set partitions as lists of lists in restricted growth order."""
    if n == 0:
        yield []
        return
    for p in partitions(n - 1):
        for i, b in enumerate(p):
            yield p[:i] + [b + [n - 1]] + p[i + 1:]
        yield p + [[n - 1]]


def check_matching():
    """Cross edges may be arbitrary. Ignore same-side diameter constraints.

    Minimizing over these partitions still gives the exact integer defect.
    Adding same-side constraints leaves pairs and singletons feasible.
    """
    cases = 0
    for n in range(1, 5):
        B = n * n
        best = [2 * n] * (1 << B)
        for parts in partitions(2 * n):
            cost = 0
            mask = 0
            for block in parts:
                left = [i for i in block if i < n]
                right = [i - n for i in block if i >= n]
                cost += (len(left) - len(right)) ** 2
                mask |= sum(1 << (n * i + j) for i in left for j in right)
            best[mask] = min(best[mask], cost)
        for i in range(B):
            bit = 1 << i
            for m in range(1 << B):
                if m & bit and best[m ^ bit] < best[m]:
                    best[m] = best[m ^ bit]
        # Every partial matching is contained in a permutation.
        perms = [sum(1 << (n * i + j) for i, j in enumerate(p))
                 for p in permutations(range(n))]
        for mask, cost in enumerate(best):
            matched = max((mask & p).bit_count() for p in perms)
            assert cost == 2 * (n - matched)
            cases += 1
    return cases


def check_weighted():
    """Compute the partition objective directly, with nonuniform rational data."""
    count = 0
    for radii, weight in [([0, 1, 1, 4], [2, 4, 1, 3]),
                          ([1, 1, 2, 2], [4, 3, 2, 1]),
                          ([0, 0, 4], [1, 5, 3]),
                          ([0, 1, 2, 5], [1, 2, 3, 4])]:
        r = radii * 2
        w = weight + [-a for a in weight]
        # Extra copies at zero are allowed as separate signed indices.
        for t in sorted(set([0, *radii])):
            actual = min(
                sum(sum(w[i] for i in block) ** 2 for block in part)
                for part in partitions(len(r))
                if all(len(block) == 1 or max(r[i] for i in block) <= t
                       for block in part)
            )
            assert actual == 2 * sum(a*a for a, s in zip(weight, radii) if s > t)
            count += 1
    return count


def step(d, t):
    """Largest 2**j <= t, scaled by 2d. t is a positive rational."""
    a = F(1)
    while a > t:
        a /= 2
    while a * 2 <= t:
        a *= 2
    return 2 * d * a


def activity_length(a, t, s):
    return min(s, max(F(0), 2 * (a - t)))


def arc_parts(c, length, s):
    """Two half-open interval pieces on the phase circle, after wrapping."""
    l = (c - length / 2) % s
    return [(l, min(l + length, s)), (F(0), max(F(0), l + length - s))]


def overlap(c, e, a, b, t, s):
    P = arc_parts(c, activity_length(a, t, s), s)
    Q = arc_parts(e, activity_length(b, t, s), s)
    return sum(max(0, min(v, y) - max(u, x))
               for u, v in P for x, y in Q)


def best_offset(a, b, d):
    upper = F(1) + F(2, d)
    s0 = F(2*d)
    while (a+b) / s0 < upper / 2:
        s0 /= 2
    while (a+b) / s0 >= upper:
        s0 *= 2
    x = (a+b) / s0
    assert upper / 2 <= x < upper
    return s0 * max(F(1, 2), x - F(2, d))


def check_overlap():
    """Evaluate actual arcs for the single offset selected across dyadic shells."""
    cases = 0
    radii = [F(1, 7), F(1, 3), F(1, 2), F(5, 6), F(1), F(11, 7),
             F(2), F(17, 5), F(7), F(8), F(53, 4)]
    for d in (1, 2, 3, 4, 5, 7, 11, 19, 50):
        for a, b in product(radii, repeat=2):
            if a > b:
                continue
            D = best_offset(a, b, d)
            j = F(1)
            while j > a:
                j /= 2
            while 2*j <= a:
                j *= 2
            # On smaller shells both arcs cover the entire circle.
            while j * (d + 2) >= a:
                s = 2*d*j
                times = {j, (3*j)/2, (19*j)/10, 2*j - j/64}
                # Endpoint and wrap transitions, with exact midpoints.
                for value in (a, b, a - s/2, b - s/2, (a+b-s)/2,
                              (a+b-D % s)/2, (a+b-s+D % s)/2):
                    if j <= value < 2*j:
                        times.add(value)
                knots = sorted(times | {2*j})
                times.update((u+v)/2 for u, v in zip(knots, knots[1:]))
                for t in times:
                    x, y = activity_length(a, t, s), activity_length(b, t, s)
                    assert overlap(F(0), D, a, b, t, s) == max(0, x+y-s)
                    cases += 1
                j /= 2
    return cases


def phase_intervals(cubes, t, s):
    bounds = {F(0), s}
    for c, a in cubes:
        if a > t:
            bounds.update(((c-a+t) % s, (c+a-t) % s))
    bounds = sorted(bounds)
    return [((a+b)/2, b-a) for a, b in zip(bounds, bounds[1:])]


def box_label(c, a, t, s, z):
    """Sampled indexed lattice support of a cube, or None if empty."""
    if a <= t:
        return None
    ranges = tuple((ceil((x - a + t - phase) / s),
                    ceil((x + a - t - phase) / s))
                   for x, phase in zip(c, z))
    return ranges if all(i < j for i, j in ranges) else None


def check_profiles():
    """Integrate the actual squared label discrepancy in the phase variables."""
    count = 0
    for d in (1, 2, 3):
        for radii, weights in [
            ((F(0), F(1,4), F(1), F(1)), (1, 2, 4, 3)),
            ((F(1,3), F(1,2), F(2)), (1, 1, 1)),
            ((F(5,7), F(4,3)), (2, 7))]:
            n = len(radii)
            L = 32*d
            centres = [((2*i + j)*L,) + (F(0),)*(d-1)
                       for j in (0, 1) for i in range(n)]
            costs = [[max(a,b) for b in radii] for a in radii]
            for l in range(1,n+1):
                actual = min(max(costs[i][j] for i,j in zip(left,right))
                             for left in combinations(range(n),l)
                             for right in permutations(range(n),l))
                assert actual == radii[l-1]
            for t in [F(1,9), F(1,4), F(3,8), F(1,2), F(9,16), F(1), F(7,4)]:
                s = step(d, t)
                cells = [phase_intervals([(c[axis], a)
                         for c, a in zip(centres, radii * 2)], t, s)
                         for axis in range(d)]
                total = F(0)
                for box in product(*cells):
                    z = tuple(p[0] for p in box)
                    vol = prod(p[1] for p in box)
                    diff = {}
                    for c, a, w in zip(centres, radii * 2,
                                        weights + tuple(-v for v in weights)):
                        lab = box_label(c, a, t, s, z)
                        diff[lab] = diff.get(lab, 0) + w
                    assert diff.get(None, 0) == 0
                    total += vol * sum(v*v for v in diff.values()) / 2
                    count += 1
                expect = sum(w*w * activity_length(a, t, s)**d
                             for a, w in zip(radii, weights))
                assert total == expect
    return count


def check_even_spacing():
    """For odd sample sizes the lower integer correction is attained in 1D."""
    count = 0
    for n in (1, 3, 5, 7, 11, 17):
        for a in (F(1), F(13,8), F(7,3), F(16,7)):
            b = step(1, a)
            centres = [b*i/n for i in range(n)]
            for k in range(5):
                s = b / 2**k
                for t in (s/2, 5*s/9, 3*s/4, 63*s/64):
                    mu = n*activity_length(a,t,s)/s
                    second = F(0)
                    for z, length in phase_intervals(zip(centres, [a]*n), t, s):
                        Z = sum(box_label((c,), a, t, s, (z,)) is not None
                                for c in centres)
                        assert Z in (floor(mu),ceil(mu))
                        second += length*Z*Z / s
                        count += 1
                    u = mu - floor(mu)
                    assert second == mu*mu + u*(1-u)
    return count

def check_projective():
    """For k=F_7 test all subsets of the ordered lines and all distinct slopes."""
    p = 7
    matrices = [(a,b,c,d) for a,b,c,d in product(range(p), repeat=4)
                if (a*d-b*c) % p]

    def image(matrix, v):
        a, b, c, d = matrix
        x, y = v
        X, Y = (a*x+b*y) % p, (c*x+d*y) % p
        return Y*pow(X, -1, p) % p if X else p

    lines = [(1,0), (0,1)] + [(1,u) for u in range(1,p)]
    I = (1,0,0,1)
    table = [[image(g, v) for v in lines] for g in matrices]
    count = 0
    for i,j in product(range(3, p+1), repeat=2):
        for mask in range(16):
            keep = [k for k in range(4) if (mask >> k) & 1]
            src = [[0,1,2,i][k] for k in keep]
            tgt = [image(I, lines[[0,1,2,j][k]]) for k in keep]
            found = any(all(row[u] == v for u, v in zip(src,tgt)) for row in table)
            assert found == (i == j or mask != 15)
            count += 1
    return count


def integrated_gauges(d, a, bounded):
    """Exact dyadic integrals for A_v(a), G_v(a), V_v(a), including tiny shells."""
    q = d+1
    s = F(1)
    while (2*d+4)*s >= a:
        s /= 2
    assert s <= 1
    G = V = A = (2*d)**d * s**q / (2**q-1)
    while s < a:
        b = 2*d*s
        w = min(1, s**(-d-2)) if bounded else F(1)
        hi = min(2*s,a)
        A += w*b**d * max(0, min(hi, (a-b)/2)-s)
        cut = max(s, min(hi,a-b/2))
        G += w*(b**d * (cut-s) + 2**d * ((a-cut)**q-(a-hi)**q)/q)
        V += w*b**d * (hi-s)
        s *= 2
    return A, G, V


def check_gauges():
    count = 0
    for d in range(1,9):
        q = d+1
        u = F(1,2**q-1)
        c = (2*d)**d * u / (2*d+2)**q
        B = (2*d)**d * (2+u)
        for shell, f in product((F(1,32), F(1,4), F(1), F(2), F(16)),
                                (F(1), F(9,8), F(5,4), F(3,2), F(15,8))):
            a = (2*d+2)*shell*f
            raw = integrated_gauges(d,a,False)
            A, G, V = integrated_gauges(d,a,True)
            assert raw[0] == (2*d)**d * shell**q * (
                u+min(1,(a/shell-2*d-2)/2))
            assert c*a**q <= raw[0] <= raw[1] <= raw[2]
            assert c*min(a,4*d+4)**q <= A <= G <= V <= B
            assert integrated_gauges(d,2*a,False)[0] <= raw[1] <= 2**d*a**q/q
            assert integrated_gauges(d,2*a,True)[0] <= G <= raw[1]
            count += 1
    return count


def check_tails():
    """Check layer cake and the finite arrays by exact sums, for integer p."""
    count = 0
    for p in (1, 2, 3):
        q = 2*p
        for n in range(1, 21):
            a = [2**j for j in range(1,n+1)]
            weights = [F(1, n*x**p) for x in a]
            assert sum(weights) <= 1
            assert sum(w*x**p for w, x in zip(weights,a)) == 1
            J = sum(w*z * min(x,y)**q for w,x in zip(weights,a)
                    for z,y in zip(weights,a))
            integral = sum((t**q-s**q)*sum(w for w,x in zip(weights,a)
                             if x > s)**2 for s,t in zip([0]+a,a))
            assert integral == J <= F(1,n) * (1+F(2,2**p-1))
            count += 1
    return count


def check_deletion():
    """Exhaust all finite samples of replicated equal-radius cubes, n <= 7.

    Normalize G=1. The Gram entry is one for equal positive multiplicities,
    one half for distinct positive ones and zero if either label is zero.
    """
    count = 0
    for n in range(2,8):
        for sample in product(range(4), repeat=n):
            j = max(range(n),key=lambda i:sample[i])
            D = [int(a != 0) for a in sample]
            row = [D[i]*D[j]*(1+int(a == sample[j]))
                   for i,a in enumerate(sample)]
            assert sum(D)-D[j] <= sum(row)-row[j]
            # Compare twice the quadratic form with the count implementation.
            counts = [sample.count(i) for i in range(1,4)]
            twice = sum(D[i]*D[l]*(1+int(u==v))
                        for i,u in enumerate(sample)
                        for l,v in enumerate(sample))
            assert twice == sum(counts)**2 + sum(k*k for k in counts)
            count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that the assertions execute")
    total = 0
    for name, test in [
            ("bipartite graphs through n=4",check_matching),
            ("weighted clique partition thresholds",check_weighted),
            ("two-cube optimal overlap at dyadic phases",check_overlap),
            ("actual indexed profile phase cells",check_profiles),
            ("odd sample phase cells",check_even_spacing),
            ("ordered line tests over F_7",check_projective),
            ("weighted and unweighted gauge tuples",check_gauges),
            ("finite heavy-tail arrays",check_tails),
            ("replicated-cube lists for diagonal removal",check_deletion)]:
        count = test()
        total += count
        print(f"PASS  {count:6}  {name}", flush=True)
    print(f"PASS  {total:6}  finite cases across all groups")


if __name__ == "__main__":
    main()
