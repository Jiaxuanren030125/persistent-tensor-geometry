"""Finite diagnostics for the orbit and reduced counts. Python 3, standard library."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


# A map on F_2^2 is a pair of columns encoded in two-bit integers.
MATS = tuple(product(range(4), repeat=2))


def apply(a, x):
    return (a[0] if x & 1 else 0) ^ (a[1] if x & 2 else 0)


def compose(a, b):
    return apply(a, b[0]), apply(a, b[1])


def rank(columns):
    return (len({0, *columns, columns[0] ^ columns[1]})).bit_length() - 1


def joint_rank(a, b):
    return rank(tuple(x | (y << 2) for x, y in zip(a, b)))


def union_rank(a, b):
    return (len({apply(a, x) ^ apply(b, y)
                 for x in range(4) for y in range(4)})).bit_length() - 1


def reduced_square():
    # Two successive time slices of a single arrow. The reduced source
    # and target have equal dimension here, with common vertical rank.
    count = 0
    signatures = defaultdict(set)
    for a, b, left, right in product(MATS, repeat=4):
        c = compose(b, left)
        if c != compose(right, a):
            continue
        before, after, through = rank(a), rank(b), rank(c)
        source_births, target_deaths = after - through, before - through
        assert source_births <= 2 - rank(left)
        assert target_deaths <= 2 - rank(right)
        # K is the kernel on the source, Q the cokernel on the target.
        source_deaths, target_births = before-through, after-through
        k_rank = joint_rank(a, left) - before
        q_rank = union_rank(b, right) - after
        assert 2-after-k_rank <= 2-rank(left)-source_births+source_deaths
        assert 2-before-q_rank <= 2-rank(right)-target_deaths+target_births
        assert 2-before-k_rank <= 2-rank(left)
        assert 2-after-q_rank <= 2-rank(right)
        charge = source_births + target_deaths
        assert bool(charge) == (before != after or before != through)
        signatures[before, after].add(charge)
        count += 1
    for values in signatures.values():
        for x, y in product(values, repeat=2):
            assert x + y != 1
    return count


def event_count():
    # Abstract aggregate transport data, including cases with different
    # source and target dimensions and multiple incident arrows.
    signatures = defaultdict(set)
    for sb, sd, tb, td in product(range(5), repeat=4):
        if (td == 0 and sd) or (sb == 0 and tb):
            continue
        charge = sb + td
        assert charge > 0 or not (sd or tb)
        signatures[sb - sd, tb - td].add(charge)
    count = 0
    for values in signatures.values():
        for x, y in product(values, repeat=2):
            assert x + y != 1
            count += 1
    return count


def orbit_count():
    count = 0
    for m, g, ell, t, e in product(range(1, 8), range(1, 7), range(1, 14),
                                   range(6), range(1, 5)):
        # Endpoints at integer ticks. Summing midpoints integrates exactly.
        def samples(radius):
            return sum(radius <= u + k * g < ell - radius
                       for u in range(g) for k in range(-1, ell + 1))
        drop = samples(t) - samples(t + e)
        assert drop == max(0, ell - 2*t) - max(0, ell - 2*t - 2*e)
        assert drop <= 2*e*int(ell > 2*t)
        indices = {k for u in range(m*g) for k in range(-m-20, 21)
                   if -5 <= u+k*g <= 5}
        assert len(indices) <= m + 2*((5+g-1)//g) + 2
        count += 1
    return count


def relaxation():
    for n in (3, 10, 100, 1000):
        t = Fraction(1, n*n)
        hard = 1 - 2*t
        odd = Fraction(1, 2) - 2*t
        upper = max(1 - odd, odd + Fraction(1, n))
        assert hard / upper <= 2
        print("n", n, "orbit ratio lower bound", hard / upper)


def combine():
    count = 0
    for x, a, b, c, y in product(range(7), repeat=5):
        for even in range(y+1):
            # Smallest possible L using just (7) and C<=L.
            lower = max(2*(x+a), 2*(x+c+even), 2*(x+b),
                        x+b+2*(a+b+c)+y)
            assert 3*(x+a+b+c+y)-2*y+even <= 2*lower
            count += 1
    return count


def verify_energy():
    # Rational squared comparisons check both branches, including L=0.
    count = 0
    for mass in range(25):
        for disagreement in range(30):
            for equal in range(min(disagreement, mass) + 1):
                lower = max(Fraction(equal),
                            disagreement-equal + Fraction(equal**2, mass or 1))
                if 4*disagreement <= 3*mass:
                    assert max(0, mass-lower)**2 <= mass*(mass-disagreement)
                else:
                    assert lower >= disagreement-Fraction(mass, 4)
                count += 1
    return count


def verify_triangles():
    count = 0
    for r in range(1, 25):
        for s, h in product(range(1, r + 1), range(51)):
            w = min(s, Fraction(max(0, r+s-h), 2))
            area = r*r + s*s - 2*w*w
            cost = min(r*r+s*s, r*r-s*s + 2*s*h)
            assert area <= cost
            assert (area == cost) == (h == 0 or h >= r+s)
            count += 1
    return count


def prufer_edges(code):
    size = len(code)+2
    live = set(range(size))
    for k, x in enumerate(code):
        y = min(live.difference(code[k:]))
        yield x, y
        live.remove(y)
    yield tuple(live)


def match(edges, mask):
    possible = [(x, y) for x, y in edges if mask >> x & 1 and mask >> y & 1]
    if not possible:
        return 0
    x, y = possible[-1]
    return max(match(possible[:-1], mask),
               1 + match(possible[:-1], mask ^ (1 << x) ^ (1 << y)))


def tree_check():
    trees = forests = 0
    for size in range(2, 7):
        for code in product(range(size), repeat=size-2):
            edges = list(prufer_edges(code))
            # The symmetric adjacency matrix has twice the rectangular rank.
            rows = [0]*size
            for x, y in edges:
                rows[x] |= 1 << y
                rows[y] |= 1 << x
            total = 0
            for mask in range(1 << size):
                basis = {}
                for x, row in enumerate(rows):
                    r = row & mask if mask >> x & 1 else 0
                    while r:
                        k = r.bit_length()
                        if k not in basis:
                            basis[k] = r
                            break
                        r ^= basis[k]
                m = match(edges, mask)
                assert len(basis) == 2*m
                total += (-1)**(size - mask.bit_count())*m
                forests += 1
            assert total == (-1)**(size-2)
            trees += 1
    return trees, forests


def bipartite_check():
    count = 0
    for r, c in product(range(1, 5), repeat=2):
        edges = list(product(range(r), range(r, r+c)))
        endpoints = [(1 << x) | (1 << y) for x, y in edges]
        all_sets = 1 << len(edges)
        conflict = [sum(1 << j for j, v in enumerate(endpoints) if v & u)
                    for u in endpoints]
        size = [0]*all_sets
        for m in range(1, all_sets):
            k = (m & -m).bit_length()-1
            size[m] = max(size[m & (m-1)], 1+size[m & ~conflict[k]])
        mixed = size.copy()
        for i in range(len(edges)):
            bit = 1 << i
            for m in range(all_sets):
                if m & bit:
                    mixed[m] -= mixed[m ^ bit]
        all_nodes = (1 << (r+c))-1
        induced = [sum(1 << i for i, uv in enumerate(endpoints) if uv & w == uv)
                   for w in range(all_nodes+1)]
        for m in range(1, all_sets):
            nodes = 1
            old = 0
            while old != nodes:
                old = nodes
                for i, v in enumerate(endpoints):
                    if m & (1 << i) and v & nodes:
                        nodes |= v
            if nodes != all_nodes:
                continue
            vertex_sum = sum((-1)**w.bit_count()*size[m & f]
                             for w, f in enumerate(induced))
            assert vertex_sum > 0
            assert mixed[m] == (-1)**(m.bit_count()-1)*vertex_sum
            count += 1
    return count


def star_boundary():
    def planes(p, basis):
        return [{tuple((x*a + y*b) % p for a, b in zip(u, v))
                 for x, y in product(range(p), repeat=2)} for u, v in basis]

    tested = 0
    a, b, c, bc = (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1)
    for p in (2, 3, 5, 7):
        left = planes(p, ((a, b), (a, c), (b, c)))
        right = planes(p, ((a, b), (a, c), (a, bc)))
        assert len(set.intersection(*left)) == 1
        assert len(set.intersection(*right)) == p
        for mask in range(8):
            for data in (left, right):
                span = {(0, 0, 0)}
                for i in range(3):
                    if mask >> i & 1:
                        span = {tuple((a+b) % p for a, b in zip(v, w))
                                for v in span for w in data[i]}
                assert len(span) == p**min(2*mask.bit_count(), 3)
            tested += 1
    return tested


if __name__ == "__main__":
    print("commuting squares", reduced_square())
    print("pairs of reduced event counts", event_count())
    print("orbit checks", orbit_count())
    print("shared cost combinations", combine())
    print("energy bounds", verify_energy())
    print("triangle costs", verify_triangles())
    print("labelled trees and induced forests", tree_check())
    print("connected labelled bipartite graphs", bipartite_check())
    print("star boundary span pairs", star_boundary())
    relaxation()
    print("PASS")
