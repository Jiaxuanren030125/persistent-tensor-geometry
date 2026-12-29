"""Finite rational checks for REPORT.md. Run with Python 3, no packages."""

from fractions import Fraction as Q
from itertools import product
from operator import le, lt


def distance(x, y):
    return max(abs(a - b) for a, b in zip(x, y))


def matchable(left, right, h, *, strict=False):
    """Augmenting paths on labelled occurrences, including duplicates."""
    allowed = lt if strict else le
    edges = [[j for j, y in enumerate(right) if allowed(distance(x, y), h)]
             for x in left]
    owner = {}

    def augment(i, seen):
        for j in edges[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or augment(owner[j], seen):
                owner[j] = i
                return True
        return False

    return len(left) == len(right) and all(augment(i, set()) for i in range(len(left)))


def tau(x, base, v):
    return max(Q(a - p) / speed for a, p, speed in zip(x, base, v))


def sorted_cost(left, right):
    assert len(left) == len(right)
    return max((abs(x - y) for x, y in zip(sorted(left), sorted(right))), default=0)


def check_family(k, d, s):
    level = 2 * k + 3

    def point(x, y):
        return (x, y) + (0,) * (d - 2)

    b, c = point(0, level), point(2 * k - 1 + s, level)
    a = [point(2 * j, 0) for j in range(1, k)]
    u = [point(2 * j - 1, 0) for j in range(1, k)]
    left, right = [b] + a, [c] + u
    shifted = [tuple(t - s for t in c)] + u
    for target, radius in ((right, 2 * k - 1 + s), (shifted, 2 * k - 1)):
        assert matchable(left, target, radius)
        assert not matchable(left, target, radius, strict=True)

    # Test lines where the later generator changes, equal times and zero bars.
    bases = [b, c, point(0, 0), point(-1, level + 4),
             point(2 * k - 2, 0), point(Q(1, 3), Q(level, 2)),
             point(0, level - 2 * k + 2), point(0, level - 2 * k)]
    if d > 2:
        bases.append((0, level) + (-4 * k,) * (d - 2))
    directions = [(1,) * d, (1, 3) + (2,) * (d - 2),
                  (2, 1) + (3,) * (d - 2),
                  (Q(5, 3), 1) + (Q(8, 7),) * (d - 2),
                  (1, Q(6, 5)) + (1,) * (d - 2)]
    costs = set()
    for p, v in product(bases, directions):
        assert min(v) == 1
        x = [tau(z, p, v) for z in left]
        y = [tau(z, p, v) for z in right]
        # Reduce the only relation. Its pivot is the latest nonzero row.
        pivot = max((0, k - 1), key=x.__getitem__)
        length = y[0] - x[pivot]
        assert 0 <= length <= 1 + s
        surviving = [s for i, s in enumerate(x) if i != pivot]
        cost = max(sorted_cost(surviving, y[1:]), length / 2)
        assert cost <= 1
        costs.add(cost)
        if all(speed == 1 for speed in v):
            assert sorted_cost(x, [tau(z, p, v) for z in shifted]) <= 1
            if p == b:
                assert length == 1 + s
                assert sorted_cost(surviving, y[1:]) == 1
    assert max(costs) == 1
    return len(bases) * len(directions)


def check_coincident_entries():
    # A rectangle plus a free summand at its first relation grade.
    # Even and odd occurrences at (3,0) in the SAME module are retained.
    # Compare with its diagonal translate by h. Each auxiliary list
    # contains five labelled occurrences after applying the odd shift.
    even = [(0, 0), (3, 4), (3, 0)]
    odd = [(3, 0), (0, 4)]
    checks = 0
    for h, t in product((Q(0), Q(1, 2), Q(1)), range(-7, 8)):
        p, v = (t, 0), (1, 1)
        e = [tau(x, p, v) for x in even]
        o = [tau(x, p, v) for x in odd]
        birth, death = e[0], min(o)
        assert birth <= death
        for time in set(e + o):
            births = int(time == e[2]) + int(birth < death and time == birth)
            deaths = int(birth < death and time == death)
            assert e.count(time) - births == o.count(time) - deaths >= 0
        left = e + [s + h - h for s in o]
        right = [s + h for s in e] + [s - h for s in o]
        assert len(left) == len(right) == 5
        assert sorted_cost(left, right) <= h
        checks += 1
    return checks


def check_chain(k, d):
    left = [(2 * j,) * d for j in range(k)]
    right = [(2 * j + 2,) * d for j in range(k)]
    assert matchable(left, right, 2)
    assert not matchable(left, right, 1)
    for item in left[1:]:
        left.remove(item)
        right.remove(item)
    assert len(left) == len(right) == 1
    assert distance(left[0], right[0]) == 2 * k


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions by running without -O.")
    cases = list(product(range(2, 37), (2, 3, 5), (0, Q(1, 3), 1)))
    lines = sum(check_family(k, d, s) for k, d, s in cases)
    for k in range(1, 37):
        assert matchable([(0,)] * k, [(2,)] * k, 2)
        assert not matchable([(0,)] * k, [(2,)] * k, 1)
        for d in (1, 2, 5):
            check_chain(k, d)
    print(f"PASS: {len(cases)} families, {lines} normalized lines, "
          f"36 one-dimensional list pairs, 108 cancellation chains, "
          f"{check_coincident_entries()} coincidence tests.")


if __name__ == "__main__":
    main()
