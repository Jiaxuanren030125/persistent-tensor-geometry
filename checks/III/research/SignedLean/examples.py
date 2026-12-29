"""Independent, exact finite checks for the signed matching estimates."""

from functools import lru_cache
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


def cost(a, b):
    return max((abs(u - v) for u, v in zip(a, b, strict=True)), default=0)


def bottleneck(left, right):
    assert len(left) == len(right)
    return min(max((cost(x, y) for x, y in zip(left, order, strict=True)), default=0)
               for order in permutations(right))


def count(points, x, y):
    return sum(u <= x and v <= y for u, v in points)


@lru_cache(None)
def tests(points):
    # For a nonempty lower set, round each threshold down to a coordinate
    # of an included left point. The shifted right count can only decrease.
    return tuple((x, y, count(points, x, y))
                 for x in sorted({p[0] for p in points})
                 for y in sorted({p[1] for p in points}))


def dominates(left, right, h):
    return all(n <= count(right, x + h, y + h) for x, y, n in tests(left) if n)


def comparable(left, right, h):
    return dominates(left, right, h) and dominates(right, left, h)


def shifted(labels, s):
    return tuple((x - s * flag, y - s * flag) for ((x, y), flag) in labels)


def originals(labels):
    return tuple(p for p, _ in labels)


def cancellation_costs(left, right):
    # Choose the equal occurrences to remove. Each recursive call keeps the
    # original constant in the caller, even when the remaining cost rises.
    yield bottleneck(left, right)
    for i, p in enumerate(left):
        for j, q in enumerate(right):
            if p == q:
                yield from cancellation_costs(left[:i] + left[i+1:], right[:j] + right[j+1:])


def exhaust():
    points = tuple(product((0, 1, 2, 3, 4, 5, 7), (0, 7)))
    pairs = feasible = 0
    for k in range(4):
        lists = tuple(combinations_with_replacement(points, k))
        for a, b in combinations_with_replacement(lists, 2):
            pairs += 1
            assert comparable(a, b, 0) == (a == b)
            if comparable(a, b, 1):
                feasible += 1
                assert bottleneck(a, b) <= max(0, 2*k - 1)
    print(f"Free lists  K=0..3  pairs={pairs}  feasible at one={feasible}")
    labels = tuple(product(points, (0, 1)))
    pairs = feasible = trials = 0
    for k in range(3):
        lists = tuple(combinations_with_replacement(labels, k))
        for a, b in combinations_with_replacement(lists, 2):
            pairs += 1
            if comparable(shifted(a, 1), shifted(b, 1), 1):
                feasible += 1
                for value in cancellation_costs(originals(a), originals(b)):
                    trials += 1
                    assert value <= 2*k
    print(f"Signed lists  K=0..2  pairs={pairs}  feasible at one={feasible}  costs={trials}")


def entry(point, base, velocity):
    return max(Fraction(x - p, v) for x, p, v in zip(point, base, velocity, strict=True))


def sharp_family():
    # Scale the unit tolerance by two, so the middle shift remains integral.
    lines = 0
    for k in range(1, 7):
        h = 2
        height = (2*k + 1) * h
        for s in (0, 1, 2):
            a = ((0, height),) + tuple((2*i*h, 0) for i in range(1, k))
            b = (((2*k - 1)*h + s, height),) + tuple(((2*i - 1)*h, 0) for i in range(1, k))
            lowered = ((b[0][0] - s, height - s),) + b[1:]
            assert comparable(a, lowered, h)
            assert not comparable(a, lowered, h-1)
            assert bottleneck(a, b) == (2*k - 1)*h + s
            for v in ((1, 1), (1, 2), (2, 1), (1, 7), (7, 1)):
                for p in product((-3, 0, 1, height, height+4), repeat=2):
                    left = sorted(entry(x, p, v) for x in a)
                    right = sorted(entry(x, p, v) for x in b[1:])
                    assert all(abs(t-u) <= h for t, u in zip(left[:-1], right, strict=True))
                    assert left[-1] == max(entry(a[0], p, v), entry(a[-1], p, v))
                    length = entry(b[0], p, v) - left[-1]
                    assert 0 <= length <= h + s
                    if p == a[0] and v == (1, 1):
                        assert length == h + s
                    lines += 1
    print(f"Sharp family  K=1..6  tolerance=2  shifts=0,1,2  line tests={lines}")


def cancellation_chain():
    for k in range(1, 10):
        a = tuple((2*i, 0) for i in range(k))
        b = tuple((2*i + 2, 0) for i in range(k))
        shifted_b = tuple((x - 1, y - 1) for x, y in b)
        assert comparable(a, shifted_b, 1)
        assert a[1:] == b[:-1]
        assert bottleneck(a[:1], b[-1:]) == 2*k
    print("Cancellation chains  K=1..9  one retained occurrence per list")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    exhaust()
    sharp_family()
    cancellation_chain()
    print("PASS finite checks")

