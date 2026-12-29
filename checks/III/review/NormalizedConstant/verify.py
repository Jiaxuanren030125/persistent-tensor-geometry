"""Small exact diagnostics for REPORT.md. Run with python -B verify.py."""

from fractions import Fraction
from itertools import product


def subsets(items):
    items = tuple(items)
    for mask in range(1 << len(items)):
        yield frozenset(t for i, t in enumerate(items) if mask >> i & 1)


def trace_checks():
    # Intervals on the three-vertex linear quiver. At a fixed vertex all
    # nonzero evaluation spaces are one-dimensional over an arbitrary field.
    extensions = protections = 0
    for v in range(3):
        types = tuple((i, j) for i in range(v + 1) for j in range(v, 3))
        arrows = {(t, s) for t in types for s in types
                  if s[0] <= t[0] <= s[1] <= t[1]}
        choices = tuple(subsets(types))
        closed = [u for u in choices
                  if all(t not in u or s in u for t, s in arrows)]
        pairs = [(l, u) for l in closed for u in closed if l <= u]
        for entries in product((-1, 0, 1), repeat=len(types)):
            diff = dict(zip(types, entries))
            active = {t for t in types if diff[t]}
            good = [(l, u) for l, u in pairs
                    if sum(diff[t] for t in u - l) != 0]
            for old_l, old_u in pairs:
                extends = any(old_l <= l and old_u <= u for l, u in good)
                assert extends == bool(active - old_l)
                extensions += 1
            if sum(entries) != 0:
                continue
            for protected in choices:
                detects = any(protected <= u - l for l, u in good)
                criterion = any(
                    not any((s, t) in arrows for s in protected)
                    or not any((t, s) in arrows for s in protected)
                    for t in active
                )
                assert detects == criterion
                protections += 1
    return extensions, protections


def slot_checks():
    # Relax to the within-block growth and just two cross-block inequalities.
    # The maximum over this relaxation also bounds actual slot prescriptions.
    seen = 0
    bounds = []
    for offset in (0, 1):
        previous = {(0, 0): Fraction(0)}
        for n in range(2, 13):
            following = {}
            for left in range(n + offset):
                for middle in range(left + (left > 0), n + offset + 1):
                    for right in range(middle + (middle > 0), n + offset + 2):
                        candidates = [score for (p, q), score in previous.items()
                                      if p <= left and q <= middle]
                        if not candidates:
                            continue
                        score = max(candidates) + Fraction(
                            abs(2 * middle - left - right), n
                        )
                        key = (middle, right)
                        following[key] = max(following.get(key, 0), score)
                        seen += 1
            assert max(following.values()) <= 3
            previous = following
        bounds.append(str(max(previous.values())))
    return seen, bounds


def rank(rows, p):
    matrix = [list(row) for row in rows]
    pivot = 0
    for column in range(len(matrix[0])):
        first = next((i for i in range(pivot, len(matrix))
                      if matrix[i][column] % p), None)
        if first is None:
            continue
        matrix[first], matrix[pivot] = matrix[pivot], matrix[first]
        inverse = pow(matrix[pivot][column], -1, p)
        matrix[pivot] = [(x * inverse) % p for x in matrix[pivot]]
        for i in range(pivot + 1, len(matrix)):
            scale = matrix[i][column] % p
            if scale:
                matrix[i] = [(a - scale * b) % p
                             for a, b in zip(matrix[i], matrix[pivot])]
        pivot += 1
    return pivot


def pencil_checks():
    count = 0
    for p in (2, 3, 5):
        for n in range(2, 6):
            # Degree spaces for P_(n-1) -> 2P_n -> P_(n+1).
            for size in (n, n + 1):
                injection = [[0] * (size - 1) for _ in range(2 * size)]
                projection = [[0] * (2 * size) for _ in range(size + 1)]
                for k in range(size - 1):
                    injection[k + 1][k] = 1
                    injection[k + size][k] = -1
                for k in range(size):
                    projection[k][k] = projection[k + 1][k + size] = 1
                assert rank(injection, p) == size - 1
                assert rank(projection, p) == size + 1
                assert all(sum(x * y for x, y in zip(row, col)) % p == 0
                           for row in projection for col in zip(*injection))
            # Vanishing's combined off-diagonal change, with zero second arrow.
            change = [[0] * (n * (n + 1)) for _ in range(n * n)]
            for i, j in product(range(n), repeat=2):
                change[i * n + i][j * (n + 1) + j + 1] = 1
            assert rank(change, p) == 1
            for i, j in product(range(n), repeat=2):
                functional = sum(change[i * n + k][j * (n + 1) + k + 1]
                                 for k in range(n))
                assert functional == int(i == j)
            count += 1
    return count


def inherited_endpoint_checks():
    # Time slots 0,...,5, restriction coordinates are the retained slots.
    # Track both ends of every possible bar under every nested restriction.
    # The first restriction models taking a free complement after a split.
    checked = 0
    for code in product((0, 1, 2), repeat=6):
        outer = [i for i, value in enumerate(code) if value >= 1]
        inner = [i for i, value in enumerate(code) if value == 2]
        for birth in range(6):
            for death in range(birth + 1, 7):
                outer_bar = [i for i in outer if birth <= i < death]
                inner_bar = [i for i in inner if i in outer_bar]
                if not inner_bar:
                    continue
                left, right = inner_bar[0], inner_bar[-1]
                earlier = [i for i in inner if i < left]
                later = [i for i in inner if i > right]
                lo = earlier[-1] + 1 if earlier else 0
                hi = later[0] if later else 6
                assert lo <= birth <= left
                assert right + 1 <= death <= hi
                assert inner_bar == [i for i in inner if left <= i <= right]
                checked += 1
    return checked


def cone_checks():
    # Use twice the cone value, to include half-integral radii exactly.
    pairs = [(i, j) for i in range(7) for j in range(i, 7)]

    def distance(left, right):
        return max(abs(x - y) for x, y in zip(left, right))

    def cone(center, point):
        return max(0, center[1] - center[0] - 2 * distance(center, point))

    checked = 0
    for pos, neg in product(pairs, repeat=2):
        if not pos[0] < pos[1] <= neg[0] < neg[1]:
            continue
        values = {point: cone(pos, point) - cone(neg, point) for point in pairs}
        assert values[pos] == pos[1] - pos[0]
        assert values[neg] == neg[0] - neg[1]
        assert all(values[i, i] == 0 for i in range(7))
        for a, b in product(pairs, repeat=2):
            assert abs(values[a] - values[b]) <= 2 * distance(a, b)
            checked += 1
    return checked


if __name__ == "__main__":
    print("continuation and protection cases", trace_checks())
    print("slot states and relaxed maxima", slot_checks())
    print("pencil cases", pencil_checks())
    print("nested bar endpoints", inherited_endpoint_checks())
    print("signed cone Lipschitz cases", cone_checks())
