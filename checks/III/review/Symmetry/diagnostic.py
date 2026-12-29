"""Independent finite checks of the barcode and singular value examples.

Run with Python 3.10+ and assertions enabled. Standard library only.
"""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, gcd, lcm, prod


def barcode(k, degree, moved, subsets):
    """Count maxima by taking differences of the two-variable cumulative counts."""
    points = Counter({(0, k): 1, (k, 0): 3 * k, (k, k) if moved else (0, 0): 1})
    for i in range(1, k):
        points[i, 0] = 1
        points[0, i] = 2
    counts = Counter()
    maxima = Counter()
    for i, j in product(range(k + 1), repeat=2):
        n = sum(c for (x, y), c in points.items() if x <= i and y <= j)
        counts[i, j] = comb(n if subsets else n + degree - 1, degree)
        maxima[i, j] = (counts[i, j] - counts[i - 1, j]
                        - counts[i, j - 1] + counts[i - 1, j - 1])
    assert min(maxima.values()) >= 0
    assert maxima.total() == comb(6 * k - 1 if subsets else 6 * k - 2 + degree, degree)
    return +maxima


def one_step_matching(left, right):
    """Test a capacitated bipartite matching using an integral residual flow."""
    source, sink = 0, 1
    graph = {v: {} for v in (source, sink)}
    for side, points in enumerate((left, right)):
        for p, size in points.items():
            v = (side, p)
            endpoint = source if side == 0 else sink
            graph[v] = {endpoint: size if side else 0}
            graph[endpoint][v] = 0 if side else size
    for (i, j), size in left.items():
        for dx, dy in product(range(-1, 2), repeat=2):
            u, v = (0, (i, j)), (1, (i + dx, j + dy))
            if v in graph:
                graph[u][v] = size
                graph[v][u] = 0

    flow = 0
    while flow < left.total():
        level = {source: 0}
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v, size in graph[u].items():
                if size and v not in level:
                    level[v] = level[u] + 1
                    queue.append(v)
        if sink not in level:
            return False
        choices = {u: [v for v in graph[u] if level.get(v) == level[u] + 1]
                   for u in level}

        def augment(u, limit):
            if u == sink:
                return limit
            while choices[u]:
                v = choices[u][-1]
                if graph[u][v]:
                    amount = augment(v, min(limit, graph[u][v]))
                    if amount:
                        graph[u][v] -= amount
                        graph[v][u] += amount
                        return amount
                choices[u].pop()
            return 0

        while amount := augment(source, left.total() - flow):
            flow += amount
    return flow == right.total()


def check_barcodes():
    count = [0, 0]
    for k in range(1, 13):
        for subsets in (False, True):
            degrees = range(2, 6 * k) if subsets else (*range(2, 13), 37, 64, 257)
            for j in degrees:
                left, right = (barcode(k, j, moved, subsets) for moved in (False, True))
                assert subsets or left != right
                assert one_step_matching(left, right), (k, j, subsets)
                count[int(subsets)] += 1
    print(f"Feasible matchings at delay one for {count[0]} multiset and "
          f"{count[1]} subset pairs", flush=True)


def multinomial(sizes):
    return factorial(sum(sizes)) // prod(map(factorial, sizes))


def orbit_size(blocks):
    return multinomial(Counter(blocks).values()) * prod(map(multinomial, blocks))


@lru_cache(None)
def allocations(n, remaining):
    return tuple((x, multinomial(x)) for x in product(*(range(min(r, n) + 1)
                                                         for r in remaining))
                 if sum(x) == n)


def insert_row(columns, row):
    """Refine the classes of identical partial columns by one new row."""
    groups = list(Counter(columns).items())

    def refine(i, remaining, parts, weight):
        if i == len(groups):
            assert not any(remaining)
            yield tuple(sorted(parts)), weight
            return
        vector, size = groups[i]
        for x, multiplicity in allocations(size, remaining):
            expanded = []
            for letter, copies in enumerate(x):
                if copies:
                    profile = list(vector)
                    profile[letter] += 1
                    expanded += [tuple(profile)] * copies
            rest = tuple(c - k for c, k in zip(remaining, x))
            yield from refine(i + 1, rest, parts + expanded, weight * multiplicity)

    yield from refine(0, row, [], 1)


def row_intersections(a, b):
    """Count from the row side using multinomial allocations, with no word list."""
    profiles = [r for r in product(range(b + 1), repeat=a) if sum(r) == b]
    rows, edges, columns = [], [], Counter()
    for blocks in combinations_with_replacement(profiles, a):
        if not all(sum(r) == b for r in zip(*blocks)):
            continue
        states = Counter({((0,) * a,) * b: multinomial(Counter(blocks).values())})
        for r in blocks:
            out = Counter()
            for partial, count in states.items():
                for new, weight in insert_row(partial, r):
                    out[new] += count * weight
            states = out
        assert states.total() == orbit_size(blocks)
        rows.append(states.total())
        edges.append(states)
        columns.update(states)
    assert sum(rows) == factorial(a * b) // factorial(b) ** a
    assert all(orbit_size(c) == n for c, n in columns.items())
    return rows, list(columns.values()), [[edge[c] for c in columns] for edge in edges]


def check_spectrum(a, b, expected):
    """Test the full balanced matrix by fraction-free elimination, without splitting it."""
    rows, cols, edges = row_intersections(a, b)
    scale = lcm(expected.denominator, *cols)
    scaled = [[v * (scale // c) for v, c in zip(edge, cols)] for edge in edges]
    matrix = [[sum(p * q for p, q in zip(x, y)) for y in edges] for x in scaled]
    for i, size in enumerate(rows):
        matrix[i][i] -= int(scale * expected) * size
    divisor = gcd(*(gcd(*row) for row in matrix))
    matrix = [[n // divisor for n in row] for row in matrix]
    last, nullity = 1, 0
    for pivot in range(len(rows)):
        value = matrix[pivot][pivot]
        if value == 0:
            assert not any(matrix[pivot][pivot:])
            nullity += 1
            continue
        assert value > 0
        top = matrix[pivot]
        for i in range(pivot + 1, len(rows)):
            row = matrix[i]
            for j in range(i, len(rows)):
                row[j], rem = divmod(value * row[j] - top[i] * top[j], last)
                assert rem == 0
        last = value
    assert nullity == 1
    print(f"({a},{b})  orbits {len(rows)} x {len(cols)}  "
          f"squared minimum {expected}  balanced nullity {nullity}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_barcodes()
    for a, b, expected in ((2, 2, Fraction(1, 4)), (3, 4, Fraction(1, 1296)),
                           (3, 6, Fraction(1, 87480)), (3, 7, Fraction(19, 5715360)),
                           (3, 8, Fraction(1, 2177280))):
        check_spectrum(a, b, expected)
