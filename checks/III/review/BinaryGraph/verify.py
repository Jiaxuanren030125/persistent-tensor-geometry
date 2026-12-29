"""Finite checks for REPORT.md. Python 3.10+, no external dependencies."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product


def rank(rows):
    base = {}
    for value in rows:
        while value:
            j = value.bit_length() - 1
            if j not in base:
                base[j] = value
                break
            value ^= base[j]
    return len(base)


def submasks(mask):
    sub = mask
    yield sub
    while sub:
        sub = (sub - 1) & mask
        yield sub


def signed_rank_sum(edges):
    """Direct edge-subset sum. Parallel edges are distinguishable."""
    multiplicities = Counter(edges)
    rows = {x: i for i, x in enumerate(sorted({x for x, _ in edges}))}
    cols = {y: i for i, y in enumerate(sorted({y for _, y in edges}))}
    support = sum(1 << (rows[x] * len(cols) + cols[y]) for x, y in multiplicities)
    value = 0
    for f in submasks(support):
        ys = tuple((f >> (i * len(cols))) & ((1 << len(cols)) - 1) for i in range(len(rows)))
        value -= (-1) ** f.bit_count() * rank(ys)
    return value << (len(edges) - len(multiplicities))


@cache
def c(edges):
    return signed_rank_sum(edges) if edges else 1


def piece_data(piece):
    # Each piece has terminal labels 0 and 1, local interior labels >= 2.
    edges, same = piece
    value = c(edges)
    if same:
        merged = tuple((0 if x == 1 else x, y) for x, y in edges)
        return value, c(merged) - value
    return value, c(edges + ((0, 1),)) - 2 * value


def join(host, pieces):
    joined = []
    next_id = 1 + max(max(e) for e in host)
    for (p, q), (edges, _) in zip(host, pieces):
        rename = {0: p, 1: q}
        for v in sorted({a for edge in edges for a in edge} - {0, 1}):
            rename[v] = next_id
            next_id += 1
        joined.extend((rename[x], rename[y]) for x, y in edges)
    return tuple(joined)


def rhs(host, pieces):
    vertices = {v for edge in host for v in edge}
    data = [piece_data(piece) for piece in pieces]
    value = 0
    for mask in range(1 << len(host)):
        seen = {min(vertices)}
        group = {v: v for v in vertices}
        weight = 1
        cross = []
        for i, (p, q) in enumerate(host):
            selected = (mask >> i) & 1
            weight *= data[i][1 - selected]
            if not selected:
                continue
            if pieces[i][1]:
                a, b = group[p], group[q]
                group = {v: a if x == b else x for v, x in group.items()}
            else:
                cross.append((p, q))
        for _ in vertices:
            for i, (p, q) in enumerate(host):
                if (mask >> i) & 1 and ({p, q} & seen):
                    seen.update((p, q))
        if seen == vertices:
            value += weight * c(tuple((group[p], group[q]) for p, q in cross))
    return value


def check_pieces():
    # Universal row 2 and disjoint terminal neighborhoods.
    path4 = (((0, 3), (2, 3), (2, 4), (1, 4)), True)
    path2 = (((0, 2), (1, 2)), True)
    square = (((0, 2), (1, 2), (0, 3), (1, 3)), True)
    path3 = (((0, 3), (2, 3), (2, 1)), False)
    edge = (((0, 1),), False)
    cases = [
        ([(0, 1), (0, 1)], [path4, square]),
        ([(0, 1), (1, 2), (2, 0)], [square, path4, path2]),
        (list(combinations(range(4), 2)), [path2] * 6),
        ([(0, 1), (0, 2), (1, 2)], [path4, path3, edge]),
        ([(0, 1), (0, 2), (1, 2), (1, 2)], [square, path3, path3, edge]),
    ]
    results = []
    for host, pieces in cases:
        for piece in pieces:
            value, d = piece_data(piece)
            assert value > 0 and d >= 0
        direct = c(join(host, pieces))
        assert direct == rhs(host, pieces)
        results.append(direct)
    print("Substitution values", results)


def check_profiles(m, n):
    """Rank and row-profile checks by fast subset summation."""
    size = 1 << (m * n)
    profiles = {i: [0] * size for i in range(0, 1 << m, 2)}
    direct = [0] * size
    masks = []
    for f in range(size):
        rows = [(f >> (n * i)) & ((1 << n) - 1) for i in range(m)]
        sign = (-1) ** f.bit_count()
        direct[f] = -sign * rank(rows)
        pivots = 0
        span = {0}
        for i in reversed(range(m)):
            if rows[i] not in span:
                pivots |= 1 << i
                span |= {a ^ rows[i] for a in span}
        if pivots in profiles:
            profiles[pivots][f] = sign
        union = rows[0]
        for y in rows[1:]:
            if not (union & y):
                break
            union |= y
        else:
            if union == (1 << n) - 1:
                masks.append(f)
    for values in [direct, *profiles.values()]:
        for i in range(n * m):
            bit = 1 << i
            for start in range(bit, size, bit * 2):
                for j in range(start, start + bit):
                    values[j] += values[j - bit]
    for f in masks:
        sums = [values[f] for values in profiles.values()]
        assert min(sums) >= 0 and sums[0] == 1
        assert sum(sums) == direct[f]
        assert sum(v[f] << (m - 1 - i.bit_count()) for i, v in profiles.items()) == (
            1 << (f.bit_count() - n)
        )
    print(f"{m} x {n} connected row orders with all columns used", len(masks))


def check_path():
    tree, chords = 0x136C, 0xCC13
    assert not (tree & chords)
    value = 0
    for f in submasks(tree):
        y = f | chords
        value -= (-1) ** y.bit_count() * rank([(y >> i) & 15 for i in (0, 4, 8, 12)])
    assert value == -1
    print("Fixed chords on spanning path", value)


def eta(a):
    return Fraction(3, 4) * Fraction(2, 3) ** a


def check_bound(n, first, lower):
    """Check (8), its individual terms, and (10) using direct rank sums."""
    all_cols = (1 << n) - 1
    missing = first ^ all_cols
    degree = [sum(row >> j & 1 for row in lower) for j in range(n)]
    assert first and all(lower) and all(degree[j] for j in range(n) if missing >> j & 1)
    edges = tuple((i, j) for i, m in enumerate((first, *lower))
                  for j in range(n) if m >> j & 1)
    complete_edges = edges + tuple((0, j) for j in range(n) if missing >> j & 1)
    completed = c(complete_edges)
    ordinary = c(edges)
    total = 0
    delta = 0
    for t in submasks(missing):
        restricted = all_cols ^ t
        term = 0
        for rows in product(*(tuple(submasks(row)) for row in lower)):
            if all((a & restricted).bit_count() % 2 == 0 for a in rows):
                term += (-1) ** sum(row.bit_count() for row in rows) * (1 << rank(rows))
        if t:
            h = sum((row & restricted) == 0 for row in lower)
            a = max(degree[j] for j in range(n) if t >> j & 1)
            bound = 2 ** (t.bit_count() - 1 + h) * eta(a)
            delta += bound
            assert abs(term) <= bound * completed
        else:
            assert term == completed
        total += term
    assert total == (1 << missing.bit_count()) * ordinary
    assert total >= (1 - delta) * completed
    return ordinary, completed, str(delta)


def check_degrees():
    tests = [
        (3, 1, (3, 5, 7)),
        (4, 3, (5, 6, 9, 10)),
        (4, 3, (13, 14, 15)),
        (4, 1, (3, 6, 12, 9)),
        (5, 3, (21, 14, 24, 12)),
        (6, 3, (5, 10, 17, 34)),
    ]
    print("Degree bound cases (ordinary, completed, delta)",
          [check_bound(*test) for test in tests])


def row_distribution(choices):
    """Sum signed multiplicities by the reduced echelon basis of the row span."""
    counts = {(): 1}
    for allowed in choices:
        updated = Counter()
        for base, w in counts.items():
            if not w:
                continue
            for x in allowed:
                sign = -1 if x.bit_count() % 2 else 1
                for y in base:
                    x = min(x, x ^ y)
                new = base
                if x:
                    rows = [min(y, y ^ x) for y in base]
                    new = tuple(sorted((*rows, x), reverse=True))
                updated[new] += w * sign
        counts = updated
    return counts


def check_dense():
    local = []
    for t in (0, 2, 4, 6):
        choices = [tuple(x for x in range(8) if (x & ~t).bit_count() % 2 == 0)] * 3
        dist = row_distribution(choices)
        local.append(sum((1 << len(base)) * w for base, w in dist.items()))
    assert local == [211, -13, -13, -13] and 250**5 > 2 * 211**5
    # Circulant incidence. Each vertex misses three opposite-side vertices.
    n = 7
    graph = [sum(1 << ((i + j) % n) for j in range(4)) for i in range(n)]
    full = row_distribution([tuple(submasks(row)) for row in graph])
    direct = -sum(len(base) * w for base, w in full.items())
    missing = graph[0] ^ ((1 << n) - 1)
    values = {}
    for t in submasks(missing):
        dist = row_distribution([
            tuple(x for x in submasks(row) if (x & ~t).bit_count() % 2 == 0)
            for row in graph[1:]
        ])
        values[t] = sum((1 << len(base)) * w for base, w in dist.items())
        if t == 0:
            kernels = sum((1 << (n - 1 - len(base))) * w for base, w in dist.items())
            moment = Fraction(kernels, sum(dist.values()))
    other = [abs(w) for t, w in values.items() if t]
    assert sum(values.values()) == 8 * direct
    assert moment <= Fraction(23, 6)
    assert 32 * max(other) <= moment * values[0]
    assert sum(other) < values[0] and direct > 0
    print("7 x 7 circulant coefficient, kernel mean, individual terms",
          direct, moment, values)


def check_scalar_bounds():
    for n in range(7, 56):
        k = (n - 1) // 2
        for p in range(n, n + 12):
            delta, rho = n // 2 + 1, p // 2 + 1
            for d in range(k + 1):
                bound = 1 + (1 << (p - n))
                bound += Fraction(2 * n - d, 2 * k) * Fraction(2) ** (p + 1 - delta - rho)
                lower = Fraction(2) ** (p - n) / bound
                lower -= (2 ** d - 1) * Fraction(2) ** (min(-1, p - n - 1) - rho)
                assert lower >= max(Fraction(1, 92), Fraction(1, 1 << (n - 1)))
    print("Finite scalar checks passed")


if __name__ == "__main__":
    check_path()
    check_pieces()
    check_degrees()
    check_profiles(4, 4)
    check_profiles(5, 3)
    check_dense()
    check_scalar_bounds()
