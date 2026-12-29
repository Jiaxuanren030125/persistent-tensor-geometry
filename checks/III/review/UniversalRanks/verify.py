"""Exact finite checks. Run with python -B verify.py and assertions enabled."""

from collections import Counter
from itertools import combinations, product
from math import prod


def subspaces(n):
    """Enumerate row-reduced bases with the highest nonzero bit as pivot."""
    def visit(first, pivots, values):
        yield values
        for i in range(first, n):
            for low in range(1 << i):
                if low & pivots:
                    continue
                x = low | (1 << i)
                yield from visit(i + 1, pivots | (1 << i),
                                 values + [v ^ x for v in values])
    yield from visit(0, 0, [0])


def rank_weights(n):
    """Verify the codimension expansion on every possible binary column span."""
    data = []
    for vectors in subspaces(n):
        codim = n - (len(vectors).bit_length() - 1)
        mu = 0 if not codim else prod(1 - (1 << i) for i in range(1, codim))
        data.append((sum(1 << x for x in vectors), vectors, codim, mu))
    assert len({m for m, *_ in data}) == len(data)
    for m, _, codim, _ in data:
        assert sum(mu for s, _, _, mu in data if s & m == m) == codim
    return data


def five_rows():
    """Check all 32,767 nonempty sets of distinct 3- and 4-element columns."""
    n = 5
    columns = [s for s in range(1 << n) if s.bit_count() in (3, 4)]
    assert len(columns) == 15
    assert all(s & t for s, t in combinations(columns, 2))
    total = [0] * (1 << len(columns))
    spaces = rank_weights(n)
    assert len(spaces) == 374
    for _, vectors, _, mu in spaces:
        if mu == 0:
            continue
        factors = [sum((-1) ** v.bit_count() for v in vectors if v & ~s == 0)
                   for s in columns]
        # Enumerate only products with nonzero factors.
        def visit(i, mask, value):
            if i == len(factors):
                total[mask] += value
                return
            visit(i + 1, mask, value)
            if factors[i]:
                visit(i + 1, mask | (1 << i), value * factors[i])
        visit(0, 0, mu)
    assert total[0] == n
    assert min(total[1:]) > 0
    print("binary five-row residual families", len(total) - 1,
          "min", min(total[1:]), "max", max(total[1:]))


def degree_sequences(size, excess):
    """Nonincreasing degree sequences with every degree at least three."""
    def visit(left, rem, cap, prefix):
        if not left:
            if not rem:
                yield prefix
            return
        for x in range(min(rem, cap), -1, -1):
            yield from visit(left - 1, rem - x, x, prefix + [3 + x])
    yield from visit(size, excess, excess, [])


def core_candidates(n, m, cycle_rank):
    """At least one representative per isomorphism class, possibly several.

    Sort both sides by decreasing degree. Among all remaining choices take
    the lexicographically greatest concatenation of columns, reading the
    first row as the most significant bit. Columns of equal degree are then
    decreasing in this code. Within a group of equal row degree and equal
    previous column bits, new ones must precede new zeros.
    """
    edges = n + m + cycle_rank - 1
    for row_degrees in degree_sequences(n, edges - 3 * n):
        if row_degrees[0] > m:
            continue
        breaks = [False] + [a > b for a, b in zip(row_degrees, row_degrees[1:])]
        for col_degrees in degree_sequences(m, edges - 3 * m):
            if col_degrees[0] > n:
                continue
            def visit(j, remaining, separate, cols):
                if j == m:
                    assert not any(remaining)
                    yield tuple(cols)
                    return
                tied = j and col_degrees[j] == col_degrees[j - 1]
                top = cols[-1] if tied else (1 << n) - 1

                def build(i, needed, x):
                    if not 0 <= needed <= n - i or x > top:
                        return
                    if i == n:
                        yield x
                        return
                    bit = 1 << (n - 1 - i)
                    if remaining[i] and (not i or separate[i] or x & (bit << 1)):
                        yield from build(i + 1, needed - 1, x | bit)
                    if remaining[i] < m - j:
                        yield from build(i + 1, needed, x)

                for x in build(0, col_degrees[j], 0):
                    new = [remaining[i] - ((x >> (n - 1 - i)) & 1)
                           for i in range(n)]
                    groups = [separate[i] or (x >> (n - 1 - i) & 3) == 2
                              for i in range(n)]
                    yield from visit(j + 1, new, groups, cols + [x])
            yield from visit(0, row_degrees, breaks, [])


def core_scorer(n):
    """Exact subspace formula with many subspaces handled in parallel by bitsets."""
    def visit(first, pivots, values):
        yield values
        for i in range(first, n):
            # A reduced basis has a unit row iff its span contains a unit.
            # Such a span gives a zero local factor at an incident column.
            for low in range(1, 1 << i):
                if low & pivots:
                    continue
                x = low | (1 << i)
                yield from visit(i + 1, pivots | (1 << i),
                                 values + [v ^ x for v in values])

    count = sum(1 for _ in visit(0, 0, [0]))
    present = [bytearray((count + 7) // 8) for _ in range(1 << n)]
    codes = [bytearray((count + 7) // 8) for _ in range(n + 1)]
    for j, subspace in enumerate(visit(0, 0, [0])):
        off = j >> 3
        mask = 1 << (j & 7)
        for x in subspace:
            present[x][off] |= mask
        codes[n + 1 - len(subspace).bit_length()][off] |= mask
    contains = [int.from_bytes(z, 'little') for z in present]
    grouped = [(prod(1 - (1 << j) for j in range(1, d)),
                int.from_bytes(z, 'little'))
               for d, z in enumerate(codes) if any(z)]
    cache = {}

    def entries(col):
        if col in cache:
            return cache[col]
        valid = contains[0]
        # Count nonzero even vectors in the local intersection.
        counts = [valid]
        x = col
        while x:
            if x.bit_count() & 1:
                valid &= ~contains[x]
            else:
                temp = [0] * (len(counts) + 1)
                for i, mask in enumerate(counts):
                    temp[i] |= mask & ~contains[x]
                    temp[i + 1] |= mask & contains[x]
                counts = temp
            x = (x - 1) & col
        result = [(d, counts[(1 << d) - 1] & valid)
                  for d in range(col.bit_count())]
        cache[col] = result
        return result

    def score(cols):
        by_exponent = [contains[0]]
        for col in cols:
            local = entries(col)
            new = [0] * (len(by_exponent) + len(local) - 1)
            for d, mask in local:
                for i, group in enumerate(by_exponent):
                    if group:
                        new[d + i] |= group & mask
            by_exponent = new
        return sum(mu * ((z & group).bit_count() << i)
                   for i, group in enumerate(by_exponent) if group
                   for mu, z in grouped)
    return score


def span_score(n, cols):
    """Independent signed count by extending a span one column at a time."""
    # A bit at position x means that vector x belongs to the span.
    low = [(k, sum(1 << x for x in range(1 << n) if not (x & k)))
           for k in [1 << i for i in range(n)]]
    states = {1: 1}
    for col in cols:
        new = Counter()
        v = col
        while True:
            sign = (-1) ** v.bit_count()
            shifts = [(k, mask) for k, mask in low if v & k]
            for bits, multiplicity in states.items():
                translated = bits
                # Permute positions x by x -> x xor v.
                for k, mask in shifts:
                    translated = ((translated & mask) << k) | ((translated & ~mask) >> k)
                new[bits | translated] += sign * multiplicity
            if not v:
                break
            v = (v - 1) & col
        states = {key: val for key, val in new.items() if val}
    return -sum((bits.bit_count().bit_length() - 1) * val
                for bits, val in states.items())


def check_core_ordering():
    """All labelled 4 by 4 matrices of minimum degree at least three."""
    n = 4
    candidates = {cols for b in range(5, 10) for cols in core_candidates(n, n, b)}
    def transpose(cols):
        return tuple(sum(((c >> j) & 1) << (n - 1 - i) for i, c in enumerate(cols))
                     for j in reversed(range(n)))
    def ordered(cols):
        return tuple(sorted(cols, key=lambda c: (c.bit_count(), c), reverse=True))
    count = 0
    for cols in product([7, 11, 13, 14, 15], repeat=n):
        if min(row.bit_count() for row in transpose(cols)) < 3:
            continue
        count += 1
        while True:
            normalized = ordered(transpose(ordered(transpose(cols))))
            if normalized == cols:
                break
            cols = normalized
        assert cols in candidates, cols
    assert count == 209
    print("binary core ordering", count)


def small_cycle_ranks():
    count = 0
    for n in range(6, 9):
        score = core_scorer(n)
        for b in range(n + 1, 10):
            for m in range(n, (n + b - 1) // 2 + 1):
                positive = []
                disconnected = 0
                for cols in core_candidates(n, m, b):
                    count += 1
                    value = score(cols)
                    reached = cols[0]
                    while True:
                        old = reached
                        for col in cols:
                            if reached & col:
                                reached |= col
                        if old == reached:
                            break
                    if reached == (1 << n) - 1:
                        assert value > 0, (cols, value)
                        if not positive:
                            assert value == span_score(n, cols)
                        positive.append(value)
                    else:
                        assert value == 0
                        disconnected += 1
                print("binary core", b, n, m, "connected", len(positive),
                      "disconnected", disconnected, "min", min(positive),
                      "max", max(positive))
    assert count == 2536


def span(vectors):
    values = {0}
    for x in vectors:
        values.update([x ^ v for v in values])
    return values


def beta(points):
    rank = len(span(points)).bit_length() - 1
    return sum((-1) ** (rank + i) * (len(span(s)).bit_length() - 1)
               for i in range(len(points) + 1) for s in combinations(points, i))


def affine_table():
    tab = {}
    for n in range(1, 5):
        odd = range(1, 1 << n, 2)
        for size in range(n, len(odd) + 1):
            values = {beta(s) for s in combinations(odd, size)
                      if len(span(s)) == 1 << n}
            assert len(values) == 1
            tab[n, size] = values.pop()
    assert tab == {(1, 1): 1, (2, 2): 0, (3, 3): 0, (3, 4): 1,
                   (4, 4): 0, (4, 5): 0, (4, 6): 1, (4, 7): 3, (4, 8): 6}
    print("binary affine beta table", tab)


def graph_signs(m, n):
    """Independent direct rank and subset transform on the binary m by n box."""
    size = 1 << (m * n)
    coeff = [0] * size
    mask = (1 << n) - 1
    for s in range(1, size):
        pivots = [0] * n
        u = s
        for _ in range(m):
            row = u & mask
            u >>= n
            while row:
                i = row.bit_length() - 1
                if not pivots[i]:
                    pivots[i] = row
                    coeff[s] += 1
                    break
                row ^= pivots[i]
        coeff[s] *= -((-1) ** s.bit_count())
    for j in range(m * n):
        d = 1 << j
        for a in range(0, size, 2 * d):
            for x in range(a, a + d):
                coeff[x + d] += coeff[x]
    stars = [mask << (i * n) for i in range(m)]
    stars += [((size - 1) // mask) << j for j in range(n)]
    connected = 0
    for s in range(1, size):
        component = s & -s
        while True:
            old = component
            for v in stars:
                if component & v:
                    component |= s & v
            if old == component:
                break
        if component == s:
            connected += 1
            assert coeff[s] > 0, (s, coeff[s])
        else:
            assert coeff[s] == 0, (s, coeff[s])
    print("binary direct masks", m, n, size - 1, "connected", connected,
          "complete graph coefficient", coeff[-1])


def two_by_three(p):
    """Two tuned columns collapse to one row, then a parallel pair is tested."""
    target = [(1, p - 1), (p - 1, 1), (1, 1)]
    def rank(columns):
        if any((x * w - y * z) % p for (x, y), (z, w) in combinations(columns, 2)):
            return 2
        return int(any(x or y for x, y in columns))
    def choices(j, b, tuned):
        x, y = b
        u, v = target[j]
        return [((x * v) % p, (-y * u) % p)] if tuned else [(x, 0), (0, y)]
    seen = Counter()
    for raw in product(range(p), repeat=6):
        b = list(zip(raw[::2], raw[1::2]))
        val = 0
        for tuned in product([0, 1], repeat=3):
            possible = [choices(j, b[j], tuned[j]) for j in range(3)]
            # A nonzero minor of independent generic column choices has
            # a nonzero coefficient on a tuple of generators.
            val += (-1) ** sum(tuned) * max(rank(t) for t in product(*possible))
        ratios = [(x * pow(u, -1, p) % p, y * pow(v, -1, p) % p)
                  for (x, y), (u, v) in zip(b, target)]
        expected = int(all(raw) and rank(ratios) == 1)
        assert val == expected, (p, b, val, expected)
        seen[val] += 1
    print("two by three signed contraction", p, dict(seen))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for prime in (2, 3, 5):
        two_by_three(prime)
    affine_table()
    five_rows()
    check_core_ordering()
    small_cycle_ranks()
    graph_signs(4, 5)
