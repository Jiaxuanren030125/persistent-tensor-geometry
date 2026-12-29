"""Checks for bounded-height switches and the adaptive reconstruction lemma.

The simulation starts at exact weighted marginals supplied by local inversion.
The formulas for the examples are separately checked by projection of words.
"""

from collections import Counter
from itertools import combinations
from math import comb

from audit import rank


def binary_words(m, h, bit):
    other = ((1 << m) - 1) ^ h
    for x in range(1 << m):
        if x & other:
            continue
        parity = x.bit_count() % 2
        if bit:
            yield x | (other if parity else 0)
        elif not parity:
            yield x
            yield x | other


def centroid_codim(m, words, p):
    def action(x, i):
        # The coefficient of basis word x after acting in position i.
        v = [0] * (4 * m)
        for b in (0, 1):
            orig = (x & ~(1 << i)) | (b << i)
            if orig in words:
                v[4 * i + 2 * ((x >> i) & 1) + b] = 1
        return v
    rows = []
    for x in range(1 << m):
        first = action(x, 0)
        for i in range(1, m):
            v = [a - b for a, b in zip(first, action(x, i))]
            if any(v):
                rows.append(v)
    return rank(rows, p)


def exponent(m, h, bit, a):
    other = ((1 << m) - 1) ^ h
    split = lambda b: int(0 < (a & b) < b)
    return split(h) + split(other) + bit * (a in (h, other))


def independent_checks():
    m, checked, centers = 8, 0, 0
    full = (1 << m) - 1
    for size in range(2, m - 1):
        h = (1 << size) - 1
        for b in (0, 1):
            words = set(binary_words(m, h, b))
            assert len(words) == 2**size
            for c in range(1 << m):
                u = len({w & c for w in words})
                v = len({w & (full ^ c) for w in words})
                assert u * v == len(words) << exponent(m, h, b, c)
                checked += 1
            for p in (2, 3):
                assert centroid_codim(m, words, p) == 4 * m - 1
                centers += 1
    print("Cut exponents from word projections", checked, "scalar centroids", centers)


def parity_example(m, k):
    targets = [sum(1 << i for i in range(m) if i >> j & 1) for j in range(k)]
    rows = [tuple(sum(exponent(m, h, z >> j & 1, a) for j, h in enumerate(targets))
                  for a in range(1 << m)) for z in range(1 << k)]
    assert len(set(rows)) == 1 << k
    for r in rows:
        assert max(r) <= 2 * k and all(r[1 << i] == k for i in range(m))
    full = (1 << m) - 1
    for a in range(1 << m):
        changed = {j for j in range(k) if rows[0][a] != rows[1 << j][a]}
        assert changed == {j for j, h in enumerate(targets) if a in (h, full ^ h)}
        assert Counter(r[a] for j, r in enumerate(rows) if j.bit_count() % 2 == 0) == (
            Counter(r[a] for j, r in enumerate(rows) if j.bit_count() % 2))
    return rows


def learn_single(m, value):
    # An interval is [lo,hi] in the Boolean lattice. All recursive decisions
    # below use only value(a). Materializing the full table is for testing.
    out = [None] * (1 << m)

    def visit(lo, hi, pos, phase):
        for i in range(pos, m):
            bit = 1 << i
            if not (hi ^ lo) & bit:
                continue
            gain = (value(lo | bit) - value(lo) if not phase
                    else value(hi ^ bit) - value(hi))
            if gain > 0:
                visit(lo | bit, hi, i + 1, phase)
                visit(lo, hi ^ bit, i + 1, phase)
                return
        if not phase:
            visit(lo, hi, 0, 1)
        else:
            assert value(lo) == value(hi)
            free = hi ^ lo
            x = free
            while True:
                assert out[lo | x] is None
                out[lo | x] = value(lo)
                if not x:
                    break
                x = (x - 1) & free

    visit(0, (1 << m) - 1, 0, 0)
    assert None not in out
    return tuple(out)


def learn_by_pairs(m, value):
    full = (1 << m) - 1
    groups, todo = [], set(range(m))
    singleton = value(1)
    while todo:
        i = min(todo)
        close = {j for j in todo if i != j and value((1 << i) | (1 << j)) <= singleton}
        todo.difference_update(close | {i})
        if len(close) >= 3:
            groups.append(sum(1 << j for j in close | {i}))
        else:
            groups.extend(1 << j for j in sorted(close | {i}))

    cache, result = {}, []
    for a in range(full + 1):
        # One fixed representative for each partial intersection.
        rep = sum((a & g) if (a & g) in (0, g) else (g & -g) for g in groups)
        if rep not in cache:
            cache[rep] = value(rep)
        result.append(cache[rep])
    return tuple(result)


def learn_sum(m, s, marginal, learn):
    # The caller supplies the only access to the unknown table.
    full = (1 << m) - 1
    columns = []
    data = {(): marginal(())[()]}
    observed = {}
    restarts = 0

    def extend(new):
        pending, extended = set(data), Counter()
        while pending:
            selected = pending.copy()
            tests = []
            while len(selected) > 1:
                j = next(i for i in range(len(columns))
                         if len({r[i] for r in selected}) > 1)
                tests.append(j)
                selected = min(({r for r in selected if r[j] == x}
                                for x in sorted({r[j] for r in selected})), key=len)
            assert len(tests) + 1 <= s.bit_length()
            names = tuple(columns[j] for j in tests) + (new,)
            counts = marginal(names)
            for r, n in extended.items():
                counts[tuple(r[j] for j in tests) + (r[-1],)] -= n
            old, = selected
            for values, n in counts.items():
                assert n >= 0
                if n and values[:-1] == tuple(old[j] for j in tests):
                    extended[old + (values[-1],)] += n
            pending.remove(old)
        observed[new] = len(columns)
        columns.append(new)
        return extended

    class Split(Exception):
        pass

    while True:
        start = tuple(data)
        width = len(columns)
        ans = Counter()
        try:
            for prefix in start:
                def value(a):
                    nonlocal data
                    if a == 0 or a == full:
                        return 0
                    a = min(a, full ^ a)
                    if a not in observed:
                        data = extend(a)
                        if len(data) > len(start):
                            raise Split
                    row, = [r for r in data if r[:width] == prefix]
                    return row[observed[a]]
                complete = learn(m, value)
                row, = [r for r in data if r[:width] == prefix]
                ans[complete] += data[row]
            assert restarts < s
            return ans, len(columns), restarts
        except Split:
            restarts += 1


def test(m, k):
    rows = parity_example(m, k)
    s = (1 << k) - 1
    cases = [rows[1:2], rows[:s], rows[-s:],
             [r for i, r in enumerate(rows) if i.bit_count() % 2]]
    for selected in cases:
        counts = [1 + 17**i for i in range(len(selected))]
        requests = 0

        def marginal(columns):
            nonlocal requests
            requests += 1
            assert len(columns) <= k
            result = Counter()
            for n, row in zip(counts, selected):
                result[tuple(row[i] for i in columns)] += n
            return result
        reconstructed, ncols, splits = learn_sum(m, s, marginal, learn_single)
        assert reconstructed == Counter(dict(zip(selected, counts)))
        assert requests <= 1 + s * ncols
        assert ncols <= s**2 * 4 * m * sum(comb(m, i) for i in range(2*k + 1))**2
        tree_requests, requests = requests, 0
        joined, ncols, splits = learn_sum(m, s, marginal, learn_by_pairs)
        assert joined == reconstructed
        assert requests <= 1 + s * ncols
        print("Mix", (m, k, len(selected)), "tree marginals", tree_requests,
              "pair marginals", requests, "restarts", splits)


def test_compression():
    m, k = 16, 2
    rows = parity_example(m, k)
    for expected in rows:
        seen = set()

        def value(a):
            seen.add(a)
            return expected[a]
        assert learn_by_pairs(m, value) == expected
        # Four pattern classes, each with four labels.
        assert len(seen) <= 4 * m + 3**4
        print("Pair reconstruction on 16 labels", len(seen), "of", 1 << m, "sides")

    for x in range(1, m + 1):
        # Test a rational shifted tangent below which just the pivot and x lie.
        points = [(0, -(m*m+1))] + [(j, j*j) for j in range(1, m+1)]
        side = {j for j, (a, b) in enumerate(points) if 2*b < 4*x*a - 2*x*x + 1}
        assert side == {0, x}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    independent_checks()
    test(8, 2)
    test(12, 3)
    test_compression()
    print("PASS")
