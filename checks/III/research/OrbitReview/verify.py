"""Small exact tests of legal rank queries. Uses only the Python standard library.

The test oracle assembles rows over the prime field and performs sparse elimination.
No splitting field or orbit formula is used for any measured rank.
"""

from collections import Counter
from heapq import heappop, heappush
from itertools import product
from math import comb, factorial


def monics(n, p):
    for c in product(range(p), repeat=n):
        yield c + (1,)


def divides(g, f, p):
    r = list(f)
    for i in range(len(f) - len(g), -1, -1):
        a = r[i + len(g) - 1]
        for j, c in enumerate(g):
            r[i + j] = (r[i + j] - c * a) % p
    return not any(r)


def irreducibles(n, p):
    divisors = [g for d in range(1, n // 2 + 1) for g in monics(d, p)]
    return [f for f in monics(n, p) if not any(divides(g, f, p) for g in divisors)]


def companion_rows(f, p):
    n = len(f) - 1
    return [
        ([(i - 1, 1)] if i else []) + ([(n - 1, (-f[i]) % p)] if f[i] else [])
        for i in range(n)
    ]


def power_traces(f, p):
    n = len(f) - 1
    t = companion_rows(f, p)
    a = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(2 * n):
        yield sum(a[i][i] for i in range(n)) % p
        a = [[sum(v * a[k][j] for k, v in row) % p for j in range(n)] for row in t]


def check_hankel(f, p, trace):
    n = len(f) - 1
    mat = [trace[i:i + n + 1] for i in range(n)]
    for j in range(n):
        i = next(i for i in range(j, n) if mat[i][j] % p)
        mat[i], mat[j] = mat[j], mat[i]
        inv = pow(mat[j][j], -1, p)
        mat[j] = [a * inv % p for a in mat[j]]
        for i in range(n):
            if i != j:
                mat[i] = [(a - mat[i][j] * b) % p for a, b in zip(mat[i], mat[j])]
    assert [(-row[n]) % p for row in mat] == list(f[:-1])


class Probe:
    """A list of legal occurrence slots and equations, with a streaming rank oracle."""

    def __init__(self, f, p, order):
        self.p = p
        self.n = len(f) - 1
        self.order = order
        self.size = self.n ** order
        self.companion = companion_rows(f, p)
        self.slots = []
        self.row_count = 0
        self.pivots = {}

    def slot(self, kind="H", coord=None):
        self.slots.append((kind, coord))
        return len(self.slots) - 1

    def absorb(self, terms):
        """Eliminate all earlier pivots before storing a normalized row."""
        self.row_count += 1
        p = self.p
        free = {}
        queue = []

        def add(k, a):
            if k not in free and k in self.pivots:
                heappush(queue, (self.pivots[k][0], k))
            free[k] = (free.get(k, 0) + a) % p

        for k, a in terms:
            add(k, a)
        # Every pivot expression references only columns that were free when
        # it entered the basis. Process earlier pivots first to combine paths.
        while queue:
            _, k = heappop(queue)
            a = free.pop(k)
            if a:
                for u, v in self.pivots[k][1]:
                    add(u, -a * v)
        free = {k: a for k, a in free.items() if a}
        if free:
            k = max(free)
            scale = pow(free.pop(k), -1, p)
            self.pivots[k] = (len(self.pivots),
                              [(u, scale * a % p) for u, a in free.items()])

    def hrow(self, terms):
        assert all(self.slots[v] == ("H", None) for v, _ in terms)
        for r in range(self.size):
            self.absorb([(v * self.size + r, a) for v, a in terms])

    def fullrow(self, coord, terms):
        """Compile one target U at coord, all other factors H."""
        stride = self.n ** coord
        for r in range(self.size):
            top, bottom = [], []
            for v, a in terms:
                kind, where = self.slots[v]
                assert where == coord or (kind, where) == ("H", None)
                idx = v * self.size + r
                if kind in "HDG":
                    top.append((idx, a))
                if kind in "VD":
                    bottom.append((idx, a))
                if kind == "G":
                    i = (r // stride) % self.n
                    bottom.extend((idx + (k - i) * stride, a * c)
                                  for k, c in self.companion[i])
            self.absorb(top)
            self.absorb(bottom)

    def mul(self, x, coord):
        g, v, d = [self.slot(kind, coord) for kind in "GVD"]
        z = self.slot()
        self.fullrow(coord, [(x, 1), (v, 1), (g, -1)])
        self.fullrow(coord, [(z, 1), (v, 1), (d, -1)])
        return z

    def power(self, x, coord, exponent):
        for _ in range(exponent):
            x = self.mul(x, coord)
        return x

    def linear(self, terms):
        z = self.slot()
        self.hrow(terms + [(z, -1)])
        return z

    def align(self, u, length):
        a, b = divmod(length, self.order)
        parts = [a + (i < b) for i in range(self.order)]
        for i in range(self.order - 1):
            left = self.power(u, i, self.p ** parts[i])
            right = self.mul(u, i + 1)
            self.hrow([(left, 1), (right, -1)])
        return parts

    def coefficient(self, prefix, candidate):
        r = len(prefix) + 1
        u = self.slot()
        parts = self.align(u, self.n - r + 1)
        v = [u] + [self.linear([(u, a)]) for a in prefix + [candidate]]
        for coord, d in enumerate(parts):
            for h in range(d):
                w = [u]
                for a in v[1:]:
                    z = self.power(w[-1], coord, self.p ** h)
                    w.append(self.linear([(z, 1), (a, 1)]))
                v = w
        self.hrow([(v[-1], 1)])

    def measurement(self, prefix, weights, candidate, mask=None):
        u = self.slot()
        if mask is not None:
            for i in range(self.order):
                start = u
                assert mask[-1] == 1
                for c in reversed(mask[:-1]):
                    u = self.linear([(self.mul(u, i), 1), (start, c)])
        parts = self.align(u, len(weights) - len(prefix))
        v = [u] + [self.linear([(u, a)]) for a in prefix]
        levels = [(h, i) for i, d in enumerate(parts) for h in range(d)]
        for h, i in levels:
            w = [u]
            for a in v[1:]:
                z = self.power(w[-1], i, self.p ** h)
                w.append(self.linear([(z, 1), (a, 1)]))
            v = w
        for h, i in sorted(levels, reverse=True):
            w = [u]
            for t, a in enumerate(v, 1):
                terms = [(self.power(a, i, self.p ** h), -1)]
                if t < len(v):
                    terms.append((v[t], 1))
                w.append(self.linear(terms))
            v = w
        assert len(v) == len(weights) + 1
        self.hrow(list(zip(v[1:], weights)) + [(u, -candidate)])

    def jordan(self, s, h, c):
        u = self.slot()
        a, b = divmod(s, self.order)
        parts = [a + (i < b) for i in range(self.order)]
        offset = 0
        for i, length in enumerate(parts):
            left = self.power(u, i, self.p ** (length + c))
            right = self.power(u, (i + 1) % self.order, self.p ** c)
            self.hrow([(left, 1), (right, -1)])
            if offset <= (-c) % s < offset + length:
                mark = i, (-c) % s - offset
            offset += length
        if h:
            i, t = mark
            w = u
            for _ in range(h):
                w = self.linear([(self.mul(w, 0), 1),
                                 (self.power(w, i, self.p ** (t+c)), -1)])
            self.hrow([(w, 1)])

    def hyperplane(self, matrices):
        m = len(matrices[0])
        seeds = [self.slot() for _ in range(m)]
        vectors = []
        assert len(matrices) % self.order == 0
        levels = [(h, i) for h in reversed(range(len(matrices) // self.order))
                  for i in range(self.order)]
        for u in seeds:
            v = [u]
            for h, i in levels:
                w = [u]
                for t, a in enumerate(v, 1):
                    terms = [(self.power(a, i, self.p ** (h*m)), 1)]
                    if t < len(v):
                        terms.append((v[t], 1))
                    w.append(self.linear(terms))
                v = w
            vectors.append(v[1:])
        for i in range(m):
            row = [(seeds[i], -1)]
            for k, matrix in enumerate(matrices):
                for j, c in enumerate(matrix[i]):
                    if c:
                        row.append((vectors[j][k], c))
            self.hrow(row)

    def trace(self, m, candidate):
        u = self.slot()
        parts = self.align(u, self.n)
        ix = [(i, h) for i, d in enumerate(parts) for h in range(d)]
        digits = []
        num = m
        while num:
            num, rem = divmod(num, self.p)
            digits.append(rem)
        out = [(u, -candidate)]
        start = 0
        for i, d in enumerate(parts):
            if not d:
                continue
            groups = {}
            for h in range(d):
                term = u
                spill_degree = 0
                for nu in range(d - h, len(digits)):
                    j, r = ix[(start + h + nu) % self.n]
                    power = digits[nu] * self.p ** r
                    term = self.power(term, j, power)
                    spill_degree += power
                assert spill_degree <= (m * self.p ** h) // (self.p ** d)
                degree = m * self.p ** h % (self.p ** d)
                groups.setdefault(degree, []).append((term, 1))
            degree = max(groups)
            z = self.linear(groups[degree])
            for t in range(degree - 1, -1, -1):
                z = self.mul(z, i)
                if t in groups:
                    z = self.linear(groups[t] + [(z, 1)])
            out.append((z, 1))
            start += d
        self.hrow(out)

    def target(self, g):
        assert self.order == 1
        slots = [[self.slot(kind, 0 if kind != "H" else None)
                  for _ in range(self.n)] for kind in "HVDG"]
        h, v, d, z = slots
        for i, row in enumerate(companion_rows(g, self.p)):
            self.fullrow(0, [(h[i], 1), (v[i], 1), (d[i], 1)])
            self.fullrow(0, [(h[i], 1), (z[i], 1)] + [(v[k], a) for k, a in row])

    @property
    def cost(self):
        return self.row_count + self.size * len(self.slots)

    @property
    def nullity(self):
        return self.size * len(self.slots) - len(self.pivots)


def check_census():
    total = 0
    for n in range(2, 10):
        for j in range(1, 6):
            gaps = Counter()
            mult = Counter()
            for tail in product(range(n), repeat=j - 1):
                b = sorted((0,) + tail)
                gap = max(y - x for x, y in zip(b, b[1:] + [n]))
                gaps[gap] += 1
                rep = min(tuple(sorted((x - t) % n for x in b)) for t in b)
                mult[rep] += 1
                total += 1
            for b, count in mult.items():
                h = sum(sorted((x + t) % n for x in b) == list(b) for t in range(n))
                m = factorial(j)
                for r in Counter(b).values():
                    m //= factorial(r)
                assert j % h == 0 and count * h == m
            for h in range((n + j - 1) // j, n + 1):
                assert sum(v for g, v in gaps.items() if g <= h) <= (
                    factorial(j - 1) * comb(j*h - n + j - 1, j - 1))
    return total


def check_hyperplanes(f, order, degree=None):
    """Check every extension coefficient choice by direct field arithmetic too."""
    n = len(f) - 1
    m = degree or n // order
    assert n % (m * order) == 0
    chunks = n // (m * order)
    poly = sum(c << i for i, c in enumerate(f))

    def mul(x, y):
        out = 0
        while y:
            if y & 1:
                out ^= x
            y >>= 1
            x <<= 1
            if x >> n:
                x ^= poly
        return out

    def frob(x, t):
        for _ in range(t):
            x = mul(x, x)
        return x

    elems = [x for x in range(1 << n) if frob(x, m) == x]
    table = [0]
    for x in elems:
        if x not in table:
            table += [y ^ x for y in table]
    assert sorted(table) == elems and len(table) == 1 << m
    matrices = {}
    for a in elems:
        cols = [table.index(mul(a, table[1 << i])) for i in range(m)]
        matrices[a] = [[(z >> i) & 1 for z in cols] for i in range(m)]
    roots = [frob(2, t) for t in range(n)]
    vectors = Counter()
    for x in product(roots, repeat=order):
        v = [1]
        for y in [frob(z, m * h) for z in x for h in range(chunks)]:
            w = v + [0]
            for t, c in enumerate(v, 1):
                w[t] ^= mul(y, c)
            v = w
        vectors[tuple(v[1:])] += 1
    good = {v for v in vectors if all(c in elems for c in v)}
    assert len(good) == m and all(vectors[v] == chunks * factorial(order) for v in good)
    hits = Counter()
    max_cost = 0
    for a in product(elems, repeat=order*chunks):
        oracle = Probe(f, 2, order)
        oracle.hyperplane([matrices[t] for t in a])
        matched = 0
        for v, mult in vectors.items():
            total = 0
            for t, c in zip(a, v):
                total ^= mul(t, c)
            if total == 1:
                matched += mult
                hits[v] += 1
        assert oracle.nullity == m * matched
        max_cost = max(max_cost, oracle.cost)
    for v in vectors:
        if v in good:
            assert hits[v] == len(elems) ** (order*chunks - 1)
        else:
            assert hits[v] * len(elems) ** 2 <= len(elems) ** (order*chunks)
    return len(elems) ** (order*chunks), max_cost


def check_regular():
    p2 = (1, 1, 1)
    p2sq = (1, 0, 1, 0, 1)
    p3 = (1, 1, 0, 1)
    p5 = (1, 0, 1, 0, 0, 1)
    assert p5 in irreducibles(5, 2)
    heights = []

    def make(blocks):
        rows = []
        for f in blocks:
            k = len(rows)
            rows.extend([[(j + k, v) for j, v in r] for r in companion_rows(f, 2)])
        a = Probe([0] * (len(rows) + 1), 2, 2)
        a.companion = rows
        return a

    for blocks, lengths in [([p2sq, p3], [2]), ([p2sq, p2, p2], [2, 1, 1]),
                            ([p2sq, p5], [2])]:
        for h in [1, 2, 3]:
            a = make(blocks)
            c = (a.n - 1).bit_length()
            a.jordan(2, h, c)
            assert a.nullity == 2 * sum(lengths) * sum(min(h, t) for t in lengths)
            heights.append(a.cost)
    for s, expected in [(5, 5), (6, 2), (7, 0), (8, 2), (9, 0)]:
        a = make([p2sq, p5])
        a.jordan(s, 0, 0)
        assert a.nullity == expected
        heights.append(a.cost)
    for t in range(5):
        weights = [int(s == t) for s in range(5)]
        prefix = list(p5[-2::-1])[:t]
        for c in [0, 1]:
            a = make([p2sq, p5])
            a.measurement(prefix, weights, c, mask=p2sq)
            assert a.nullity == 81 - 25 + 5 * (c == p5[4 - t])
            heights.append(a.cost)
    return len(heights), max(heights)


def main():
    print("ordered relative tuples", check_census())
    count = Counter()
    max_cost = 0
    for p, n, orders in [(2, 2, (1, 2, 3)), (2, 3, (1, 2, 3)),
                         (2, 4, (1, 2, 3)), (2, 5, (2,)),
                         (3, 2, (1, 2)), (3, 3, (1, 2))]:
        polys = irreducibles(n, p)
        for f in polys:
            traces = list(power_traces(f, p))
            check_hankel(f, p, traces)
            for g in polys:
                a = Probe(f, p, 1)
                a.target(g)
                assert a.cost == 8*n*n and a.nullity == n * (g == f)
                count["pair"] += 1
            for order in orders:
                prefix = []
                for r in range(1, n + 1):
                    valid = []
                    for c in range(p):
                        a = Probe(f, p, order)
                        a.coefficient(prefix, c)
                        assert a.nullity == n * (c == f[n-r]), (p, f, order, r, c)
                        if a.nullity:
                            valid.append(c)
                        count["coefficient"] += 1
                        max_cost = max(max_cost, a.cost)
                    assert len(valid) == 1
                    prefix.extend(valid)
                assert prefix == list(f[-2::-1])
                for b in range(n):
                    for weights in [[int(i == b) for i in range(n)],
                                    [(i * i + b * i + 1) % p for i in range(n)]]:
                        tr = sum(v * w for v, w in zip(prefix, weights)) % p
                        for c in range(p):
                            a = Probe(f, p, order)
                            a.measurement(prefix[:b], weights, c)
                            assert a.nullity == n * (c == tr), (p, f, order, b, c)
                            count["prefix measurement"] += 1
                            max_cost = max(max_cost, a.cost)
                for m, tr in enumerate(traces[1:], 1):
                    for c in range(p):
                        a = Probe(f, p, order)
                        a.trace(m, c)
                        assert a.nullity == n * (c == tr), (p, f, order, m, c)
                        count["trace"] += 1
                        max_cost = max(max_cost, a.cost)
        print("field", p, "degree", n, "irreducibles", len(polys), "orders", orders)
    for n, j in [(2, 1), (3, 3), (4, 2), (6, 2)]:
        fs = irreducibles(n, 2)
        for f in fs if n <= 4 else fs[:1]:
            probes, height = check_hyperplanes(f, j)
            count["extension hyperplane"] += probes
            max_cost = max(max_cost, height)
    for n, j, b in [(4, 2, 1), (6, 1, 2)]:
        probes, height = check_hyperplanes(irreducibles(n, 2)[0], j, b)
        count["blocked extension hyperplane"] += probes
        max_cost = max(max_cost, height)
    count["regular"], height = check_regular()
    max_cost = max(max_cost, height)
    print(dict(count), "maximum measured dimension cost", max_cost)


if __name__ == "__main__":
    main()
