"""Finite diagnostics for the projection audit. Run with python -B check.py."""
from collections import Counter, defaultdict
from bisect import bisect_right
from functools import cache
from itertools import product
from random import Random


# F2^2 has four vectors. A matrix is its table of values on these vectors.
V = range(4)
MAT = tuple((0, a, b, a ^ b) for a, b in product(V, repeat=2))
GL = tuple(a for a in MAT if len(set(a)) == 4)
IDENT = tuple(V)


@cache
def comp(a, b):
    return tuple(a[x] for x in b)


def mask(points):
    return sum(1 << p for p in set(points))


@cache
def data(i, d, o):
    kernel = mask(x for x in V if i[x] == 0)
    image = mask(o)
    relation = mask(4 * a + o[x] for a, x in product(V, repeat=2) if d[x] == i[a])
    return kernel, image, relation, len(set(d)).bit_length() - 1


@cache
def transport(info, a, b):
    kernel, image, relation, rank = info
    new_kernel = mask(x for x in V if kernel & (1 << a[x]))
    new_image = mask(b[y] for y in V if image & (1 << y))
    new_relation = mask(
        4 * x + b[y] for x, y in product(V, repeat=2)
        if relation & (1 << (4 * a[x] + y))
    )
    return new_kernel, new_image, new_relation, rank


def check_static():
    full, simple = {}, {}
    checks = 0
    for i, d, o in product(MAT, repeat=3):
        info = data(i, d, o)
        orbit = min((comp(g, i), comp(comp(g, d), f), comp(o, f))
                    for f, g in product(GL, repeat=2))
        assert full.setdefault(info, orbit) == orbit
        if d == IDENT:
            pair = (info[0], info[1], comp(o, i))
            # g and its inverse must change the same middle space.
            reduced = min((comp(g, i), comp(o, inv)) for g, inv in product(GL, repeat=2)
                          if comp(g, inv) == IDENT)
            assert simple.setdefault(pair, reduced) == reduced
        for a, b in product(MAT, repeat=2):
            assert data(comp(i, a), d, comp(b, o)) == transport(info, a, b)
            checks += 1
    assert len(set(full.values())) == len(full)
    assert len(set(simple.values())) == len(simple)
    print('static triples', len(MAT) ** 3, 'orbits', len(full),
          'one-space orbits', len(simple), 'transports', checks)


def check_nested():
    checks = 0
    for d, d1, f, g in product(MAT, repeat=4):
        if comp(g, d) != comp(d1, f):
            continue
        for i, o1 in product(MAT, repeat=2):
            old = data(i, d, comp(o1, f))
            new = data(comp(g, i), d1, o1)
            assert all((x & y) == x for x, y in zip(old[:3], new[:3]))
            checks += 1
    print('commuting stars with nested flags', checks)


SPACES = tuple(sorted({frozenset(a) for a in MAT}, key=lambda w: (len(w), sorted(w))))
PAIRS = tuple((e, w) for e, w in product(SPACES, repeat=2) if w <= e)


def dim(space):
    return len(space).bit_length() - 1


@cache
def arrows(pair):
    e, w = pair
    result = []
    for target in PAIRS:
        e1, w1 = target
        seen = set()
        for f in MAT:
            key = tuple(f[x] for x in e)
            im_e = {f[x] for x in e}
            im_w = {f[x] for x in w}
            if key in seen or not (im_e <= e1 and im_w <= w1):
                continue
            seen.add(key)
            rank = dim(im_e)
            result.append((target, f, dim(e) - rank, dim(e1) - rank, dim(w1) - dim(im_w)))
    return result


def check_bars_and_flags():
    summaries = set()
    checks = 0

    def visit(start, pair, steps, births, deaths, flag_gains, changes, zeros, composite):
        nonlocal checks
        e, w = pair
        assert flag_gains <= births - dim(start[1])
        assert births == dim(e) + deaths
        if steps == 3:
            rank = dim({composite[x] for x in start[0]})
            assert dim(start[0]) + dim(e) - rank <= births
            summaries.add((births, changes, zeros))
            checks += 1
            return
        for target, f, lost, born, extra in arrows(pair):
            bit = int(bool(lost or born or extra)) << steps
            z = int(dim(target[0]) == 0) << (steps + 1)
            visit(start, target, steps + 1, births + born, deaths + lost, flag_gains + extra,
                  changes | bit, zeros | z, comp(f, composite))

    for start in PAIRS:
        visit(start, start, 0, dim(start[0]), 0, 0, 0, int(dim(start[0]) == 0), IDENT)
    pairs = 0
    for (r, c, z), (s, d, y) in product(summaries, repeat=2):
        if not (z & y):
            assert 1 + (c | d).bit_count() <= 3 * (r + s) - 1
            pairs += 1
    print('four-time subspace chains', checks, 'pairs of cut summaries', pairs)


BOUND = 5
BARS = tuple((x, y) for x in range(-BOUND, BOUND) for y in range(x + 1, BOUND + 1))


def alive(bar):
    return bar is not None and bar[0] <= 0 < bar[1]


def excise(path, delay):
    n = sum(map(alive, path[1:-1]))
    left, right = set(), set()
    if all(map(alive, path)):
        left.update(range(*sorted((path[0][0], path[-1][0]))))
        right.update(range(*sorted((path[0][1], path[-1][1]))))
    else:
        for orient in (path, path[::-1]):
            if not alive(orient[0]):
                continue
            steps = next(i for i, bar in enumerate(orient) if not alive(bar))
            x, y = orient[0]
            assert min(-x, y) <= steps * delay
            if -x <= y:
                left.update(range(x, 0))
            else:
                right.update(range(0, y))
    assert max(len(left), len(right)) <= (n + 1) * delay
    endpoints = [bar for bar in (path[0], path[-1]) if bar is not None]
    if left:
        assert min(left) in {bar[0] for bar in endpoints}
        assert left == set(range(min(left), max(left) + 1)) and max(left) < 0
    if right:
        assert max(right) + 1 in {bar[1] for bar in endpoints}
        assert right == set(range(min(right), max(right) + 1)) and min(right) >= 0
    return n, frozenset(left), frozenset(right)


@cache
def check_endpoints(b, c, left, right):
    for x, y in product(range(-BOUND, 0), range(BOUND)):
        if x not in left and y not in right:
            assert (b[0] <= x and y < b[1]) == (c is not None and c[0] <= x and y < c[1])


def check_paths(delay, max_edges):
    variants = defaultdict(set)
    count = 0

    def consider(path):
        nonlocal count
        info = excise(path, delay)
        check_endpoints(path[0], path[-1], info[1], info[2])
        variants[path[0], path[-1]].add(info)
        count += 1

    @cache
    def neighbors(b):
        return [c for c in BARS if max(abs(b[0] - c[0]), abs(b[1] - c[1])) <= delay]

    def visit(path):
        b = path[-1]
        if len(path) > max_edges:
            return
        if b[1] - b[0] <= 2 * delay:
            consider(path + (None,))
        for c in neighbors(b):
            consider(path + (c,))
            visit(path + (c,))

    for b in BARS:
        visit((b,))

    rng = Random(321 + delay)
    keys = sorted(variants, key=lambda key: (key[0], key[1] or ()))
    choices = {key: sorted(v, key=lambda item: (item[0], sorted(item[1]), sorted(item[2])))
               for key, v in variants.items()}
    for _ in range(1000):
        j = rng.randrange(1, 11)
        sample = rng.choices(keys, k=rng.randrange(1, 11)) * rng.randrange(1, 6)
        assignments = [[rng.choice(choices[key]) for key in sample] for _ in range(j)]
        h = sum(n for row in assignments for n, _, _ in row)
        best = min(assignments, key=lambda row: sum(info[0] for info in row))
        m = len({t for key in sample for bar in key if bar is not None for t in bar})
        for side in (1, 2):
            cuts = {}
            for info in best:
                piece = info[side]
                if not piece:
                    continue
                anchor = min(piece) if side == 1 else max(piece) + 1
                if anchor not in cuts or len(piece) > len(cuts[anchor]):
                    cuts[anchor] = piece
            assert len(cuts) <= m
            union = set().union(*(info[side] for info in best))
            assert set().union(*cuts.values()) == union
            assert j * len(union) <= delay * (h + j * m)
    print('delay', delay, 'edges at most', max_edges, 'paths', count, 'assignment families', 1000)


def check_windows():
    count = 0
    for (x, y), width in product(BARS, range(1, 12)):
        samples = [int(x <= r - width and r < y) for r in range(width)]
        births = samples[0] + sum(a < b for a, b in zip(samples, samples[1:]))
        assert births == int(max(0, x + width) < min(width, y))
        assert births <= int(x <= 0 < y)
        count += 1
    print('moving windows', count)


def check_events():
    # With n inherited cells and b interior losses, at most n-b plateaus survive.
    cost = [0]
    for n in range(1, 81):
        upper = max((n - b) * (b + 1) + cost[n - b - 1] for b in range(n))
        assert upper == n * (n + 1) // 2
        cost.append(upper)
    print('event budgets', len(cost) - 1)


def check_example():
    samples = budgets = 0
    for n in range(2, 19):
        # The unit square has side 2n and every delay is a multiple of 2.
        # Odd coordinates represent the interiors of all relevant grid cells.
        unit = 2 * n
        cells = {(0, 1): 1, (1, 0): 1, (1, 1): 2}

        def dim_cell(x, y):
            return cells.get((x // unit, y // unit), 0)

        def margin(point, expected, h):
            a, b = point
            assert (a // unit, b // unit) == expected
            assert all(h < t % unit < unit - h for t in point)

        for delay in range(2, 2 * n + 1, 2):
            total = 0
            for x0, y0 in product(range(1, 4 * n, 2), repeat=2):
                x, y = sorted((x0, y0))
                active = sum(min(dim_cell(x0 - h, y0 - h), dim_cell(x0 + h, y0 + h))
                             for h in range(delay, unit + 1, delay))
                u, v = min(x, y - unit, 2 * unit - y), min(x - unit, y - unit, 2 * unit - y)
                h1 = max(0, (u - 1) // delay) * delay
                h0 = max(0, (v - 1) // delay) * delay
                assert h1 + h0 == active * delay
                a = (min(x, n), y)
                c = (max(x, 3 * n), y)
                if h1:
                    assert a[0] <= x <= c[0] and a[1] == y == c[1]
                    margin(a, (0, 1), h1)
                    margin((c[0], n), (1, 0), h1)
                    margin(c, (1, 1), h1)
                if h0:
                    margin(a, (0, 1), h0)
                    margin((x, n), (1, 0), h0)
                    margin((x, y), (1, 1), h0)
                total += 2 * active * 4  # two inputs, cell area four
                samples += 1
            formula = 4 * sum(unit * (unit - 2 * h) + (unit - 2 * h) ** 2
                              for h in range(delay, n, delay))
            assert total == formula
            budgets += 1
    print('three-square point tests', samples, 'exact budgets', budgets)


def check_nested_samples():
    cases = boundaries = checks = 0
    for sizes in product(range(2, 6), repeat=3):
        a, b, c = sizes
        cuts = (0, 2 * a, 2 * (a + b), 2 * (a + b + c))
        rho = 2 * min(sizes)
        representatives = {-rho, a, 2 * a + b, 2 * (a + b) + c, cuts[-1] + rho}

        def cell(x):
            return bisect_right(cuts, x)

        for delay in range(1, rho // 2 + 1):
            shifts = range(delay, rho // 2, delay)
            for x in range(-rho - 2, cuts[-1] + rho + 3):
                prev = representatives | {x}
                last_lo = last_hi = x
                for h in shifts:
                    include = cell(x - h) == cell(x + h)
                    grid = representatives | ({x} if include else set())
                    assert grid <= prev
                    assert all(cell(r - h) == cell(r + h) for r in grid)
                    lo, hi = max(r for r in grid if r <= x), min(r for r in grid if r >= x)
                    assert lo <= last_lo <= x <= last_hi <= hi
                    assert cell(lo) == cell(x - h) and cell(hi) == cell(x + h)
                    boundaries += int(x - h in cuts or x + h in cuts)
                    for k in shifts:
                        # The rank of the k-th erosion at the sampled arrow equals
                        # the rank of the original arrow at max(h,k) about x.
                        assert cell(lo - k) == cell(x - max(h, k))
                        assert cell(hi + k) == cell(x + max(h, k))
                        checks += 1
                    prev, last_lo, last_hi = grid, lo, hi
                    cases += 1
    print('nested grid levels', cases, 'boundary equalities', boundaries, 'two-scale tests', checks)


def check_thinning():
    checked = 0
    for a, b, c in product(range(1, 7), repeat=3):
        cuts = (0, 2 * a, 2 * (a + b), 2 * (a + b + c))
        cells = list(zip(cuts, cuts[1:]))
        coords = range(-9, cuts[-1] + 10)
        prev = set(coords)
        for h in range(1, 8):
            deep = {x for x in coords if bisect_right(cuts, x - h) == bisect_right(cuts, x + h)}
            assert deep <= prev
            prev = deep
            all_cells = [(-100, 0), *cells, (cuts[-1], 100)]
            surviving = [(i, l, r) for i, (l, r) in enumerate(all_cells) if r - l > 2 * h]
            for x in coords:
                lo = max(i for i, l, r in surviving if l + h <= x)
                hi = min(i for i, l, r in surviving if x < r - h)
                assert lo == bisect_right(cuts, max(y for y in deep if y <= x))
                assert hi == bisect_right(cuts, min(y for y in deep if y >= x))
                for i, (l, r) in enumerate(cells, 1):
                    assert (lo == hi == i) == (l + h <= x < r - h)
                checked += 1
    print('coordinates under cell removal', checked)


def predicted_intervals(m, n, copies, e, cuts):
    # The restriction of a single bar to survivors is a consecutive run there.
    cells = list(zip(cuts, cuts[1:]))
    prior, need = Counter(), Counter()
    ell = 0
    while True:
        ell += 1
        h = ell * e
        cells = [(u, v) for u, v in cells if v - u > 2 * h]
        if not cells:
            return need

        def compress(bars):
            result = Counter()
            for (x, y), count in bars.items():
                kept = [(u, v) for u, v in cells if x <= u and v <= y]
                if kept:
                    result[kept[0][0], kept[-1][1]] += count
            return result

        left, right, prior = map(compress, (m, n, prior))
        for a, b in left.keys() | right.keys():
            added = max(0, ell * copies * abs(left[a, b] - right[a, b]) - prior[a, b])
            prior[a, b] += added
            need[a + h, b - h] += added


def check_containment(needed, available):
    target = list(needed.elements())
    principal = {}

    def fit(i, seen):
        a, b = target[i]
        for k, (x, y) in enumerate(available):
            if k in seen or not (x <= a and b <= y):
                continue
            seen.add(k)
            if k not in principal or fit(principal[k], seen):
                principal[k] = i
                return True
        return False

    assert all(fit(i, set()) for i in range(len(target)))


def check_dynamic_reservations():
    rng = Random(147)
    count = 0
    for _ in range(2000):
        e = rng.randint(1, 3)
        j = rng.randint(1, 4)
        # One path per original left bar, with deletion or another original on the right.
        m, n, aux = Counter(), Counter(), []
        for _ in range(rng.randint(1, 6)):
            x, y = sorted(rng.sample(range(-17, 18), 2))
            m[x, y] += 1
            while rng.random() < 0.86 and y - x > 2 * e:
                z, w = x + rng.randint(-e, e), y + rng.randint(-e, e)
                if rng.random() < 0.2:
                    x, y = z, w
                    n[x, y] += 1
                    break
                x, y = z, w
                aux.extend([(x, y)] * j)
            else:
                if y - x > 2 * e or rng.random() < 0.35:
                    n[x, y] += 1
        cuts = sorted({t for bar in m.keys() | n.keys() for t in bar})
        needed = predicted_intervals(m, n, j, e, cuts)
        check_containment(needed, aux)
        count += sum(needed.values())
    print('replicated common-barcode comparisons', 2000, 'reserved bars', count)


if __name__ == '__main__':
    assert __debug__, 'Run without -O'
    check_static()
    check_nested()
    check_bars_and_flags()
    check_paths(1, 4)
    check_paths(2, 2)
    check_windows()
    check_events()
    check_example()
    check_nested_samples()
    check_thinning()
    check_dynamic_reservations()
