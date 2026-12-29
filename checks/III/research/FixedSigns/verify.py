"""Small exact checks for FixedSigns. Python 3.10+, no dependencies."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod

SIGNS = (-1, 1)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def sign_axes(length):
    # Negating an entire group does not change absolute values.
    return [(1,) + tail for tail in product(SIGNS, repeat=length - 1)]


def tensor(factors):
    return tuple(map(prod, product(*factors)))


def contract(factors, x):
    return dot(tensor(factors), x)


def trimmed_profile(values, r):
    n, power = len(values), 2**r
    assert n % power == 0
    energy = sum(y*y for y in values)
    for t, y in enumerate(sorted(map(abs, values), reverse=True)):
        bound = min(n-t, power * max(0, n-power*t))
        assert energy >= bound
        energy -= y*y


def small_forms():
    # Every ternary 2x2x2 tensor, with the full reduced sign design.
    rows = list(map(tensor, product(sign_axes(2), repeat=3)))
    minimizers = set(rows) | {tuple(-v for v in r) for r in rows}
    histogram = Counter()
    for x in product((-1, 0, 1), repeat=8):
        size = dot(x, x)
        if not size:
            continue
        y = [dot(row, x) for row in rows]
        assert dot(y, y) == len(rows) * size
        support = sum(v != 0 for v in y)
        assert (support == 1) == (x in minimizers)
        scale = min(abs(v) & -abs(v) for v in y if v)
        assert scale <= 8
        assert sum(v // scale % 2 for v in y)*scale >= len(rows)
        # Integral version of the clipped population inequality.
        assert sum(min(16**3 * v*v, size) for v in y)*8 >= len(rows)*size
        trimmed_profile(y, 3)
        histogram[support] += 1
    assert sum(histogram.values()) == 3**8-1 and histogram[1] == 16
    print("ternary 2x2x2 support histogram", sorted(histogram.items()))


def contains(box, pair):
    return all(box[i] <= pair[i] <= pair[2+i] <= box[2+i] for i in range(2))


def multiplicities(rank, grid):
    # Differences use possible exterior entries only through rank.get.
    def value(a, b, c, d):
        return sum((-1)**sum(v)*rank.get((a-v[0], b-v[1], c+v[2], d+v[3]), 0)
                   for v in product((0, 1), repeat=4))
    return {box: val for box in grid if (val := value(*box))}


def check_grids():
    grid = [t for t in product(range(4), repeat=4) if contains(t, t)]
    assert len(grid) == 100
    for box in grid:
        ranks = {t: int(contains(box, t)) for t in grid}
        assert multiplicities(ranks, grid) == {box: 1}

    def check_split(rank):
        signed = multiplicities(rank, grid)
        for pair in grid:
            assert rank.get(pair, 0) == sum(v for box, v in signed.items()
                                            if contains(box, pair))
        return sum(v > 0 for v in signed.values()), sum(v < 0 for v in signed.values())

    assert max(sum(check_split({t: 1})) for t in grid) == 16
    # All 16 extremal products with one fixed choice of pairs, 4096 sign rows.
    axes = sign_axes(4)
    masks = list(product(axes, repeat=4))
    counts, overlapping = [], []
    for theta in product(SIGNS, repeat=4):
        rank = {tuple(2*(j >= 2)+bits[j] for j in range(4)):
                prod(theta[j]**bits[j] for j in range(4))
                for bits in product((0, 1), repeat=4)}
        counts.append(check_split(rank))
        close = {(x, y, u-1, v-1): value for (x, y, u, v), value in rank.items()}
        overlapping.append(check_split(close))
        y = [prod(a[index]+theta[j]*a[index+1] for j, a in enumerate(row)
                  for index in (2*(j >= 2),)) for row in masks]
        assert Counter(map(abs, y)) == {0: 3840, 16: 256}
        trimmed_profile(y, 4)
    assert max(map(max, overlapping)) == 20
    print("4x4 grid, 100 unit differences, 16 pair products", sorted(set(counts)))
    print("overlapping pairs, max types per input", max(map(max, overlapping)))
    # A balanced pair product and a singleton exchange optimality at 1/17.
    n = len(masks)
    for erased in range(n+1):
        branch = min(n-erased, max(0, 256*(256-erased)))
        if 17*erased <= n:
            assert branch == n-erased
        if erased >= 256:
            assert branch == 0

    # A model ambiguity with 254 known erasures and one unknown replacement.
    # Take the two nonzero coordinates left after erasing 254 of the 256.
    residual = [v for v in y if v][-2:]
    transcript = [residual[0], 0]
    assert sum(a != b for a, b in zip(transcript, residual)) == 1
    assert sum(a != 0 for a in transcript) == 1


def positive_definite(g):
    """Rational Schur complements, all input matrices symmetric."""
    while g:
        if g[0][0] <= 0:
            return False
        g = [[g[i][j]-Q(g[i][0]*g[0][j], g[0][0])
              for j in range(1, len(g))] for i in range(1, len(g))]
    return True


def inverse(matrix):
    n = len(matrix)
    m = [list(map(Q, row)) + [Q(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for i in range(n):
        j = next(j for j in range(i, n) if m[j][i])
        m[i], m[j] = m[j], m[i]
        m[i] = [x/m[i][i] for x in m[i]]
        for j in range(n):
            if j != i:
                m[j] = [x-m[j][i]*y for x, y in zip(m[j], m[i])]
    return [r[n:] for r in m]


def check_cyclic():
    # A genuinely shared length-four mask shifted independently at the
    # four endpoints of a bipersistence rank table.
    groups = list(product(range(4), repeat=4))
    grid = [pair for pair in groups if contains(pair, pair)]
    multiplicity = {(0, 1, 3, 3): 10**40+7, (1, 1, 2, 2): 5, (3, 2, 3, 2): 1}
    ranks = {p: sum(v for box, v in multiplicity.items() if contains(box, p))
             for p in grid}
    h4 = [[-1 if i == j else 1 for j in range(4)] for i in range(4)]
    assert all(dot(x, y) == 4*(x == y) for x, y in product(h4, repeat=2))
    full = [tensor(h4[i] for i in t) for t in groups]
    signal = [ranks.get(p, 0) for p in groups]
    # Concentrate the perturbation in one output, at 99% of the limiting norm.
    noisy = [100*dot(row, signal) + 792*(i == 7) for i, row in enumerate(full)]
    assert 4*792**2 < len(full)*100**2
    decoded = [round(Q(dot(row, noisy), 100*len(full))) for row in full]
    assert decoded == signal
    assert multiplicities(dict(zip(groups, decoded)), grid) == multiplicity
    print("shared cyclic mask, 256 outputs, three types, one concentrated error")

    # Interval coordinates on a chain of length 5 give 15 slots.
    n, neg = 15, {0, 1, 2, 3, 6, 10}
    h = [[-1 if (i-j) % n in neg else 1 for j in range(n)] for i in range(n)]
    columns = list(zip(*h))
    assert positive_definite([[2*dot(c, d)-n*(i == j) for j, d in enumerate(columns)]
                              for i, c in enumerate(columns)])
    inv = inverse(h)
    # Realize rational noise below half-radius that defeats plain rounding.
    a = inv[0]
    y = [Q(51, 100)*v/dot(a, a) for v in a]
    assert 4*dot(y, y) < n
    rounded = [round(dot(r, y)) for r in inv]
    assert rounded == [1] + [0]*(n-1)
    candidates = [rounded] + [[v+s*(i == j) for j, v in enumerate(rounded)]
                              for i in range(n) for s in SIGNS]
    good = [x for x in candidates if
            4*sum((dot(row, x)-v)**2 for row, v in zip(h, y)) < n]
    assert good == [[0]*n]
    midpoint = [Q(v, 2) for v in columns[0]]
    assert 4*dot(midpoint, midpoint) == n
    print("length 15 mask", sorted(neg), "one correction, mean square", dot(y, y)/n)


def critical_loss():
    # Order 2, a signed 2x2 pair product and disjoint 3x3 tail.
    delta, p = Q(1, 2048), Q(1, 4)
    tau = 3*delta/2
    values = [Q((a[0]+a[1])*(b[0]+b[1]), 2) + tau*Q(sum(a[2:])*sum(b[2:]), 3)
              for a, b in product(sign_axes(5), repeat=2)]*8
    n = len(values)
    erased = (p-delta)*n
    assert erased.denominator == 1
    norm2 = 1+tau*tau
    assert dot(values, values) == n*norm2
    kept = sorted(map(abs, values), reverse=True)[int(erased):]
    saved = 4*delta-dot(kept, kept)/(n*norm2)
    assert saved > 9*delta**2
    print("critical loss below 4 delta at delta=1/2048", saved)


def check_geometry():
    # Partial matching in one parameter. All squared costs scaled by four.
    @lru_cache(None)
    def partial(p, q):
        if not p:
            costs = [(b-a)**2 for a, b in q]
            return max(costs, default=0), sum(costs)
        x, y = p[0]
        choices = [((y-x)**2, q)]
        choices += [(4*max(abs(x-a), abs(y-b))**2, q[:i]+q[i+1:])
                    for i, (a, b) in enumerate(q)]
        trials = [(max(cost, b), cost+w) for cost, rest in choices
                  for b, w in [partial(p[1:], rest)]]
        return min(a for a, _ in trials), min(b for _, b in trials)

    cells = list(combinations(range(5), 2))
    pool = {p: [sum(a <= x and b >= y for a, b in p) for x, y in cells]
            for k in range(4) for p in combinations_with_replacement(cells, k)}
    count = 0
    for p, q in combinations(pool, 2):
        # The diagonal cell has half the area of an off-diagonal cell.
        terms = [(1 if y == x+1 else 2, abs(u-v))
                 for (x, y), u, v in zip(cells, pool[p], pool[q])]
        volume2 = sum(area for area, diff in terms if diff)
        integral2 = sum(area*diff for area, diff in terms)
        bottleneck4, wasserstein4 = partial(p, q)
        assert bottleneck4 <= 2*volume2
        # The constant 2 is only tested on this finite list.
        assert wasserstein4 <= 4*integral2
        count += 1
    assert count == 40755
    # The parity split in two parameters has a single unit of discrepancy.
    signed = {(a, b, 5-c, 5-d): (-1)**(a+b+c+d)
              for a, b, c, d in product((0, 1), repeat=4)}
    for x, y, u, v in product(range(5), repeat=4):
        if x <= u and y <= v:
            f = sum(z for (a, b, c, d), z in signed.items()
                    if a <= x and b <= y and u < c and v < d)
            assert f == int((x, y, u, v) == (0, 0, 4, 4))
    assert all(signed[(1-a, b, c, d)] == -z for (a, b, c, d), z in signed.items())
    print(count, "one-parameter matching comparisons and the two-parameter switch")


def check_prefix():
    # Two mutually unbiased real bases in dimension 16 give 32 prechosen signs.
    rows = [tuple((-1)**((x & y).bit_count()) for x in range(16)) for y in range(16)]
    twist = tuple((-1)**(((x & 3) & (x >> 2)).bit_count()) for x in range(16))
    rows += [tuple(a*b for a, b in zip(row, twist)) for row in rows]
    assert all(abs(dot(a, b)) <= 4 for i, a in enumerate(rows) for b in rows[:i])
    # At T=1 any two changes already exceed the threshold. A period of 16
    # repeated twice always admits at least two. Check the first implication.
    assert min(32-2*abs(dot(a, b)) for i, a in enumerate(rows) for b in rows[:i]) > 16
    # Check the dimension-area identity over all binary words of length 4.
    def sites(word):
        n = len(word)
        return {(x, y) for x in range(3*(n+1)) for y in range(3*n)
                if any(x >= 3*i+v and y >= 3*(n-i) for i, v in enumerate(word, 1))}
    pool = {w: sites(w) for w in product((0, 1), repeat=4)}
    for x, y in product(pool, repeat=2):
        assert len(pool[x] ^ pool[y]) == 3*sum(a != b for a, b in zip(x, y))
    print("32 signs in 16 channels, A=1 at T=1, 256 staircase comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions execute")
    small_forms()
    check_grids()
    check_cyclic()
    critical_loss()
    check_geometry()
    check_prefix()
    print("All finite checks passed.")

