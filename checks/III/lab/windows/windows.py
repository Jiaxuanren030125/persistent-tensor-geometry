"""Exact outward-window distance on rational product grids.

Intervals use any coefficient field. The optional binary backend handles
arbitrary small diagrams over F_2. See README.md for the specification.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import inf
from typing import NamedTuple


def rational(x):
    if not isinstance(x, (Fraction, int, str)):
        raise TypeError("use integers, Fraction or rational strings")
    return Fraction(x)


def le(a, b):
    return all(x <= y for x, y in zip(a, b))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Grid:
    def __init__(self, axes):
        self.axes = tuple(tuple(map(rational, a)) for a in axes)
        if not self.axes or any(not a or tuple(sorted(set(a))) != a for a in self.axes):
            raise ValueError("supply nonempty strictly increasing axes")
        self.d = len(self.axes)
        self.shape = tuple(map(len, self.axes))

    def indices(self):
        return product(*map(range, self.shape))

    def index(self, point):
        if len(point) != self.d:
            raise ValueError("wrong point dimension")
        return tuple(bisect_right(a, x) - 1 for a, x in zip(self.axes, point))

    def grade(self, index):
        if len(index) != self.d or min(index) < 0:
            raise ValueError("no finite lower corner")
        return tuple(a[i] for a, i in zip(self.axes, index))

    def covers(self):
        for p in self.indices():
            for i, n in enumerate(self.shape):
                if p[i] + 1 < n:
                    yield p, p[:i] + (p[i] + 1,) + p[i + 1:]


class Intervals(Grid):
    """Sum of indicator diagrams. Supports are collections of index tuples."""

    def __init__(self, axes, supports):
        super().__init__(axes)
        self.supports = tuple(frozenset(map(tuple, s)) for s in supports)
        self.mask = {}
        edges = list(self.covers())
        for i, support in enumerate(self.supports):
            if not support:
                raise ValueError("an interval must be nonempty")
            for p in support:
                if (len(p) != self.d or any(type(j) is not int or j < 0 or j >= n
                                             for j, n in zip(p, self.shape))):
                    raise ValueError("invalid grid index")
                self.mask[p] = self.mask.get(p, 0) | (1 << i)
            # Convexity means Up(S) intersect Down(S) is contained in S.
            up, down = set(support), set(support)
            for p, q in edges:
                if p in up:
                    up.add(q)
            for p, q in reversed(edges):
                if q in down:
                    down.add(p)
            if up & down != support:
                raise ValueError("support is not order convex")

    def image(self, p, q):
        return self.mask.get(p, 0) & self.mask.get(q, 0)

    @staticmethod
    def rank(image):
        return image.bit_count()

    def isomorphism(self, other, graph):
        return components(graph, 0) == components(graph, 1)


def barcode(*bars):
    """Each bar is a (birth, death) pair. None denotes an infinite death."""
    bars = [(rational(l), None if r is None else rational(r)) for l, r in bars]
    axis = sorted({v for bar in bars for v in bar if v is not None}) or [Fraction(0)]
    supports = [[(i,) for i, t in enumerate(axis) if l <= t and (r is None or t < r)]
                for l, r in bars]
    return Intervals([axis], supports)


def breakpoints(m, n, divisors=(1, 2, 3)):
    if m.d != n.d:
        raise ValueError("different parameter dimensions")
    values = {Fraction(0)}
    for a, b in zip(m.axes, n.axes):
        for l, r in combinations(sorted(set(a) | set(b)), 2):
            values.update((r - l) / k for k in divisors)
    return sorted(values)


def least_true(values, test):
    """Find the first true value for a monotone predicate, or infinity."""
    lo, hi = 0, len(values)
    while lo < hi:
        mid = (lo + hi) // 2
        if test(values[mid]):
            hi = mid
        else:
            lo = mid + 1
    return values[lo] if lo < len(values) else inf


def _cuts(m_axis, n_axis, m_offset, n_offset):
    # Cutting at t + offset makes the evaluated grade z - offset.
    cuts = sorted({x + m_offset for x in m_axis} | {x + n_offset for x in n_axis})
    return [(l, r, bisect_right(m_axis, l - m_offset) - 1,
             bisect_right(n_axis, l - n_offset) - 1)
            for l, r in zip(cuts, cuts[1:] + [inf])]


def _axis_cells(m_axis, n_axis, dm, dn):
    lower = _cuts(m_axis, n_axis, dm, dn)
    upper = _cuts(m_axis, n_axis, -dm, -dn)
    # Below the very first cut, both layers are zero. A nonzero outer
    # image always has both endpoints in the retained part of each axis.
    return [(a, max(a, c), b, d, ml, mu, nl, nu)
            for a, b, ml, nl in lower for c, d, mu, nu in upper if a < d]


class Cell(NamedTuple):
    outer: int  # 0 = M outer, 1 = N outer
    low: tuple  # least (x, y)
    high: tuple  # strict upper bounds (b, d)
    left: tuple  # two grid indices for actual lower endpoints
    right: tuple  # two grid indices for actual upper endpoints
    images: tuple


def _nonzero_cells(m, n, delta):
    for outer in (0, 1):
        dm, dn = (delta, 0) if outer == 0 else (0, delta)
        axes = [_axis_cells(a, b, dm, dn) for a, b in zip(m.axes, n.axes)]
        for box in product(*axes):
            a, y, b, d, ml, mu, nl, nu = zip(*box)
            images = m.image(ml, mu), n.image(nl, nu)
            if images[outer]:
                yield Cell(outer, a + y, b + d, (ml, nl), (mu, nu), images)


class _Masks:
    """One-dimensional dominance queries by cumulative sets of vertex IDs."""

    def __init__(self, pairs):
        grouped = {}
        for value, i in pairs:
            grouped[value] = grouped.get(value, 0) | (1 << i)
        self.cuts = sorted(grouped)
        self.prefix = [0]
        for cut in self.cuts:
            self.prefix.append(self.prefix[-1] | grouped[cut])

    def below(self, value):
        return self.prefix[bisect_left(self.cuts, value)]

    def above(self, value):
        return self.prefix[-1] ^ self.prefix[bisect_right(self.cuts, value)]


class Graph:
    """Quiver of all positive rank equalities, with both orientations."""

    def __init__(self, cells, delta, d):
        self.cells, self.delta = cells, delta
        self.layers = []
        for outer in (0, 1):
            ids = [i for i, cell in enumerate(cells) if cell.outer == outer]
            low = [_Masks((cells[i].low[j], i) for i in ids) for j in range(2 * d)]
            high = [_Masks((cells[i].high[j], i) for i in ids) for j in range(2 * d)]
            self.layers.append((low, high))

    def predecessors(self, i):
        target = self.cells[i]
        result = 0
        for outer, (low, _) in enumerate(self.layers):
            shift = 0 if outer == target.outer else self.delta
            mask = low[0].prefix[-1]
            for bound, axis in zip(target.high, low):
                # Avoid arithmetic on the unbounded sentinel.
                if bound != inf:
                    mask &= axis.below(bound - shift)
            result |= mask
        return result ^ (1 << i)

    def successors(self, i):
        source = self.cells[i]
        result = 0
        for outer, (_, high) in enumerate(self.layers):
            shift = 0 if outer == source.outer else self.delta
            mask = high[0].prefix[-1]
            for value, axis in zip(source.low, high):
                mask &= axis.above(value + shift)
            result |= mask
        return result ^ (1 << i)

    def arrows(self):
        for j in range(len(self.cells)):
            for i in bits(self.predecessors(j)):
                yield i, j


def _decomposition(graph, layer):
    """Labelled support -> original summands contributing that component."""
    supports = {}
    nbytes = (len(graph.cells) + 7) // 8
    for i, cell in enumerate(graph.cells):
        byte, bit = divmod(i, 8)
        for k in bits(cell.images[layer]):
            if k not in supports:
                supports[k] = bytearray(nbytes)
            supports[k][byte] |= 1 << bit
    grouped = defaultdict(list)
    for k, mask in supports.items():
        grouped[int.from_bytes(mask, "little")].append(k)
    result = defaultdict(list)
    for remaining, labels in grouped.items():
        while remaining:
            frontier = remaining & -remaining
            component = frontier
            remaining ^= frontier
            while frontier and remaining:
                bit = frontier & -frontier
                frontier ^= bit
                i = bit.bit_length() - 1
                added = remaining & (graph.predecessors(i) | graph.successors(i))
                remaining ^= added
                frontier |= added
                component |= added
            result[component].extend(labels)
    return result


def components(graph, layer):
    """Multiset of labelled supports of connected indicator summands."""
    return Counter({s: len(keys) for s, keys in _decomposition(graph, layer).items()})


def interval_iso(graph):
    """Witness as per-vertex dictionaries on summand labels, or None."""
    left, right = (_decomposition(graph, i) for i in (0, 1))
    if left.keys() != right.keys() or any(len(keys) != len(right[s]) for s, keys in left.items()):
        return None
    witness = [{} for _ in graph.cells]
    for support, keys in left.items():
        pairing = dict(zip(keys, right[support]))
        for i in bits(support):
            witness[i].update(pairing)
    return witness


def _rank_violation(m, n, delta, equalities):
    if delta < 0 or m.d != n.d or type(m) is not type(n):
        raise ValueError("need nonnegative shift and inputs of the same type and dimension")
    for cell in _nonzero_cells(m, n, delta):
        ranks = (m.rank(cell.images[0]), n.rank(cell.images[1]))
        if ranks[cell.outer] > ranks[1 - cell.outer]:
            return cell
        if equalities is not None and ranks[0] == ranks[1]:
            equalities.append(cell)
    return None


def sample(m, n, delta):
    """Return a violating Cell, or the entire compressed equality graph."""
    delta = rational(delta)
    cells = []
    violation = _rank_violation(m, n, delta, cells)
    return violation if violation is not None else Graph(cells, delta, m.d)


def check(m, n, delta, *, ranks_only=False):
    if ranks_only:
        return _rank_violation(m, n, rational(delta), None) is None
    graph = sample(m, n, delta)
    return isinstance(graph, Graph) and m.isomorphism(n, graph)


def distance(m, n, *, ranks_only=False):
    candidates = breakpoints(m, n, (1, 2) if ranks_only else (1, 2, 3))
    return least_true(candidates, lambda t: check(m, n, t, ranks_only=ranks_only))
