"""Exact independent finite checks for notes/SAC2.md, Python 3.10+, standard library.

Run without arguments to compare against the saved JSON; --write refreshes that file.
Times in the Hom checks use integer half-units, so there is no floating arithmetic.
No part of the mathematical proof relies on an exhaustive search.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import json


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def add(row, col, val):
    row[col] = row.get(col, 0) + val
    if not row[col]:
        del row[col]


def rank(vectors, p):
    """Sparse elimination over the prime field; row and column labels can be tuples."""
    pivots = {}
    for vec in vectors:
        row = {j: v % p for j, v in vec.items() if v % p}
        while row:
            i = min(row)
            c = row[i]
            if i not in pivots:
                h = pow(c, -1, p)
                pivots[i] = {j: (v * h) % p for j, v in row.items()}
                break
            for j, v in pivots[i].items():
                u = (row.get(j, 0) - c * v) % p
                if u:
                    row[j] = u
                else:
                    row.pop(j, None)
    return len(pivots)


@dataclass(frozen=True)
class Data:
    intervals: tuple[tuple[int, int], ...]
    births: tuple[int, ...]
    vectors: tuple[tuple[int, ...], ...]

    def __post_init__(self):
        require(len(self.vectors) == len(self.intervals))
        for (b, d), w in zip(self.intervals, self.vectors):
            require(b < d and len(w) == len(self.births))
            require(all(not a or c <= d for a, c in zip(w, self.births)))


def cross(m):
    return Data(((0, 8), (1, 7), (2, 6), (3, 5)), (4, 4),
                ((1, 0), (0, 1), (1, 1), (1, m)))


class Complex:
    """The actual graded free complex, with n suppressed and integral boundaries."""
    def __init__(self, data, r):
        self.data, self.r = data, r
        self.grades, self.degs, self.bd = {}, {}, {}
        for i, c in enumerate(data.births):
            u = ('A', i)
            self.grades[u] = (c,) * r
            self.degs[u], self.bd[u] = r - 1, {}
        for i, (b, d) in enumerate(data.intervals):
            for s in range(1 << r):
                u = ('e', i, s)
                self.grades[u] = tuple(d if (s >> j) & 1 else b for j in range(r))
                self.degs[u] = s.bit_count()
                row = {}
                sign = 1
                for j in range(r):
                    if (s >> j) & 1:
                        row[('e', i, s ^ (1 << j))] = sign
                        sign *= -1
                if s == (1 << r) - 1:
                    for k, w in enumerate(data.vectors[i]):
                        if w:
                            row[('A', k)] = -w
                self.bd[u] = row
        self.up = {u: {} for u in self.bd}
        for u, row in self.bd.items():
            twice = {}
            for v, a in row.items():
                require(self.degs[u] == self.degs[v] + 1)
                require(allowed(self.grades[u], self.grades[v], 0))
                self.up[v][u] = a
                for z, b in self.bd[v].items():
                    add(twice, z, a * b)
            require(not twice, "boundary squared", u, twice)


def allowed(source, target, shift2):
    return all(2 * (b - a) <= shift2 for a, b in zip(source, target))


def hom_differential(x, y, shift2, degree):
    # Hom^degree sends C_i to D_{i+degree}. Its differential is d_D f - (-1)^degree f d_C.
    labels, rows = [], {}
    for u in x.bd:
        for v in y.bd:
            if y.degs[v] != x.degs[u] + degree:
                continue
            if not allowed(x.grades[u], y.grades[v], shift2):
                continue
            labels.append((u, v))
            for w, c in y.bd[v].items():
                add(rows.setdefault((u, w), {}), (u, v), c)
            for w, c in x.up[u].items():
                add(rows.setdefault((w, v), {}), (u, v), -((-1) ** degree) * c)
    return set(labels), list(rows.values())


def derived_hom(x, y, shift2, p):
    """Compute chain maps modulo homotopies and the rank read on both homology groups."""
    variables, d0 = hom_differential(x, y, shift2, 0)
    _, d1 = hom_differential(x, y, shift2, 1)
    r0 = rank(d0, p)
    dim = len(variables) - r0 - rank(d1, p)
    visible = []
    for i, (b, d) in enumerate(x.data.intervals):
        for j, (c, e) in enumerate(y.data.intervals):
            if 2*c <= 2*b+shift2 < 2*e <= 2*d+shift2:
                visible.append({(('e', i, 0), ('e', j, 0)): 1})
    for i, b in enumerate(x.data.births):
        for j, c in enumerate(y.data.births):
            if 2*c <= 2*b+shift2:
                # At a terminal point a unit facet coefficient at the first facet
                # is the coefficient of the entire signed boundary of the simplex.
                v = {(('A', i), ('A', j)): 1}
                for k, w in enumerate(y.data.vectors):
                    col = (('A', i), ('e', k, (1 << x.r) - 2))
                    if col in variables:
                        add(v, col, w[j])
                visible.append(v)
    require(all(key in variables for v in visible for key in v))
    seen = rank(d0 + visible, p) - r0
    require(seen == dim, 'invisible maps', dim, seen, shift2, x.r, p)
    return dim


def ladder(data, ticks, shift2):
    """Construct the full two-row diagram with explicit adjacent and vertical arrows."""
    nodes, edges = {}, {}
    for k, tick in enumerate(ticks):
        t = tick + shift2
        a = [('A', j) for j, c in enumerate(data.births) if 2*c <= t]
        b = [('z', i) for i, (u, v) in enumerate(data.intervals) if 2*u <= t < 2*v]
        nodes[k, 0], nodes[k, 1] = a, a+b
        edges[(k, 0), (k, 1)] = {x: {x: 1} for x in a}
        if k:
            for row in (0, 1):
                arrow = {}
                for x in nodes[k-1, row]:
                    if x in nodes[k, row]:
                        arrow[x] = {x: 1}
                    else:
                        kind, i = x
                        require(kind == 'z')
                        arrow[x] = {('A', j): w for j, w in enumerate(data.vectors[i]) if w}
                        require(all(y in nodes[k, row] for y in arrow[x]))
                edges[(k-1, row), (k, row)] = arrow
    return nodes, edges


def ladder_hom(x, y, shift2, p):
    """Directly solve all commutative squares, without using any Ext computation."""
    def events(d):
        return set(d.births) | {a for interval in d.intervals for a in interval}

    ticks = sorted({2*a for a in events(x)} | {2*a-shift2 for a in events(y)})
    xn, xe = ladder(x, ticks, 0)
    yn, ye = ladder(y, ticks, shift2)
    count = sum(len(xn[v])*len(yn[v]) for v in xn)
    rows = []
    for (s, t), arrow in xe.items():
        target = ye[s, t]
        for a in xn[s]:
            for c in yn[t]:
                row = {}
                for b, coeff in arrow[a].items():
                    add(row, (t, b, c), coeff)
                for b in yn[s]:
                    add(row, (s, a, b), -target[b].get(c, 0))
                rows.append(row)
    return count-rank(rows, p)


def chain_witness(x, y):
    """Explicit integral maps in both directions at shift one with strict composites."""
    def mapping(a, b):
        f = {g: {g: 1} for g in a.bd}
        for i, (v, w) in enumerate(zip(a.data.vectors, b.data.vectors)):
            z = ('e', i, (1 << a.r)-2)
            for j, (u, t) in enumerate(zip(v, w)):
                add(f[z], ('A', j), u-t)
        for g, col in f.items():
            for h in col:
                require(allowed(a.grades[g], b.grades[h], 2))
            require(compose(b.bd, col) == compose(f, a.bd[g]), 'map', g)
        return f

    def compose(matrix, col):
        z = {}
        for j, v in col.items():
            for k, w in matrix[j].items():
                add(z, k, v*w)
        return z

    f, g = mapping(x, y), mapping(y, x)
    for a in x.bd:
        require(compose(g, f[a]) == {a: 1} and compose(f, g[a]) == {a: 1})


def barcode(complex_, scalar, p):
    """Standard boundary reduction on regraded free generators; exclude zero length."""
    x = complex_
    levels = {g: scalar(grade) for g, grade in x.grades.items()}
    order = sorted(levels, key=lambda u: (levels[u], x.degs[u], u))
    positions = {u: j for j, u in enumerate(order)}
    low, positive = {}, set()
    bars = []
    for j, g in enumerate(order):
        col = {positions[u]: v % p for u, v in x.bd[g].items() if v % p}
        require(not col or max(col) < j)
        while col:
            i = max(col)
            if i not in low:
                z = pow(col[i], -1, p)
                low[i] = {k: (v*z) % p for k, v in col.items()}
                require(i in positive)
                positive.remove(i)
                if levels[order[i]] < levels[g]:
                    bars.append((x.degs[g]-1, levels[order[i]], levels[g]))
                break
            v = col[i]
            for k, c in low[i].items():
                z = (col.get(k, 0) - v*c) % p
                if z:
                    col[k] = z
                else:
                    col.pop(k, None)
        else:
            positive.add(j)
    for i in positive:
        g = order[i]
        bars.append((x.degs[g], levels[g], 'inf'))
    return sorted(bars, key=lambda row: (row[0], row[1], str(row[2])))


def special_scalar(r):
    maxima = [tuple(b if j == i else d for j in range(r))
              for b, d in ((0, 8), (3, 5)) for i in range(r)]
    return lambda x: min(max(a-b for a, b in zip(x, v)) for v in maxima)


def threshold_pairs(p):
    """For two thresholds code each event as early, middle or late.

    The loop covers a superset of all possible event orders induced by isotone
    scalar functions. Compute the rank via quotient matrices, not formula D2.
    """
    seen = 0
    for codes in product(range(3), repeat=9):
        gamma, *rest = codes
        start, end = rest[:4], rest[4:]
        if sorted(end, reverse=True) != end or min(end) < gamma:
            continue
        if any(s > d for s, d in zip(start, end)):
            continue
        image_dims = []
        for m in [3, 9]:
            rows = []
            for i, d in enumerate(end):
                if d <= 1:
                    a, b = cross(m).vectors[i]
                    rows.append({i: 1, 4: -a, 5: -b})
            relations = rank(rows, p)
            src = start + [gamma, gamma]
            rows += [{j: 1} for j, s in enumerate(src) if s == 0]
            image_dims.append(rank(rows, p)-relations)
        require(image_dims[0] == image_dims[1], 'regrading', p, codes, image_dims)
        seen += 1
    return seen


def subset_and_bias(p):
    outputs = []
    for m in [3, 9]:
        cols = cross(m).vectors
        ranks = [rank([dict(enumerate(cols[i])) for i in range(4) if (mask >> i) & 1], p)
                 for mask in range(16)]
        scores = Counter(sum((x*a+y*b) % p != 0 for a, b in cols)
                         for x, y in product(range(p), repeat=2))
        bias = sum(Fraction(count, p**(s+2)) for s, count in scores.items())
        outputs.append({"subset_ranks_binary_mask_order": ranks,
                        "first_leg_contraction_ranks": {str(s): v for s, v in scores.items()},
                        "tensor_bias": str(bias)})
    require(outputs[0] == outputs[1])
    if p == 5:
        require(outputs[0]["tensor_bias"] == '713/15625')
        for i, (j, unit) in enumerate(zip((0, 2, 1, 3), (-1, 1, 1, 2))):
            a, b = cross(3).vectors[i]
            c, d = cross(9).vectors[j]
            require((b-a-unit*c) % p == (b-unit*d) % p == 0)
    return outputs[0]


def run():
    out = {"description": "Finite checks only; homological degree n is subtracted from barcode degrees."}
    examples = [cross(3), cross(9), Data(((1, 3), (1, 3)), (1, 2), ((1, 1), (0, 1))),
                Data(((1, 4), (2, 6)), (), ((), ())), Data((), (1, 3), ()),
                Data(((1, 5), (2, 3), (2, 7)), (0, 3, 6), ((2, -1, 0), (0, 2, 0), (1, 0, 1)))]
    count, cross_dims, by_r = 0, {}, {}
    for r in [2, 3, 4]:
        objects = [Complex(t, r) for t in examples]
        first, second = objects[:2]
        chain_witness(first, second)
        for p in [2, 3, 5]:
            for x, y, shift2 in product(objects, objects, [0, 1, 2, 4]):
                dim = derived_hom(x, y, shift2, p)
                arrow = ladder_hom(x.data, y.data, shift2, p)
                require(dim == arrow, "dimensions", dim, arrow, x.data, y.data, shift2, p, r)
                count += 1
                if x is first and y is second:
                    if p == 5 and shift2 < 2:
                        require(dim == 0)
                    key = f'p={p} shift={Fraction(shift2, 2)}'
                    require(cross_dims.setdefault(key, dim) == dim)
        f = special_scalar(r)
        require(f((4,)*r) == 1 and f((8,)*r) == 5)
        running = {}
        for p in [2, 3, 5, 7, 11]:
            scalars = {'min': min, 'max': max, 'D3': f, 'sum': sum,
                       'weighted': lambda v: sum((j+2)*a for j, a in enumerate(v))}
            for key, scalar in scalars.items():
                bars = barcode(first, scalar, p)
                require(bars == barcode(second, scalar, p), 'barcode', r, p, key, bars)
                if p == 5 and key in {'min', 'max', 'D3'}:
                    running[key] = [list(bar) for bar in bars]
            if p in [5, 7, 11]:
                wanted = [(r-1, 0, 'inf'), (r-1, 1, 'inf'), (r-1, 2, 8),
                          (r-1, 3, 7), (r-1, 4, 5), (r-1, 4, 6)]
                require(barcode(first, min, p) == wanted)
        by_r[str(r)] = running
    out['chain_and_ladder_comparisons'] = {
        'models': len(examples), 'ordered_pairs': len(examples)**2, 'r': [2, 3, 4],
        'primes': [2, 3, 5], 'shifts': ['0', '1/2', '1', '2'], 'tests': count,
        'equality_of_Hom_dimensions_and_no_invisible_maps': True,
        'Hom_dimensions_3_to_9_same_for_all_tested_r': cross_dims,
        'direct_integral_shift_one_chain_maps_and_both_composites': True,
    }
    out['scalar_barcode_comparisons'] = {
        'primes': [2, 3, 5, 7, 11], 'r': [2, 3, 4],
        'functions': ['min', 'max', 'D3', 'sum', 'weighted'],
        'pairs_compared': 75, 'sample_barcodes_mod_5_by_r': by_r,
    }
    out['regrading_signatures_and_tensors'] = {
        str(p): {'two_threshold_signatures_per_pair': threshold_pairs(p),
                 **subset_and_bias(p)} for p in [2, 3, 5, 7, 11]
    }
    images = {str(m): len({((a+b) % 9, (b*m) % 9)
                           for a, b in product(range(9), repeat=2)}) for m in [3, 9]}
    require(images == {'3': 27, '9': 9})
    out['D3_image_orders_mod_9'] = images
    single = {}
    for p, a in product([2, 3, 5], [1, 2, 3]):
        values = []
        for m in range(1, a+2):
            mod = p**m
            values.append([len({(x*p**b) % mod for x in range(mod)}) for b in (a, a+1)])
        require(values == [[1, 1]]*a + [[p, 1]])
        single[f'p={p} a={a}'] = values
    out['D7_image_orders_levels_1_to_a_plus_1'] = single
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='write the checked output to sac2.json')
    args = parser.parse_args()
    result = run()
    path = Path(__file__).with_suffix('.json')
    if args.write:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    else:
        require(result == json.loads(path.read_text(encoding='utf-8')), 'saved JSON differs')
    print("PASS", path.name, result['chain_and_ladder_comparisons']['tests'],
          "Hom comparisons,", result['scalar_barcode_comparisons']['pairs_compared'],
          "barcode comparisons, D3 image orders", result['D3_image_orders_mod_9'])
