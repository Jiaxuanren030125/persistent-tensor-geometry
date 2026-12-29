"""Exact pairwise evaluation for promised box-list interval barcodes.

Python 3.10+, standard library only. Run 'python boxed.py' with a JSON object
on standard input, or call compare(dimension, left, right). A sample object is
{"dimension": 2, "left": [{"count": 2, "boxes": [[[0,0],["3/2",null]]]}],
 "right": []}.
A box is [lower_corner, upper_corner]. Use null for an infinite end,
integers or rational strings for finite coordinates. Every union in an item
must be an order-convex comparison-connected interval. This is a promise,
not checked by this evaluator. The output "inf" denotes an infinite distance.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, floor, inf
import json
import sys


def least_denominator(x, y):
    """Euclidean recursion on a closed interval, with an explicit stack."""
    stack = []
    while (k := ceil(x)) > y:
        stack.append(k - 1)
        x, y = 1 / (y - k + 1), 1 / (x - k + 1)
    p, q = k, 1
    while stack:
        p, q = stack.pop() * p + q, p
    return q


def parse(d, data):
    def endpoint(x, tail):
        if x is None:
            return tail
        if type(x) not in (int, str, F):
            raise TypeError("use integral coordinates or exact rational strings")
        return F(x)

    items = []
    for item in data:
        c = item.get("count", 1)
        if type(c) is not int or c < 0:
            raise ValueError("a multiplicity must be a nonnegative integer")
        if not c:
            continue
        parts = set()
        for lo, hi in item["boxes"]:
            if len(lo) != d or len(hi) != d:
                raise ValueError("inconsistent dimension")
            lo = tuple(endpoint(x, -inf) for x in lo)
            hi = tuple(endpoint(x, inf) for x in hi)
            if all(x < y for x, y in zip(lo, hi)):
                parts.add((lo, hi))
        if parts:
            items.append((c, parts))
    cuts = {x for c, boxes in items for box in boxes
            for corner in box for x in corner if abs(x) != inf}
    return items, cuts


def le(x, y):
    return all(v <= w for v, w in zip(x, y))


def components(boxes):
    """Return the two canonical antichains of each connected component."""
    while boxes:
        group = {boxes.pop()}
        while adj := {b for b in boxes if any(
                le(b[0], c[1]) or le(c[0], b[1]) for c in group)}:
            group.update(adj)
            boxes.difference_update(adj)
        lo, hi = map(set, zip(*group))
        mins = tuple(sorted(x for x in lo if not any(y != x and le(y, x) for y in lo)))
        maxs = tuple(sorted(x for x in hi if not any(y != x and le(x, y) for y in hi)))
        yield mins, maxs


def level(n, inputs):
    """One exact time partition per barcode at the common spatial scale."""
    a = F(2)**(-n)
    alpha = a/4

    @cache
    def site(m):
        x = a*m
        if n < 0 or least_denominator(x-alpha, x+alpha) <= 2**(n//2):
            return x + a/2
        return x

    def sample(items, t):
        @cache
        def lower(x, dt):
            if abs(x) == inf:
                return x
            y = x + dt
            m = floor(y/a)
            return m + (site(m) < y)

        def translate(box, dt):
            lo, hi = box
            return (tuple(lower(x, dt) for x in lo),
                    tuple(lower(x, dt) - 1 for x in hi))

        summands = Counter()
        for count, boxes in items:
            positive = [translate(b, t) for b in boxes]
            negative = [translate(b, -t) for b in boxes]
            pieces = set()
            for (lo, hi), (v, w) in product(positive, negative):
                p = tuple(map(max, lo, v))
                q = tuple(map(min, hi, w))
                if le(p, q):
                    pieces.add((p, q))
            for key in components(pieces):
                summands[key] += count
        return tuple(sorted(summands.items()))

    def durations(items, cuts):
        breaks = {F(0), alpha}
        for x in cuts:
            m = floor(x/a)
            for j in (m, m+1):
                t = abs(x-site(j))
                if 0 < t < alpha:
                    breaks.add(t)
        times = sorted(breaks)
        out = Counter()
        for l, u in zip(times, times[1:]):
            out[sample(items, (l+u)/2)] += u-l
        return out

    return tuple(durations(*data) for data in inputs)


def weight_profile(n):
    i = (n+1).bit_length()-1
    return F(1, (2**i)*(i+1)*(i+2))


def compare(dimension, left, right):
    """Return seven exact values as fractions, with infinity allowed for duration."""
    if type(dimension) is not int or dimension < 1:
        raise ValueError("the dimension must be a positive integer")
    inputs = parse(dimension, left), parse(dimension, right)
    cuts = inputs[0][1] | inputs[1][1]
    bound = max([1] + [x.denominator for x in cuts])
    extent = max([1] + [ceil(abs(x)) for x in cuts])
    fine = 2*(bound-1).bit_length()+2
    coarse = -(4*extent).bit_length()
    b, c = level(fine, inputs)
    assert len(b) == len(c) == 1
    equal = b == c
    a, r = F(2)**(-fine), weight_profile(fine)
    kxx = kyy = a*a*r/192
    kxy = kxx*equal
    absolute = a*r*(not equal)/8
    bounded = a*(not equal)/8
    b, c = level(coarse, inputs)
    extended = bounded if b == c else inf
    for n in range(coarse+1, fine):
        b, c = level(n, inputs)
        alpha = F(2)**(-n-2)
        if n >= 0:
            w = weight_profile(n)-weight_profile(n+1)/4
            v = weight_profile(n)-weight_profile(n+1)/2
        for label in b.keys() | c.keys():
            x, y = b[label], c[label]
            diff = abs(x-y)/2
            extended = max(extended, diff)
            if n < 0:
                continue
            bounded = max(bounded, diff)
            absolute += v*abs(x*x-y*y)/(4*alpha)
            kxx += w*x**3/(12*alpha)
            kyy += w*y**3/(12*alpha)
            u, z = sorted((x, y))
            kxy += w*u*u*(3*z-u)/(24*alpha)
    return dict(duration=extended, bounded_duration=bounded, absolute=absolute,
                kernel_xy=kxy, kernel_xx=kxx, kernel_yy=kyy,
                hilbert_squared=kxx+kyy-2*kxy)


if __name__ == "__main__":
    answer = compare(**json.load(sys.stdin))
    print(json.dumps({key: str(value) for key, value in answer.items()}, indent=2))

