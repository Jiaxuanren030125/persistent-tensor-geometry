"""Exact lattice disagreement on rational grids, with linear or dyadic spacing."""

import argparse
import json
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil, floor, isqrt
from pathlib import Path

if __package__:
    from .grids import Diagram, rational
else:
    from grids import Diagram, rational


def exact_text(value):
    """Format computed integers exactly even beyond Python's int-to-str limit."""
    try:
        return str(value)
    except ValueError:
        numerator = str(Decimal(value.numerator))
        if value.denominator == 1:
            return numerator
        return numerator + "/" + str(Decimal(value.denominator))


@dataclass(frozen=True)
class Piece:
    """The phase volume on lo < t < hi, coefficients in ascending powers."""

    lo: F
    hi: F
    coefficients: tuple

    def integral(self):
        return sum((a * (self.hi ** n - self.lo ** n) / n
                    for n, a in enumerate(self.coefficients, 1)), F(0))


@dataclass(frozen=True)
class Result:
    dimension: int
    c: F
    pieces: tuple
    schedule: str
    prefix_end: F = F(0)
    prefix_mass: F = F(0)

    @property
    def q2(self):
        return sum((p.integral() for p in self.pieces), self.prefix_mass)

    def report(self, profile=False):
        v = self.q2
        root = F(isqrt(v.numerator), isqrt(v.denominator))
        value = exact_text(v)
        out = dict(dimension=self.dimension, schedule=self.schedule, c=exact_text(self.c),
                   Q2=value, Q=exact_text(root) if root**2 == v else f"sqrt({value})")
        if profile:
            if self.prefix_end:
                out["dyadic_prefix"] = dict(t=["0", exact_text(self.prefix_end)],
                                            integral=exact_text(self.prefix_mass))
            out["pieces"] = [
                dict(t=[exact_text(p.lo), exact_text(p.hi)],
                     coefficients=list(map(exact_text, p.coefficients)),
                     integral=exact_text(p.integral())) for p in self.pieces
            ]
        return out


def walls(cuts):
    # The cut b controls both endpoints of the erosion window. The additional
    # zero line is the seam of the phase interval.
    return [(F(0), 0)] + [(b, e) for b in cuts for e in (-1, 1)]


def events(cuts, u, v, lo, hi):
    """Interior coincidences of two walls modulo the step u + v*t."""
    for (b, e), (a, f) in combinations(walls(cuts), 2):
        # The ratio is monotone or constant, including for the zero seam.
        start, stop = sorted(((a - b + (f - e) * t) / (u + v * t) for t in (lo, hi)))
        for n in range(floor(start) + 1, ceil(stop)):
            yield (a - b - n * u) / (n * v - f + e)


def pattern(cuts, t, step, z):
    """One representative of each occupied pair of endpoint cells."""
    endpoints = sorted({b + e * t for b in cuts for e in (-1, 1)
                        if t <= b + e * t <= cuts[-1] - t})
    pairs = []
    for lo, hi in zip(endpoints, endpoints[1:]):
        x = z + step * ceil((lo - z) / step)
        if x < hi:
            pairs.append((bisect_right(cuts, x - t) - 1,
                          bisect_right(cuts, x + t) - 1))
    return tuple(pairs)


@lru_cache(maxsize=128)
def slices(cuts, base, slope, t):
    """At an interior t, group identical patterns and their affine widths."""
    step = base + slope * t
    lines = {(F(0), F(0)), (base, slope)}
    for a, e in walls(cuts):
        n = floor((a + e * t) / step)
        lines.add((a - n * base, e - n * slope))
    ordered = sorted(lines, key=lambda line: line[0] + line[1] * t)
    widths = {}
    for (a, e), (b, f) in zip(ordered, ordered[1:]):
        z = (a + b + (e + f) * t) / 2
        key = pattern(cuts, t, step, z)
        if key:  # An empty axis forces both samples to be zero.
            u, v = widths.get(key, (F(0), F(0)))
            widths[key] = (u + b - a, v + f - e)
    return tuple(widths.items())


def phase_polynomial(axes, base, slope, t, different):
    """Each phase box contributes a product of affine width functions."""
    total = [F(0)] * (len(axes) + 1)
    for box in product(*(slices(axis, base, slope, t) for axis in axes)):
        if not different(tuple(key for key, _ in box)):
            continue
        coeff = [F(1)]
        for _, (a, b) in box:
            coeff = [a * x + b * y for x, y in zip(coeff + [0], [0] + coeff)]
        total = [x + y for x, y in zip(total, coeff)]
    return tuple(total)


def dyad(x):
    """Largest integral power of two at most x > 0, with no logarithm rounding."""
    a = F(2)**(x.numerator.bit_length() - x.denominator.bit_length())
    return a / 2 if a > x else a


def integrate(axes, c, end, different, schedule):
    d = len(axes)
    if schedule not in ("linear", "dyadic", "weighted"):
        raise ValueError("Choose schedule linear, dyadic or weighted")
    if not end:
        return Result(d, c, (), schedule)
    axes = tuple(tuple(x - axis[0] for x in axis) for axis in axes)
    cells = tuple(tuple((i, i) for i in range(len(axis) - 1)) for axis in axes)
    if not different(cells):
        return Result(d, c, (), schedule)
    gap = min(b - a for axis in axes for a, b in zip(axis, axis[1:]))
    start = gap / (c + 2)
    # Below start, every original cell contains a lattice site whose whole
    # erosion window stays in the cell. The original diagrams are recovered
    # by restricting the samples to that subgrid, at every phase.
    pieces = []

    def block(left, right, base, slope, weight):
        times = {left, right}
        for axis in axes:
            times.update(events(axis, base, slope, left, right))
        times = sorted(times)
        for lo, hi in zip(times, times[1:]):
            raw = phase_polynomial(axes, base, slope, (lo + hi) / 2, different)
            coeff = tuple(weight * x for x in raw)
            if pieces and pieces[-1].coefficients == coeff:
                lo = pieces.pop().lo
            pieces.append(Piece(lo, hi, coeff))

    prefix_end = prefix_mass = F(0)
    if schedule == "linear":
        pieces.append(Piece(F(0), start, (F(0),) * d + (c**d,)))
        block(start, end, F(0), c, F(1))
    else:
        # Sum infinitely many full-disagreement shells below the cutoff.
        prefix_end = dyad(start)
        if schedule == "weighted":
            prefix_end = min(prefix_end, F(1))
        prefix_mass = c**d * prefix_end**(d + 1) / (2**(d + 1) - 1)
        a = prefix_end
        while a < end:
            weight = a**(-d - 2) if schedule == "weighted" and a > 1 else F(1)
            block(a, min(2 * a, end), c * a, F(0), weight)
            a *= 2
    if pieces and not any(pieces[-1].coefficients):
        pieces.pop()
    return Result(d, c, tuple(pieces), schedule, prefix_end, prefix_mass)


def barcode(bars):
    out = []
    for interval in bars:
        if not isinstance(interval, (list, tuple)) or len(interval) != 2:
            raise ValueError("Each interval must be a pair [birth, death]")
        a, b = map(rational, interval)
        if a >= b:
            raise ValueError("Intervals must have positive length")
        out.append((a, b))
    return tuple(sorted(out))


def compare_bars(M, N, c=2, schedule="linear"):
    """One parameter, finite half-open bars with multiplicity, any field."""
    c = rational(c)
    if c <= 0:
        raise ValueError("c must be positive")
    M, N = barcode(M), barcode(N)
    cuts = tuple(sorted({x for bar in M + N for x in bar}))
    idx = {x: i for i, x in enumerate(cuts)}
    end = max(((b - a) / 2 for a, b in M + N), default=F(0))
    X, Y = (tuple((idx[a], idx[b]) for a, b in bars) for bars in (M, N))

    @lru_cache(maxsize=4096)
    def different(keys):
        left, right = zip(*keys[0])

        def restricted(bars):
            result = []
            for a, b in bars:
                i, j = bisect_left(left, a), bisect_left(right, b)
                if i < j:
                    result.append((i, j))
            return sorted(result)

        return restricted(X) != restricted(Y)

    return integrate((cuts,), c, end, different, schedule)


def compare_grids(axes, M, N, c, field="Q", schedule="linear"):
    """One- or two-parameter matrix diagrams on common rectangular cuts."""
    c = rational(c)
    if c <= 0:
        raise ValueError("c must be positive")
    if len(axes) not in (1, 2) or field not in ("Q", "F2"):
        raise ValueError("Use one or two axes and field Q or F2")
    axes = tuple(tuple(map(rational, axis)) for axis in axes)
    if any(len(a) < 2 or any(x >= y for x, y in zip(a, a[1:])) for a in axes):
        raise ValueError("Each axis needs at least two strictly increasing cuts")
    shape = tuple(len(a) - 1 for a in axes)
    X, Y = (Diagram(shape, obj, field) for obj in (M, N))

    @lru_cache(maxsize=4096)
    def different(keys):
        return not X.image(keys).isomorphic(Y.image(keys))

    end = min(a[-1] - a[0] for a in axes) / 2
    return integrate(axes, c, end, different, schedule)


def solve(data):
    if not isinstance(data, dict):
        raise ValueError("The input must be a JSON object")
    schedule = data.get("schedule", "linear")
    if "axes" in data:
        return compare_grids(data["axes"], data["M"], data["N"],
                             data.get("c", 2 * len(data["axes"])), data.get("field", "Q"),
                             schedule)
    return compare_bars(data["M"], data["N"], data.get("c", 2), schedule)


def inner_product(data, result=None):
    """Polarize against the zero module on the same axes."""
    if result is None:
        result = solve(data)
    zero = {"nodes": []} if "axes" in data else []
    return (solve(dict(data, M=zero)).q2 + solve(dict(data, N=zero)).q2 - result.q2) / 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--schedule", choices=("linear", "dyadic", "weighted"),
                        help="override the schedule in the input file")
    parser.add_argument("--kernel", action="store_true", help="also compute the inner product")
    parser.add_argument("--pieces", action="store_true", help="show the phase-volume polynomial pieces")
    args = parser.parse_args()
    try:
        data = json.loads(args.file.read_text(encoding="utf-8-sig"), parse_float=str)
        if args.schedule:
            data["schedule"] = args.schedule
        result = solve(data)
        out = result.report(args.pieces)
        if args.kernel:
            out["kernel"] = exact_text(inner_product(data, result))
    except (KeyError, TypeError, ValueError, OSError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
