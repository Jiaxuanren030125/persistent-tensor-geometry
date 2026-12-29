"""Independent certificate for the four-vertex planar graph-block price kernel at 16.

Python 3.10+, no packages, no floating point and no network. The mathematical
reduction and why every exclusion is sound are in review/four-etg.md, Sec. 2P.
This computation alone is not a proof of the analytic reduction. It counts
fiber representatives directly, without the bitmap of planar_kernel.py.
Run with --verify to compare with the recorded result; with no arguments,
the JSON result goes to standard output and no file is modified.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
import json


EDGES = tuple(combinations(range(1, 5), 2))
CYCLES = tuple(s for k in (3, 4) for s in combinations(range(6), k)
               if all(sum(v in EDGES[i] for i in s) % 2 == 0 for v in range(1, 5)))
LIMIT = 16


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def candidates():
    """Enumerate all tuples satisfying the one-step fiber test within [1,16]^6."""
    n = range(1, LIMIT+1)
    options = {(x, y): [z for z in n if gcd(x, y, z) > 1 or 2*max(x, y, z) <= LIMIT]
               for x, y in product(n, repeat=2)}
    for a, b, c in product(n, repeat=3):
        for d in options[a, b]:
            for e in options[a, c]:
                for f in options[b, c]:
                    if f not in options[d, e]:
                        continue
                    if gcd(a, b, e, f) == 1 and 2*max(a, b, e, f) > LIMIT:
                        continue
                    if gcd(a, c, d, f) == 1 and 2*max(a, c, d, f) > LIMIT:
                        continue
                    if gcd(b, c, d, e) == 1 and 2*max(b, c, d, e) > LIMIT:
                        continue
                    yield (a, b, c, d, e, f)


def key(x, cycle):
    """Unique projective-fiber representative, retaining labels off cycle."""
    d = gcd(*(x[i] for i in cycle))
    if d == 1:
        return x
    y = list(x)
    for i in cycle:
        y[i] //= d
    return tuple(y)


def sieve():
    points = list(candidates())
    initial = len(points)
    counts = []
    while True:
        before = len(points)
        record = []
        for cycle in CYCLES:
            keys = [key(x, cycle) for x in points]
            sizes = Counter(keys)
            points = [x for x, k in zip(points, keys) if sizes[k] >= 2]
            record.append(len(points))
            del keys, sizes
        counts.append(record)
        if len(points) == before:
            break
    return points, initial, counts


def generator():
    """Multiply the seven factors in ordinary integer polynomial arithmetic."""
    coeff = {(0,)*6: 1}
    for cycle in CYCLES:
        out = defaultdict(int)
        for exps, weight in coeff.items():
            out[exps] -= 4 * weight
            out[tuple(e + (i in cycle) for i, e in enumerate(exps))] += weight
        coeff = {k: v for k, v in out.items() if v}
    return {tuple(2**e for e in exps): weight for exps, weight in coeff.items()}


def verify_fibers(coeff):
    for cycle in CYCLES:
        rows = defaultdict(int)
        for x, weight in coeff.items():
            d = gcd(*(x[i] for i in cycle))
            rows[key(x, cycle)] += weight * d**2
        check(all(v == 0 for v in rows.values()), 'weighted fiber failure')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    opts = parser.parse_args()
    check(CYCLES == ((0,1,3), (0,2,4), (1,2,5), (3,4,5),
                     (0,1,4,5), (0,2,3,5), (1,2,3,4)), 'cycle ordering')
    points, initial, counts = sieve()
    check(len(points) == 127, 'unexpected survivor count')
    check(set(sum(points, ())) == {1, 2, 4, 8, 16}, 'non-dyadic survivor')
    coeff = generator()
    check(set(points) == set(coeff), 'survivor and generator support differ')
    check(max(map(max, points)) == LIMIT, 'threshold not attained')
    verify_fibers(coeff)
    summaries = []
    for sign in (1, -1):
        terms = {x: c*sign for x, c in coeff.items() if c*sign > 0}
        totals = [sum(c * prod(x[i] for i, e in enumerate(EDGES) if v in e)
                      for x, c in terms.items()) for v in range(1, 5)]
        summaries.append(dict(sign=sign, distinct_terms=len(terms), blocks=sum(terms.values()),
                              leg_dimensions=totals))
    check(summaries[0]['leg_dimensions'] == summaries[1]['leg_dimensions'], 'leg dimension mismatch')
    canonical = ''.join(','.join(map(str, x)) + '=' + str(coeff[x]) + '\n' for x in sorted(coeff))
    report = json.dumps(dict(limit=LIMIT, edge_order=EDGES, cycles_zero_based=CYCLES,
                             input_box=LIMIT**6, one_step_test=initial, survivors_by_cycle=counts,
                             fixed_point=len(points), dimensions=sorted(set(sum(points, ()))),
                             support_equals_generator_support=True, weighted_fibers_zero=True,
                             generator_sha256=sha256(canonical.encode('ascii')).hexdigest(),
                             parts=summaries), indent=2)
    if opts.verify:
        saved = Path(__file__).with_suffix(".json").read_text(encoding="utf-8-sig")
        check(json.loads(report) == json.loads(saved), "saved result differs")
        print("PASS independent fiber counts and all weighted generator equations")
    else:
        print(report)


if __name__ == '__main__':
    main()
