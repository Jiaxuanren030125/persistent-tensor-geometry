"""Exact nested law costs and a certified coupling for rational barcodes.

Run with no argument for a demo, or pass a JSON file or '-' for stdin.
The keys 'mu' and 'nu' hold lists of objects with keys 'weight' and 'bars'.
A bar is [birth, death]. Integers, decimals and rational strings are accepted.
The optional key 'p' is a positive integer. Row numbers in the output start at 0.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil
import json
import sys


def parse_law(rows):
    data = []
    for row in rows:
        w = Q(row["weight"])
        bars = tuple(sorted(tuple(map(Q, pair)) for pair in row["bars"]))
        if w < 0 or any(x >= y for x, y in bars):
            raise ValueError("Weights must be nonnegative and each birth must precede death")
        data.append((w, bars))
    if sum(w for w, _ in data) != 1:
        raise ValueError("Weights in each law must sum to 1")
    return data


def partition(labels):
    groups = defaultdict(list)
    for i, key in enumerate(labels):
        groups[key].append(i)
    return tuple(sorted(map(tuple, groups.values())))


def lattice(bars, b, t, z):
    # The ordered indices are kept. A run [i,j) is stored using only its ends.
    return tuple(sorted((i, j) for left, right in bars
                        if (i := ceil((left + t - z) / b))
                        < (j := ceil((right - t - z) / b))))


def power_mean(values, p):
    # Average of the p-th power of an affine function on a triangle.
    x, y, z = values
    return 2 * sum(x**i*y**j*z**(p-i-j) for i in range(p+1)
                   for j in range(p+1-i)) / ((p+1)*(p+2))


def cells(cuts, b, p):
    # alpha=(z-t) mod b and beta=(z+t) mod b are independent uniforms.
    walls = sorted({Q(0), b} | {x % b for x in cuts})
    intervals = list(zip(walls, walls[1:]))
    for (x, u), (y, v) in product(intervals, repeat=2):
        weight = (u-x)*(v-y)/(2*b*b)
        for vertices in [((x, y), (u, y), (u, v)), ((x, y), (x, v), (u, v))]:
            alpha = sum(i for i, _ in vertices)/3
            beta = sum(j for _, j in vertices)/3
            wrap = int(beta < alpha)
            times = [(b*(1+wrap)+j-i)/2 for i, j in vertices]
            t = sum(times)/3
            cap = [2*w+b for w in times]
            fine = power_mean(cap, p)
            coarse = sum(power_mean([w+(e+1)*b for w in cap], p) for e in (1, 2))/2
            yield alpha, t, weight, coarse-fine


def solve(instance):
    p = instance.get("p", 2)
    if type(p) is not int or p < 1:
        raise ValueError("p must be a positive integer")
    mu, nu = parse_law(instance["mu"]), parse_law(instance["nu"])
    rows, n = mu + nu, len(mu)
    bars = [b for _, b in rows]
    weights = [w for w, _ in rows]
    signed = [w if i < n else -w for i, w in enumerate(weights)]
    cuts = sorted({x for group in bars for interval in group for x in interval})
    gap = min((y-x for x, y in zip(cuts, cuts[1:])), default=Q(1))
    span = max((y-x for group in bars for x, y in group), default=Q(0))
    start, end = Q(1), Q(1)
    while 12*start >= gap:
        start /= 2
    while end <= span:
        end *= 2
    if start >= end:
        start = end/2

    def metrics(part):
        gaps = [sum(signed[i] for i in cell) for cell in part]
        return sum(map(abs, gaps))/2, sum(g*g for g in gaps)/2

    def at(b, t, z):
        return partition(lattice(B, b, t, z) for B in bars)

    first = partition(bars)
    tv0, sq0 = metrics(first)
    total = 2*start**p*tv0/(2**p-1)
    mmd = 2*start**p*sq0/(2**p-1)
    calibrated = start**p*tv0*(6**(p+1)-4**(p+1))/(2*(p+1))
    layers, witnesses = [], {}
    a = start
    while a < end:
        b = 2*a
        flow = Counter()
        for alpha, t, wt, k in cells(cuts, b, p):
            child = at(b, t, (alpha+t) % b)
            tv, sq = metrics(child)
            total += 2*a**p*wt*tv
            mmd += 2*a**p*wt*sq
            calibrated += wt*k*tv
            for e, digit in product((1, 2), (0, 1)):
                tp = t+e*a
                zp = (alpha+digit*b+tp) % (2*b)
                parent = at(2*b, tp, zp)
                assert all(any(set(c) <= set(f) for f in parent) for c in child)
                edge = child, parent
                flow[edge] += wt/4
                certificate = (tp+b, 2*b, tp, zp)
                idx = len(layers), edge
                if idx not in witnesses or certificate < witnesses[idx]:
                    witnesses[idx] = certificate
        assert flow.total() == 1
        layers.append(flow)
        a = b

    mass, cert = Counter(), {}
    path_count = 0
    while layers[0].total():
        path, node = [], first
        for layer in layers:
            edge = next(e for e, w in layer.items() if w and e[0] == node)
            path.append(edge)
            node = edge[1]
        assert len(node) == 1
        fraction = min(layer[e] for layer, e in zip(layers, path))
        path_count += 1
        for layer, e in zip(layers, path):
            layer[e] -= fraction
        residual = weights[:]
        levels = [(first, (Q(0),))] + [(e[1], witnesses[j, e]) for j, e in enumerate(path)]
        for part, cap in levels:
            for cell in part:
                left = [i for i in cell if i < n and residual[i]]
                right = [i for i in cell if i >= n and residual[i]]
                while left and right:
                    i, j = left[-1], right[-1]
                    take = min(residual[i], residual[j])
                    residual[i] -= take
                    residual[j] -= take
                    if not residual[i]:
                        left.pop()
                    if not residual[j]:
                        right.pop()
                    key = i, j-n
                    mass[key] += fraction*take
                    if key not in cert or cap < cert[key]:
                        cert[key] = cap
        assert not any(residual)
    assert not any(layer.total() for layer in layers)

    plan, bound = [], Q(0)
    for (i, j), weight in sorted(mass.items()):
        witness = cert[i, j]
        record = dict(mu=i, nu=j, mass=str(weight), delay=str(witness[0]))
        if witness[0]:
            delay, b, t, z = witness
            assert delay == t+b/2
            assert lattice(bars[i], b, t, z) == lattice(bars[n+j], b, t, z)
            record.update(spacing=str(b), time=str(t), phase=str(z))
        else:
            assert bars[i] == bars[n+j]
        bound += weight*witness[0]**p
        plan.append(record)
    for i, row in enumerate(mu):
        assert sum(w for (k, _), w in mass.items() if k == i) == row[0]
    for j, row in enumerate(nu):
        assert sum(w for (_, k), w in mass.items() if k == j) == row[0]
    assert bound <= calibrated/2**p and mmd <= total
    return dict(p=p, T_p=str(total), C_p=str(calibrated), affine_mmd_squared=str(mmd),
                plan_p_cost_upper_bound=str(bound), box_p_cost_upper_bound=str(calibrated/2**p),
                shells=len(layers), compressed_paths=path_count, plan=plan)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        if sys.argv[1] == "-":
            data = json.load(sys.stdin, parse_float=Q)
        else:
            with open(sys.argv[1], encoding="utf-8-sig") as handle:
                data = json.load(handle, parse_float=Q)
    else:
        data = {"p": 2,
                "mu": [{"weight": "2/3", "bars": [[0, 6], [8, 9]]},
                       {"weight": "1/3", "bars": []}],
                "nu": [{"weight": "1/2", "bars": [[0, 6], [8, 9]]},
                       {"weight": "1/2", "bars": [["1/4", 6]]}]}
    print(json.dumps(solve(data), indent=2))

