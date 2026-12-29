"""Exact finite checks for review/four-baselines.md, Python 3.10+, stdlib.

Run from any working directory. The default compares against the saved JSON.
Use --write to rebuild the JSON. No external files, samples or network.
"""
from __future__ import annotations

import argparse
import itertools as it
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import prod
from pathlib import Path

OUT = Path(__file__).with_suffix(".json")
PLUS = [(1, 2, 3), (2, 3, 1), (3, 1, 2)]
MINUS = [p[::-1] for p in PLUS]


def checked(ok, message):
    if not ok:
        raise ValueError(message)


def rank(rows):
    """Binary matrix rank, row integers with bit positions as column indices."""
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j in pivots:
                row ^= pivots[j]
            else:
                pivots[j] = row
                break
    return len(pivots)


def three_ranks(n1, n2, n3, entries):
    """Ranks of all three one-mode flattenings of a binary trilinear tensor."""
    a, b, c = [0] * n1, [0] * n2, [0] * n3
    for i, j, k in entries:
        a[i] ^= 1 << (j * n3 + k)
        b[j] ^= 1 << (i * n3 + k)
        c[k] ^= 1 << (i * n2 + j)
    return rank(a), rank(b), rank(c)


def graph_distribution(a, b, c):
    """Enumerate every lambda and contract the graph itself, not the rank formula."""
    n = a * b * c
    distribution = Counter()
    for lam in range(1 << n):
        form = [(h, l, m) for h, l, m in it.product(range(c), range(b), range(a))
                if lam >> ((h * b + l) * a + m) & 1]
        # Edge labels i=UV, j=UW, k=VW, h=UZ, l=VZ, m=WZ.
        entries = [((i * b + j) * c + h, (i * c + k) * b + l, (j * c + k) * a + m)
                   for i, j, k in it.product(range(a), range(b), range(c))
                   for h, l, m in form]
        obs = three_ranks(n, n, n, entries)
        rc, rb, ra = three_ranks(c, b, a, form)
        checked(obs == (a * b * rc, a * c * rb, b * c * ra), "graph ranks")
        distribution[obs] += 1
    minimal = (a * b, a * c, b * c)
    checked(distribution[minimal] == prod(2**i - 1 for i in (a, b, c)), "minimum")
    return distribution


def mul(p, q):
    table = defaultdict(int)
    for (x, y, z), m in p.items():
        for (i, j, k), n in q.items():
            table[x+i, y+j, z+k] += m * n
    return dict(table)


def at_one(p, u=True, v=True):
    table = defaultdict(int)
    for (x, y, z), n in p.items():
        table[x * u, y * v, z] += n
    return dict(table)


def at_zero(p, u=True, v=True):
    return {key: n for key, n in p.items() if (u or not key[0]) and (v or not key[1])}


def moment(table, i, j, k=0):
    return sum(F(n, 2**(i*x + j*y + k*z))
               for (x, y, z), n in table.items()) / sum(table.values())


def mask_checks():
    shapes = PLUS + MINUS + [(1, 1, 1), (2, 2, 2), (2, 2, 3)]
    raw = {p: graph_distribution(*p) for p in shapes}
    hs = {sign: mul(mul(raw[p], raw[q]), raw[r])
          for sign, (p, q, r) in (("+", PLUS), ("-", MINUS))}
    b = {s: {(i, j): moment(h, i, j) for i in (0, 1) for j in (0, 1, 2)}
         for s, h in hs.items()}
    checked([key for key in b["+"] if b["+"][key] != b["-"][key]] == [(1, 2)],
            "four-slot witness")
    checked(b["+"][1, 2] == F(39003216441449, 2**63), "positive calibration")
    checked(b["-"][1, 2] == F(41343359465255, 2**63), "negative calibration")
    # Only A, B, and the last centre input admit scalar coordinates.
    # All four big blocks share the same three scalar bits.
    full_bias = []
    count_checks = []
    query_sizes = []
    for mid, other in (("+", "-"), ("-", "+")):
        # Order 11, 10, 01, 00.
        masks = [(1, 1, mid), (1, 0, other), (0, 1, other), (0, 0, mid)]
        terms = []
        for a, v, d in it.product((0, 1), repeat=3):
            terms.append(prod(b[s][alpha*v*d, beta*a*d+a*v]
                              for alpha, beta, s in masks))
        full_bias.append(sum(terms, F()) / 8)
        # Unnormalised joint counts for the amplified bilinear probes.
        p = mul(mul(hs[mid], at_one(hs[other], True, False)),
                mul(at_one(hs[other], False, True), at_one(hs[mid], False, False)))
        lhs = mul(p, at_zero(p, False, False))
        rhs = mul(hs[mid], mul(at_zero(p, False, True), at_zero(p, True, False)))
        checked(lhs == rhs, "joint moment cancellation")
        checked(sum(p.values()) == 2**72, "joint moment mass")
        joint = sum(v for (x, y, _), v in p.items() if (x, y) == (2, 3))
        checked(joint == (441 + 21 * (mid == "+")) * 2**18, "literal fibres")
        count_checks.append(joint)
        query_sizes.append(len(p))
    checked(full_bias[0] - full_bias[1] ==
            (b["+"][1, 2] - b["-"][1, 2]) *
            b["+"][1, 1] * b["+"][0, 1] * b["+"][0, 2] / 8, "bias difference")
    checked(full_bias[0] != full_bias[1], "strict AR separation")
    for m in (6, 18):
        L = 1 + (2**m - 1)**2
        w = lambda r: F((2**(m-r)-1)*(2**m-1), L)
        checked(w(2) > w(3) > w(2)**2, "fibre size gap")
    # Three input probe projecting to H^6 and H^14. Only the small-block
    # model imposes the extra equation separately on each of three summands.
    triangle = {}
    for model in ("large", "small"):
        results = {}
        for sign, labels in (("+", PLUS), ("-", MINUS)):
            pieces = [hs[sign]] if model == "large" else [raw[p] for p in labels]
            zero = F(1, 2**(18 if model == "large" else 6))
            def factor(table, a, b, alpha, beta):
                if not (a and beta):
                    return moment(table, b*alpha, 0)
                return (zero * moment(table, b*alpha, 1) +
                        (1-zero)*zero * moment(table, b*alpha, 0))
            results[sign] = {(a, b, alpha, beta): prod(
                factor(h, a, b, alpha, beta) for h in pieces)
                for a, b, alpha, beta in it.product((0, 1), repeat=4)}
        distinct = [k for k in results["+"] if results["+"][k] != results["-"][k]]
        checked(distinct == ([(1, 1, 1, 1)] if model == "small" else []), "three-slot mask")
        if model == "small":
            checked(results["+"][1, 1, 1, 1] - results["-"][1, 1, 1, 1] ==
                    F(-3279533103, 2**65), "three-slot model calibration")
        totals = []
        for first, second in (("+", "-"), ("-", "+")):
            masks = [(1, 1, first), (1, 0, second), (0, 1, second), (0, 0, first)]
            totals.append(sum(prod(results[s][a,b,alpha,beta] for alpha,beta,s in masks)
                              for a,b in it.product((0,1),repeat=2)) / 4)
        checked((totals[0] == totals[1]) == (model == "large"), "three-slot total")
        triangle[model] = {
            "conditional_alpha_beta_11": [str(results[s][1,1,1,1]) for s in ("+", "-")],
            "full_bias_plus_minus": [str(v) for v in totals],
            "full_bias_gap": str(totals[0] - totals[1]),
        }
    return {
        "field": 2,
        "all_forms_checked": {str(p): sum(t.values()) for p, t in raw.items()},
        "moments_by_sign": {s: {str(k): str(v) for k, v in z.items()} for s, z in b.items()},
        "full_four_input_bias_plus_minus": [str(f) for f in full_bias],
        "actual_bias_gap_plus_minus": str(full_bias[0] - full_bias[1]),
        "three_slots_two_outputs": triangle,
        "joint_rank_2_3_counts_plus_minus": count_checks,
        "joint_rank_polynomial_terms_plus_minus": query_sizes,
        "joint_polynomial_cancellation": True
    }


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for offset in range(0, len(out), 2*step):
            for i in range(offset, offset + step):
                out[i], out[i+step] = out[i]+out[i+step], out[i]-out[i+step]
        step *= 2
    return tuple(out)


def pull_one(t, leg, matrix):
    # t has bit i+2j+4k at coordinate (i,j,k), matrix has bit j+2i at (i,j).
    out = 0
    for i in range(8):
        if t >> i & 1:
            for j in range(2):
                if matrix >> (j+2*((i >> leg) & 1)) & 1:
                    out ^= 1 << ((i & ~(1 << leg)) | (j << leg))
    return out


def fourier_checks():
    """Exhaustive ordered 2 by 2 by 2 check over F2."""
    vals = range(256)
    tables = [[[pull_one(t, leg, z) for t in vals] for z in range(16)]
              for leg in range(3)]
    invertible = [i for i in range(16) if rank([i & 3, i >> 2]) == 2]
    # Orthogonality for the third leg after evaluating the first two.
    # Each u encodes the first two transformed legs; each s is a test.
    orth = [[int(all(not ((x & y).bit_count() & 1)
                     for x in (u & 15, u >> 4) for y in (s & 15, s >> 4)))
             for u in vals] for s in vals]
    tests = []
    raw = []
    gl = []
    for t in vals:
        n = [0] * 256
        two = [b[a[t]] for a in tables[0] for b in tables[1]]
        for u in two:
            for z in tables[2]:
                n[z[u]] += 1
        # Direct contraction count and the Fourier transform agree.
        direct = tuple(16*sum(row[u] for u in two) for row in orth)
        checked(direct == walsh(n), "Fourier identity")
        checked(walsh(direct) == tuple(256*x for x in n), "Fourier inversion")
        checked(min(direct) > 0, "strict positivity")
        raw.append(n)
        tests.append(direct)
        gl.append({tables[2][c][tables[1][b][tables[0][a][t]]]
                   for a, b, c in it.product(invertible, repeat=3)})
    for x in vals:
        same = {y for y in vals if tests[x] == tests[y]}
        mutual = {y for y in vals if raw[x][y] and raw[y][x]}
        checked(same == gl[x] == mutual, "complete equality test")
    reps = sorted({min(g) for g in gl})
    order_failures = [(x, y) for x, y in it.product(reps, repeat=2)
                      if all(i >= j for i, j in zip(tests[x], tests[y]))
                      and not raw[y][x]]
    checked((24, 22) in order_failures, "small order example")
    return {
        "field": 2, "format": [2, 2, 2], "tensors": 256,
        "ordered_tensor_test_pairs": 65536, "map_tuples_per_tensor": 4096,
        "representatives_and_GL_orbit_sizes": [[x, len(gl[x])] for x in reps],
        "distinct_single_unamplified_biases": len({item[1] for item in tests}),
        "direct_bias_equals_Walsh": True, "inversion": True,
        "profile_equality_iff_GL_orbit": True,
        "order_failures_only_for_tests_of_this_format": order_failures,
    }


def gap_checks():
    # In W^tensor4 each of the four positions excites exactly one leg.
    chosen = [(0, 0, 15), (8, 4, 3), (4, 10, 1), (2, 5, 8), (6, 9, 0), (1, 2, 12)]
    axes = [set(seq) for seq in zip(*chosen)]
    checked(all(len(axis) == 6 for axis in axes), "six labels per leg")
    support = {abc for abc in it.product(*axes)
               if sum(abc) == 15 and (abc[0] | abc[1] | abc[2]) == 15}
    checked(support == set(chosen), "induced diagonal in W fourth power")
    checked(16*6 > 3**4, "spectral separation")
    # For each family in A5 check the stage/multiplicity argument exactly.
    # Each pair indexes the two slots' coordinates on the selected axis.
    # Doubling the differences for identical coordinates on the other axis
    # suffices as the differences are independent of the chosen pair.
    pairs = 0
    for n in range(3, 51):
        def statuses(x, y, offset):
            return Counter((x + offset >= r, y + offset >= r)
                           for r in range(1, n+1) for _ in range(2))
        for x, y in it.product(range(n-2), repeat=2):
            old = statuses(x, y, 0)
            new = statuses(x+1, y+1, 1)
            old[False, False] += 1
            checked(old - new == Counter({(False,False): 5}), "five early blocks")
            checked(new - old == Counter({(True,True): 4}), "four late blocks")
            checked(statuses(x,y,1) == statuses(x+1,y+1,0), "reverse stage count")
            pairs += 1
    multi = 0
    for n in range(3, 14):
        # Up to repeated slots and reordering, the nonempty subsets are all
        # input patterns in this family. Labels of partially converted slots
        # are retained. The other family can be treated independently.
        for mask in range(1, 1 << (n-2)):
            x = [t for t in range(n-2) if mask >> t & 1]
            def states(offset):
                return Counter(tuple(t+offset >= r for t in x) for r in range(1,n+1))
            d, w = (False,)*len(x), (True,)*len(x)
            checked(states(0) - states(2) == Counter({d: 2}), "multi-slot donor")
            checked(states(2) - states(0) == Counter({w: 2}), "multi-slot recipient")
            multi += 1
    return {"W_tensor4_induced_diagonal": chosen, "support_size": len(support),
            "counted_grid_pairs_H3_to_50": pairs,
            "counted_multi_patterns_per_axis_H3_to_13": multi,
            "base_bias_Delta3_F2": str(F(3, 4)**3),
            "base_bias_WsumW_F2": str(F(1, 2)**2)}


def bottleneck_twice(left, right):
    """Exact finite bars, integer endpoints. Square padding by diagonal points."""
    n, m = len(left), len(right)
    N = n + m
    weights = [[0] * N for _ in range(N)]
    for i, (a, b) in enumerate(left):
        for j, (c, d) in enumerate(right):
            weights[i][j] = 2*max(abs(a-c), abs(b-d))
        for j in range(m, N):
            weights[i][j] = b-a
    for i in range(n, N):
        for j, (c, d) in enumerate(right):
            weights[i][j] = d-c

    def good(threshold):
        owners = {}
        def route(i, seen):
            for j in range(N):
                if weights[i][j] <= threshold and j not in seen:
                    seen.add(j)
                    if j not in owners or route(owners[j], seen):
                        owners[j] = i
                        return True
            return False
        return all(route(i, set()) for i in range(N))
    return min(t for t in {0}.union(*map(set, weights)) if good(t))


def arm_checks():
    def h(table, s):
        return sum((x & s) == s for x in table)

    # Exact threshold on all multiplicity tables in selected small formats.
    formats = {}
    level_checks = {}
    for m, n in [(3,1), (3,2), (3,3), (3,4), (3,6), (4,4), (4,5), (5,3)]:
        rows = list(it.combinations_with_replacement(range(1<<m), n))
        seen = []
        for r in range(1,m+1):
            probes = [i for i in range(1<<m) if i.bit_count() <= r]
            seen.append(len({tuple(h(row,s) for s in probes) for row in rows}))
        first = seen.index(len(rows))+1
        checked(first == min(m,n.bit_length()), "small marginal threshold")
        formats[f"m={m},N={n}"] = {"histograms":len(rows), "distinct_by_r":seen}
        if m == 4 and n in (4,5):
            groups = defaultdict(list)
            for row in rows:
                key = tuple(h(row,s) for s in range(1<<m) if s.bit_count() <= 2)
                groups[key].append(row)
            levels = []
            for group in groups.values():
                if len(group) < 2:
                    continue
                dists = {max((s & -s).bit_length() for s in range(1,1<<m)
                             if h(left,s) != h(right,s))
                         for left,right in it.combinations(group, 2)}
                checked(4+len(dists)-1 <= n, "Walsh dimension obstruction")
                if n == 4:
                    checked(len(group) <= 2, "two objects at minimum size")
                levels.append((len(group),len(dists)))
            level_checks[n] = {"nonsingleton_classes":len(levels),
                               "max_class":max(x for x,y in levels),
                               "max_levels":max(y for x,y in levels)}

    # A10: test every pair of two-block multisets on three arms, including
    # duplicate rows, and all 3 budgets. Compare actual bar matching, not
    # merely sorted endpoints. Dying on the central arm adds extra bars.
    m = 3
    samples = list(it.combinations_with_replacement(range(1<<m), 2))
    pair_count = 0
    for tau in [(3, 2, 1), (1, 4, 2), (3, 3, 3)]:
        L = max(tau)
        def support(s):
            return [i for i in range(m) if s >> i & 1]
        def bars(row, s):
            T = 2*L+tau[1]
            return ([(max((tau[i] for i in support(s & ~x)), default=0), T) for x in row]
                    + [(2*L,T)] * h(row,2))
        for left,right in it.combinations(samples, 2):
            obs, pred = 0, 0
            for r in range(1,m+1):
                for s in range(1,1<<m):
                    if s.bit_count() != r:
                        continue
                    obs = max(obs,bottleneck_twice(bars(left,s),bars(right,s)))
                    if h(left,s) != h(right,s):
                        pred = max(pred,min(tau[i] for i in support(s)))
                checked(obs == 2*pred, "multiscale barcode formula")
                pair_count += 1

    # A9: enumerate actual shared input vectors in F2^2, compute their rank
    # vectors, pack the generating series into a single exact AR query.
    packed = set()
    w = [3*5**j for j in range(3)]
    for row in samples:
        ranks = []
        for v in range(4):
            ranks.append(tuple(sum(1 + ((x>>j)&1)
                                   for k,x in enumerate(row) if v>>k&1)
                               for j in range(3)))
        b = sum(F(1, 2**sum(x*y for x,y in zip(r,w))) for r in ranks)/4
        packed.add(b)
        enc = 4*b
        for r in it.product(range(5), repeat=3):
            i = sum(x*y for x,y in zip(r,w))
            checked((enc*2**i).__floor__()%8 == ranks.count(r),
                    "packed AR base-8 digit")
    checked(len(packed) == len(samples), "packed AR recovery")
    # A8: independent parity products over several finite field orders.
    parity = 0
    for m in range(3,11):
        for q in (2,3,4,5,7,9):
            betas = [prod(F(q**(m+x.bit_count())+q-1,q**(m+x.bit_count()+1))
                          for x in range(1<<m) if x.bit_count()%2 == e)
                     for e in (0,1)]
            checked(betas[0] > betas[1], "parity bias sign")
            parity += 1
    # The algebra-extension obstruction has no nonzero z0 over these fields.
    valid = {}
    for q in (2,3,5):
        maps = [(a,b,c,d,e,f) for a,b,c,d,e,f in it.product(range(q),repeat=6)
                if a*c%q==f and a*d%q==e and b*c%q==e and b*d%q==0]
        checked(all(z[4]==0 for z in maps), "W cannot extend old D in D")
        valid[q] = len(maps)
    return {"all_tables":formats, "barcode_budget_checks":pair_count,
            "r2_minimality_and_levels_on_4_arms":level_checks,
            "distinct_packed_AR_queries":len(packed), "parity_bias_signs":parity,
            "W_to_D_maps_with_z0_zero":valid}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = {"four_leg": mask_checks(), "Fourier": fourier_checks(),
              "gap": gap_checks(), "arms":arm_checks()}
    if args.write:
        OUT.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf8")
    else:
        expected = json.loads(OUT.read_text(encoding="utf8"))
        checked(json.loads(json.dumps(report)) == expected, "saved report differs")
    print("PASS four_baselines: K4 ranks, witnesses, moments, Fourier, W support, arm barcodes")


if __name__ == "__main__":
    main()
