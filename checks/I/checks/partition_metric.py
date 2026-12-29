"""Finite tests of the two metric constructions in notes/partition-audit.md.

Each of the two four-slot gadgets is built from simplicial products of spheres.
The cohomology, products and all restrictions along the used subset chains
are computed, rather than inferred from the proposed manifold descriptions.
The metric test then uses the positive-degree wedge decomposition, so that
the large wedge need not be expanded in memory.

Usage: python partition_metric.py [--verify | --write]
Python 3.10+, standard library. The local partition_simplex.py is required.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
import json
from pathlib import Path
import sys

CERT = Path(__file__).with_suffix(".json")
sys.dont_write_bytecode = True
spec = spec_from_file_location("partition_simplex", CERT.with_name("partition_simplex.py"))
if spec is None or spec.loader is None:
    raise ImportError("partition_simplex.py")
aw = module_from_spec(spec)
spec.loader.exec_module(aw)
require = aw.require
DIST = ((0, 2, 3, 4), (2, 0, 4, 3), (3, 4, 0, 2), (4, 3, 2, 0))
SLOTS = sorted(set(DIST[0]))
K = len(SLOTS)


def gadget(mode):
    """Return P, the marked simplex and the ordered unmarked simplices."""
    code = {"C1": "separate_partitions_equal", "C2": "cup_flags_equal"}[mode]
    prefix, first, marked = aw.pair(code)
    fillers = [first]
    while len(fillers) < K-1:
        offset = max(set().union(*prefix)) + 1
        if mode == "C1":
            v = (0, *range(offset, offset+5))
            closed = aw.closure(set(combinations(v, 5)))
            f = v[1:]
        else:
            a = aw.sphere_product(1, 3)
            labels = {j: (offset+j-1 if j else 0) for j in set().union(*a)}
            closed = aw.closure(aw.relabel(a, labels))
            f = min(aw.relabel(a, labels))
        require(prefix & closed == {(0,)}, "incorrect pointed wedge")
        prefix |= closed - {f}
        fillers.append(f)
    for f in (marked, *fillers):
        aw.ordered_prefix(prefix, f)
    return prefix, (marked, *fillers)


def schedules():
    """Slot for each simplex, the first component is always the marked one."""
    result = {}
    for u in SLOTS:
        plan = [u] + [v for v in SLOTS if v != u]
        result[u] = plan
    return result


def support(schedule, current):
    return sum(1 << i for i, v in enumerate(schedule) if v <= current)


def compute(mode):
    prefix, faces = gadget(mode)
    plans = schedules()
    masks = {v: [0] + [support(plan, slot) for slot in SLOTS] for v, plan in plans.items()}
    states = sorted({m for path in masks.values() for m in path})
    arrows = sorted({(a, b) for path in masks.values() for a, b in zip(path, path[1:])})
    spaces = {}
    dims = {}
    for m in states:
        h = aw.Cohomology(prefix | {f for j, f in enumerate(faces) if m & (1 << j)})
        spaces[m] = h
        s = m & 1
        count = m.bit_count()
        n13, n22 = aw.dim(h.part[1, 3]), aw.dim(h.part[2, 2])
        n2 = aw.dim(h.cup[4, 2])
        if mode == "C1":
            require(h.betti == [1, 1, 2, 1, 1+count], "C1 Betti")
            require((n13, n22, n2) == (1, 1, 1+s), "C1 positive products")
        else:
            require(h.betti == [1, K-1, 2, K-1, count], "C2 Betti")
            require((n13, n22, n2) == (count-s, s, count), "C2 positive products")
        require(all(aw.dim(w) == 0 for p, w in h.part.items() if len(p) > 1
                    and p not in ((1, 3), (2, 2))), "other products")
        dims[m] = [h.betti[4], n13, n22, n2]
    for a, b in arrows:
        require((a | b) == b and (a ^ b).bit_count() == 1, "one simplex at a time")
        small, large = spaces[a], spaces[b]
        r = large.restrict_to(small)
        for i in range(5):
            require(aw.dim(aw.span(r[i])) == small.betti[i], "ordinary surjectivity")
        for p, w in large.part.items():
            image = aw.span(aw.apply(r[sum(p)], x) for x in w)
            require(image == small.part[p], "partition surjectivity")
        for (d, k), w in large.cup.items():
            image = aw.span(aw.apply(r[d], x) for x in w)
            require(image == small.cup[d, k], "cup surjectivity")
    return {
        "common_prefix_f_vector": spaces[0].count,
        "terminal_f_vector": spaces[2**K-1].count,
        "marked_then_fillers": faces,
        "masks_from_prefix": masks,
        "number_of_adjacent_restrictions_checked": len(arrows),
        "dims_H4_P13_P22_C2": dims,
    }


def test_metric(mode, data):
    """Use a non-ultrametric four-point metric and all 6 nontrivial pairs."""
    m = len(DIST)
    require(all(sorted(row) == SLOTS for row in DIST), "slot sets")
    require(all(DIST[i][j] == DIST[j][i] <= DIST[i][k]+DIST[k][j]
                for i, j, k in product(range(m), repeat=3)), "metric")
    require(any(DIST[i][j] > max(DIST[i][k], DIST[k][j])
                for i, j, k in product(range(m), repeat=3)), "test should not be ultrametric")
    length = max(SLOTS)
    gap = 2*(length+1) + 1
    centres = [(i*gap, (m-1-i)*gap) for i in range(m)]
    plans = schedules()
    visible = 3 if mode == "C1" else 2
    dims = data["dims_H4_P13_P22_C2"]

    def wedge_rank(s, threshold):
        result = 0
        for j, choice in enumerate(DIST[s]):
            if len(threshold) == 1:
                # Every P is already present before the first slot.
                stage = threshold[0] - j*gap
            else:
                stage = min(threshold[a]-centres[j][a] for a in range(2))
                if stage < 0:
                    continue
                stage -= 1
            result += dims[support(plans[choice], stage)][visible]
        return result

    records = []
    for s, t in combinations(range(m), 2):
        delta = DIST[s][t]
        # i=s is a maximizing coordinate. Its special times are 0 and delta.
        i = s
        largest = max(abs(x-y) for a, b in zip(DIST[s], DIST[t])
                      for x, y in zip(plans[a], plans[b]))
        require(largest == delta, "actual simplex movement")
        early = (i*gap,)
        corner = tuple(c+1 for c in centres[i])
        # Check one representative of each event and complementary open cell
        # in [0, delta). All relevant birth offsets in that range are slots.
        events = [v for v in SLOTS if 0 <= v <= delta]
        tests = sorted(events[:-1] + [Fraction(x+y, 2) for x, y in zip(events, events[1:])])
        for origin in (early, corner):
            for eps in tests:
                later = tuple(x+eps for x in origin)
                require(wedge_rank(s, origin) == wedge_rank(t, later)+1,
                        "rank witness against erosion")
        records.append({"s": s, "t": t, "delta": delta,
                        "max_simplex_time_change": largest,
                        "epsilon_representatives": list(map(str, tests))})
    return records


def rips_check(mode):
    """Build the full wedge incidence graph and its distance histograms.

    Distances of all incomparable pairs coincide. They are counted by
    subtraction to avoid materializing a dense distance matrix.
    """
    p, faces = gadget(mode)
    m = len(DIST)
    gap = 2*(max(SLOTS)+1)+1
    common, choices = set(), []
    stride = max(set().union(*p))+1
    for i in range(m):
        def identify(face):
            return tuple(v+i*stride if v else 0 for v in face)
        local = {identify(f) for f in p}
        require(not i or common & local == {(0,)}, "full wedge intersection")
        common |= local
        choices.append(tuple(map(identify, faces)))
    start = {f: j for j, f in enumerate(sorted(common, key=lambda v: (len(v), v)))}
    all_faces = common | set().union(*choices)
    n = len(all_faces)
    require(n == len(common)+m*K, "special slots")
    comparable = [(x, y) for y in sorted(all_faces) for size in range(1, len(y))
                  for x in combinations(y, size)]
    require(len(comparable) == len(set(comparable)), "comparable pairs")
    require(all(x in common for x, y in comparable), "maximal simplices")
    counts = Counter(y for x, y in comparable)
    require(all(counts[y] == 30 for y in all_faces-common), "four-simplex incidence count")
    plans = schedules()
    upper_time = len(common)+(m-1)*gap+max(SLOTS)
    h = upper_time+max(SLOTS)+1
    base = 8*n*h
    margin = base**2 - n*(2*base*h + h**2)
    require(margin > 0, "Euclidean Gram inequality")
    n_pairs = n*(n-1)//2
    rows, hs = [], []
    for row in DIST:
        birth = dict(start)
        for i, special_time in enumerate(row):
            for f, t in zip(choices[i], plans[special_time]):
                birth[f] = len(common)+i*gap+t
        require(len(set(birth.values())) == n and max(birth.values()) == upper_time,
                "one common schedule")
        require(all(birth[x] < birth[y] for x, y in comparable), "valid births")
        ds = [base+birth[y] for x, y in comparable]
        hist = Counter(ds)
        hist[base+h] = n_pairs-len(comparable)
        require(sum(hist.values()) == n_pairs, "full distance multiset")
        hs.append(hist)
        rows.append(ds)
    require(all(hist == hs[0] for hist in hs), "common pair-distance histogram")
    for i, j in combinations(range(m), 2):
        discrepancy = max(abs(a-b) for a, b in zip(rows[i], rows[j]))
        require(discrepancy == DIST[i][j], "identity correspondence distortion")
    digest = sha256(json.dumps(sorted(hs[0].items()), separators=(",", ":")).encode()).hexdigest()
    return {"n_points_per_cloud": n, "n_pairs": n_pairs,
            "n_comparable_pairs": len(comparable), "euclidean_gram_margin": margin,
            "last_birth_offset": upper_time, "H": h, "R": base,
            "common_distance_histogram_sha256": digest,
            "all_identity_distortions_match": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true")
    group.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    out = {"field": "F2", "metric": DIST, "slots": SLOTS,
           "mask_convention": "Bit 0 for the marked simplex, remaining bits for fillers."}
    for mode in ("C1", "C2"):
        data = compute(mode)
        data["one_and_two_parameter_witnesses"] = test_metric(mode, data)
        data["rips_construction"] = rips_check(mode)
        out[mode] = data
    out["result"] = "PASS"
    rendered = json.dumps(out, indent=2, sort_keys=True) + "\n"
    if args.write:
        CERT.write_text(rendered, encoding="utf-8", newline="\n")
    if args.verify:
        require(CERT.read_text(encoding="utf-8") == rendered, "stored result mismatch")
        print("PASS", CERT.name)
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
