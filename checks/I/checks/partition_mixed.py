"""Exact finite tests for the crossed (5,5,7) cup tensors in notes/TDA-cup.md.

python checks/partition_mixed.py --verify
python checks/partition_mixed.py --write

The graph input is the set of nonzero basis products, each with a *different*
output basis coordinate. All integer/rational tests use the standard library.
No logarithm or floating-point calculation is used for the signs. This tests
the tensor examples and their four nonzero typed diagram cases, not the
topological realization or general interleaving proofs.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from typing import Iterable

CERT = Path(__file__).with_suffix(".json")
T = ((0, 0), (1, 0), (2, 0), (3, 1), (3, 2), (4, 3), (4, 4))
U = tuple((b, a) for a, b in T)


def require(ok: bool, detail: str) -> None:
    if not ok:
        raise ValueError(detail)


def powers(edges, m):
    return [tuple(zip(*e)) for e in product(edges, repeat=m)]


def blocks(edges):
    """Connected components, requiring each to be a complete bipartite graph."""
    pending = set(edges)
    parts = []
    require(len(pending) == len(edges), "edge multiplicity")
    while pending:
        start, end = next(iter(pending))
        left, right = {start}, {end}
        while True:
            new_left = {i for i, j in pending if j in right}
            new_right = {j for i, j in pending if i in left}
            if left == new_left and right == new_right:
                break
            left, right = new_left, new_right
        region = set(product(left, right))
        require(region <= pending, "incomplete bipartite block")
        pending -= region
        parts.append((len(left), len(right)))
    return sorted(parts)


def coordinate_ranks(edges):
    """Rows of every flattening have nonempty disjoint support on active labels."""
    triples = [(x, y, r) for r, (x, y) in enumerate(edges)]
    dims = []
    for d in range(3):
        require(len({t[:d]+t[d+1:] for t in triples}) == len(triples),
                "overlapping flattening rows")
        dims.append(len({t[d] for t in triples}))
    return dims


def support_histogram(edges, q):
    """Distribution of rank(y -> B(x,y)) over all x from its support set."""
    left = sorted({x for x, _ in edges})
    hist = Counter()
    for mask in range(1 << len(left)):
        chosen = {x for i, x in enumerate(left) if mask & (1 << i)}
        right = {y for x, y in edges if x in chosen}
        # Distinct active columns of the y-slice have disjoint supports.
        hist[len(right)] += (q-1)**len(chosen)
    require(sum(hist.values()) == q**len(left), "slice population")
    return hist


def bias(edges, q):
    counts = support_histogram(edges, q)
    return sum(Fraction(n, q**r) for r, n in counts.items()) / sum(counts.values())


def direct_prime_bias(edges, prime):
    # Independent brute force on the two small prime fields only.
    vectors = list(product(range(prime), repeat=5))
    zeros = sum(all(x[i] * y[j] % prime == 0 for i, j in edges)
                for x, y in product(vectors, repeat=2))
    return Fraction(zeros, len(vectors)**2)


def finite_tests():
    ret = {}
    for q in (2, 3, 4, 5, 7, 8, 9):
        def star(n):
            return Fraction(1, q) + Fraction(1, q**n) - Fraction(1, q**(n+1))
        val = bias(T, q)
        require(val == bias(U, q) == star(3)*star(2)**2, "analytic bias")
        if q in (2, 3):
            require(val == direct_prime_bias(T, q) == direct_prime_bias(U, q),
                    "prime enumeration")
        hx, hy = (support_histogram(g, q) for g in (T, U))
        require(hx[1] == q**3 - 1 and hy[1] == 2*(q**2-1), "rank-one loci")
        ret[q] = {
            "common_bias": str(val),
            "direct_prime_enumeration": q in (2, 3),
            "T_left_rank_counts": [hx[i] for i in range(6)],
            "U_left_rank_counts": [hy[i] for i in range(6)],
        }
    return ret


def diagram(left: str, right: str, w: int):
    """V on rows, W on columns. w selects the W branch in the two diagrams."""
    rows = (0, 1) if left == "C" else (0,)
    cols = (0, 1) if right == "C" else (w,)
    return {((i, x), (j, y), (i, j, z)) for i, j in product(rows, cols)
            for z, (x, y) in enumerate(T if i == j else U)}


def cross_cases():
    result = {}
    for left, right in product(("C", "V"), ("C", "W")):
        tags = left + right
        source, target = (diagram(left, right, w) for w in (0, 1))
        # One simultaneous ambient map on output spaces preserves all four
        # image subspaces, even when it need not intertwine multiplication.
        perm_outputs = {(i, 1-j, z) for _, _, (i, j, z) in source}
        require(perm_outputs == {z for _, _, z in target}, "embedded images")
        # Single-query isomorphisms may differ from the ambient one.
        if right == "C":
            mapped = source
        elif left == "C":
            mapped = {((1-i, x), (1-j, y), (1-i, 1-j, z))
                      for (i, x), (j, y), (_, _, z) in source}
        else:
            mapped = {((0, y), (1, x), (0, 1, z))
                      for (_, x), (_, y), (_, _, z) in source}
        require(mapped == target, "support permutation " + tags)
        a, b = ([(x, y) for x, y, _ in sorted(s)] for s in (source, target))
        require(coordinate_ranks(a) == coordinate_ranks(b), "three labelled cuts")
        values = {}
        for q in (2, 3, 4, 5, 7):
            v = bias(a, q)
            require(v == bias(b, q), "mixed bias")
            values[q] = str(v)
        result[tags] = {"common_ranks": coordinate_ranks(a),
                        "shared_ambient_output_map": True, "bias": values,
                        "input_swap_used": tags == "VW"}
    return result


def tensor_powers():
    ret = {}
    for m in range(1, 5):
        s, u = powers(T, m), powers(U, m)
        dims = [5**m, 5**m, 7**m]
        require(coordinate_ranks(s) == coordinate_ranks(u) == dims, "power cuts")
        require(set(s) == {(j, i) for i, j in u}, "power transpose")
        cs, cu = blocks(s), blocks(u)
        require(cs == sorted((b, a) for a, b in cu), "power components")
        largest = [max(x for x, y in c if y == 1) for c in (cs, cu)]
        require(largest == [3**m, 2**m], "rank-one linear spaces")
        ret[m] = {"dimensions": dims, "block_count": len(cs),
                  "T_delta1": 5**m-largest[0], "U_delta1": 5**m-largest[1]}
    return ret


def bound_fifth_root(n: int, units: int):
    target = n * units**5
    lo, hi = 0, (n+1)*units
    while lo+1 < hi:
        middle = (lo+hi)//2
        if middle**5 <= target:
            lo = middle
        else:
            hi = middle
    require(lo**5 <= target < hi**5, "fifth root interval")
    return lo, hi


def price_order():
    # d(X,Z)=4, d(Y,Z)=3, d(X,Y)=3, W=5. Sums are taken on F, not log F.
    units = 10**24
    def price(sizes: Iterable[tuple[int, int]]):
        pairs = [bound_fifth_root(left**4 * right**3, units) for left, right in sizes]
        return tuple(map(sum, zip(*pairs)))
    ft, fu = price(blocks(T)), price(blocks(U))
    require(ft[0] > fu[1], "ETG spectral order")
    return {"scale": units, "F_T": ft, "F_U": fu,
            "gap": [ft[0]-fu[1], ft[1]-fu[0]], "W": 5}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="write adjacent JSON")
    group.add_argument("--verify", action="store_true", help="compare saved data")
    args = parser.parse_args()
    result = {"zero_based_edges_T": T, "zero_based_edges_U": U,
              "powers": tensor_powers(), "base": finite_tests(),
              "four_typed_cases": cross_cases(), "spectral_bounds": price_order(),
              "result": "PASS"}
    data = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if args.write:
        CERT.write_text(data, encoding="utf-8", newline="\n")
    if args.verify:
        require(CERT.read_text(encoding="utf-8") == data, "stored result mismatch")
        print("PASS", CERT.name)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
