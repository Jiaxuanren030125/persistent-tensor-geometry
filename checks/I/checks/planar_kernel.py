"""Exact finite checks for the four-leg planar thresholds 16, 24, 32 and the hypergraph threshold 4.

This uses the cycle-class criterion proved in review/recovery-referee.md.
Python 3.10+, standard library only. Run with --verify to check the JSON.
The proof uses integer arithmetic, including a rank lower bound modulo 101.
No numerical width approximation, tensor array or exhaustive space of 31**6
graphs is needed. The largest projected set has under 110,000 entries.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from json import dumps
from math import gcd, prod
from pathlib import Path

CERT = Path(__file__).with_suffix(".json")
VERTICES = (1, 2, 3, 4)
EDGES = ((1, 2), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4))
CYCLES = tuple(
    c for size in (3, 4) for c in combinations(range(6), size)
    if all(sum(v in EDGES[e] for e in c) in (0, 2) for v in VERTICES)
)


def require(ok, *evidence):
    if not ok:
        raise ValueError(evidence)


def edge(i, j):
    return EDGES.index(tuple(sorted((i, j))))


def primitive(v, c):
    """Class key and common multiplier on cycle c (or a projected cycle)."""
    g = gcd(*(v[i] for i in c))
    return tuple(x // g if i in c else x for i, x in enumerate(v)), g


def peel(V, cycles):
    """A nonzero coefficient needs a second nonzero term in each class.

    Each class is disjoint from all other classes for that same cycle, so
    removing a singleton cannot affect any other test on the current cycle.
    """
    hist = []
    while V:
        before = len(V)
        sweep = []
        for c in cycles:
            singleton = {}
            for v in V:
                key = primitive(v, c)[0]
                singleton[key] = None if key in singleton else v
            V.difference_update(t for t in singleton.values() if t is not None)
            sweep.append(len(V))
        hist.append(sweep)
        if len(V) == before:
            break
    return sorted(V), hist


def projection_candidates(M):
    # Restrict to the first four edge slots. Every cycle meets these slots.
    # A second term obtained by scaling a cycle by t != 1 still projects
    # to a DIFFERENT term, so the projected support has no singleton classes.
    pc = tuple(tuple(i for i in c if i < 4) for c in CYCLES)
    require(pc == ((0, 1, 2), (0, 3), (1, 3), (2,), (0, 1), (0, 2, 3),
                   (1, 2, 3)), "projection order changed")

    # Test for at least two possible multipliers in the entire suffix-free
    # alphabet. The singleton slot (2,) passes automatically for M >= 2.
    def viable(*labels):
        return M * gcd(*labels) >= 2 * max(labels)

    alphabet = range(1, M + 1)
    projected = {
        (x, y, z, u) for x, y, z in product(alphabet, repeat=3)
        if viable(x, y, z) and viable(x, y)
        for u in alphabet if viable(x, u) and viable(y, u)
        and viable(x, z, u) and viable(y, z, u)
    }
    n0 = len(projected)
    support, sweeps = peel(projected, pc)
    labels = sorted({a for v in support for a in v})
    orders = {tuple(edge(p[i-1], p[j-1]) for i, j in EDGES[:4])
              for p in permutations(VERTICES)}
    # The unknown relation need NOT be symmetric, but every relabeling
    # of it must pass the same necessary test on the first four slots.
    candidates = set()
    for v in support:
        for suffix in product(labels, repeat=2):
            full = v + suffix
            if all(tuple(full[i] for i in proj) in projected for proj in orders):
                candidates.add(full)
    n1 = len(candidates)
    final, sweeps6 = peel(candidates, CYCLES)
    return final, dict(label_max=M, projected_capacity=M**4,
                       projected_initial=n0, projected_sweeps=sweeps,
                       projected_survivors=len(support), projected_labels=labels,
                       six_edge_candidates=n1, six_edge_sweeps=sweeps6,
                       six_edge_survivors=len(final))


def multiply_by_lengths(poly, edge_set, base):
    return {tuple(x * base if j in edge_set else x for j, x in enumerate(v)): a
            for v, a in poly.items()}


def cleaned(P):
    return {v: a for v, a in P.items() if a}


def cycle_product(special=None):
    """P, or P_c where that single cycle uses 3 in place of 2."""
    poly = {(1,) * 6: 1}
    for c in CYCLES:
        base = 3 if c == special else 2
        next_poly = Counter(multiply_by_lengths(poly, c, base))
        next_poly.update({v: -base * base * a for v, a in poly.items()})
        poly = cleaned(next_poly)
    return poly


def alternating_path(P):
    """P times the signed sum of the twelve undirected Hamilton paths."""
    out = Counter()
    for p in permutations(VERTICES):
        if p[0] > p[-1]:
            continue  # string reversal is an even permutation
        inversions = sum(a > b for a, b in combinations(p, 2))
        es = tuple(edge(a, b) for a, b in zip(p, p[1:]))
        term = multiply_by_lengths(P, es, 2)
        out.update({v: (-1)**inversions * a for v, a in term.items()})
    return cleaned(out)


def leg(v, i):
    return prod(x for x, e in zip(v, EDGES, strict=True) if i in e)


def merge(v, i, j):
    # Internal wire (i,j) is a nonzero vector after merging. Remove zero
    # directions. Parallel wires multiply in dimension.
    k, l = sorted(set(VERTICES) - {i, j})
    return (v[edge(i, k)] * v[edge(j, k)], v[edge(i, l)] * v[edge(j, l)],
            v[edge(k, l)])


def grouped_rows(terms):
    for c in CYCLES:
        rows = defaultdict(dict)
        for j, v in enumerate(terms):
            key, g = primitive(v, c)
            rows[key][j] = g * g
        yield from rows.values()


def joint_rows(terms):
    groups = defaultdict(dict)
    for j, v in enumerate(terms):
        groups[tuple(leg(v, i) for i in VERTICES)][j] = 1
    yield from groups.values()


def merged_rows(terms, pairs):
    for i, j in pairs:
        groups = defaultdict(dict)
        for col, v in enumerate(terms):
            groups[merge(v, i, j)][col] = 1
        yield from groups.values()


def modular_rank(rows, prime=101):
    # Rank modulo a prime is a lower bound for the rank over Q.
    pivots = {}
    for row in rows:
        v = {i: x % prime for i, x in row.items() if x % prime}
        while v:
            i = min(v)
            if i not in pivots:
                t = pow(v[i], -1, prime)
                pivots[i] = {k: a * t % prime for k, a in v.items()}
                break
            t = v[i]
            for k, a in pivots[i].items():
                new = (v.get(k, 0) - t * a) % prime
                if new:
                    v[k] = new
                else:
                    v.pop(k, None)
    return len(pivots)


def annihilates(rows, terms, coeff):
    return all(sum(a * coeff.get(terms[j], 0) for j, a in row.items()) == 0
               for row in rows)


def describe(coeff, M):
    require(coeff and max(max(v) for v in coeff) == M, "bad witness bound", M)
    terms = sorted(coeff)
    require(annihilates(grouped_rows(terms), terms, coeff), "planar failure", M)
    joint = annihilates(joint_rows(terms), terms, coeff)
    merged = annihilates(merged_rows(terms, EDGES), terms, coeff)
    require(joint == (M >= 24) and merged == (M == 32), "wrong tier", M)
    counts = {}
    for sign, name in ((1, "positive"), (-1, "negative")):
        atoms = [(v, c * sign) for v, c in coeff.items() if c * sign > 0]
        dimensions = [sum(c * leg(v, i) for v, c in atoms) for i in VERTICES]
        counts[name] = dict(blocks=sum(c for _, c in atoms), types=len(atoms),
                            leg_dimensions=dimensions)
    require(counts["positive"]["leg_dimensions"] == counts["negative"]["leg_dimensions"],
            "different dimensions", M)
    return dict(label_max=M, planar_equal=True, joint_legs_equal=joint,
                all_reduced_merges_equal=merged, **counts)


def hyper_labels(d, h):
    """Effective squared edge labels of an order-at-most-three block."""
    return tuple(x*x * prod(h[j] for j in range(4) if e in CYCLES[j])
                 for e, x in enumerate(d))


def hyper_lift(q):
    """Realize the dimension-4 witness by edge labels <=4 and triangles <=2."""
    exps = tuple(z.bit_length()-1 for z in q)
    require(tuple(2**a for a in exps) == q and max(exps) <= 5, "bad dyadic Q", q)
    odd = tuple(i for i, a in enumerate(exps) if a % 2)
    require(not odd or odd in CYCLES, "non-Eulerian support", q)
    if not odd:
        triangles = []
    elif len(odd) == 3:
        triangles = [CYCLES.index(odd)]
    else:
        diagonal = next(i for i in CYCLES[0] if i not in odd)
        require(exps[diagonal] >= 2, "missing chord", q)
        triangles = [j for j in range(4) if diagonal in CYCLES[j]]
    h = tuple(2 if i in triangles else 1 for i in range(4))
    d = tuple(2**((a - sum(i in CYCLES[j] for j in triangles))//2)
              for i, a in enumerate(exps))
    require(max(d) <= 4 and hyper_labels(d, h) == q, "realization error", q)
    return (d, h)


def test_hypergraphs():
    alphabet = (1, 2, 3)
    angles = tuple(product(alphabet, repeat=4))
    family = {hyper_labels(d, h) for d in product(alphabet, repeat=6) for h in angles}
    initial = len(family)
    final, sweeps = peel(family, CYCLES)
    require(initial == 57993 and not final, "hypergraph support")
    # Here X_e = 2^(distance_e / (2 W)), so the cycle constant is 2.
    H = {tuple(2 if i in CYCLES[0] else 1 for i in range(6)): 1}
    for c in CYCLES:
        next_H = Counter(multiply_by_lengths(H, c, 2))
        next_H.update({v: -2*a for v, a in H.items()})
        H = cleaned(next_H)
    lifts = {q: hyper_lift(q) for q in H}
    require(max(max(q) for q in H) == 32, "wrong effective bound")
    require(max(max(d) for d, h in lifts.values()) == 4, "wrong original bound")
    for c in CYCLES:
        rows = Counter()
        for q, a in H.items():
            key, g = primitive(q, c)
            rows[key] += g*a  # common SCALE on Q, not its square
        require(not any(rows.values()), "failed hypergraph cycle equation", c)
    stats = {}
    for sign, name in ((1, "positive"), (-1, "negative")):
        sub = [(lifts[q], sign * a) for q, a in H.items() if sign * a > 0]
        dims = [sum(m * leg(d, i) * prod(h[j] for j in range(4)
                    if any(i in EDGES[k] for k in CYCLES[j]))
                    for (d, h), m in sub) for i in VERTICES]
        stats[name] = dict(types=len(sub), blocks=sum(m for l, m in sub),
                           leg_dimensions=dims)
    require(stats["positive"]["leg_dimensions"] == stats["negative"]["leg_dimensions"],
            "hypergraph leg dimensions")
    return dict(original_label_cap=3, possible_labels=3**10, distinct_Q=initial,
                elimination=sweeps, survivors=len(final),
                witness_max_pair=4, witness_max_triple=2, witness_max_Q=32,
                **stats)


def mass_check(mixed):
    weights = {(1,) * 6: 1}
    for j, c in enumerate(CYCLES):
        a, b, h = (5, 12, 13) if (mixed and j == 0) else (3, 4, 5)
        require(a*a + b*b == h*h, "not Pythagorean")
        new = Counter(multiply_by_lengths(weights, c, a))
        new.update(multiply_by_lengths(weights, c, b))
        new.subtract(multiply_by_lengths(weights, c, h))
        weights = cleaned(new)
    terms = sorted(weights)
    require(annihilates(grouped_rows(terms), terms, weights), "bad mass witness")
    plus = sum(c for c in weights.values() if c > 0)
    minus = -sum(c for c in weights.values() if c < 0)
    max_m = max(map(abs, weights.values()))
    require((plus+minus, max_m) == ((2187, 1) if mixed else (2183, 2)), "mass bound")
    return dict(positive=plus, negative=minus, terms=len(terms), total=plus+minus,
                max_abs_coefficient=max_m, largest_edge=max(max(t) for t in terms),
                per_diagram_block_count=2*(plus+minus), per_color_cap=2*max_m)


def alternating_quadrilaterals():
    # Multiply the seven signed factors by the determinant of the three
    # exponential evaluations on the three distinct Hamilton cycles.
    base = {(1,) * 6: 1}
    for c in CYCLES:
        tmp = Counter(multiply_by_lengths(base, c, 3))
        tmp.update(multiply_by_lengths(base, c, 4))
        tmp.subtract(multiply_by_lengths(base, c, 5))
        base = cleaned(tmp)
    coeff = Counter()
    for p in permutations((3, 4, 5)):
        term = base
        for c, z in zip(CYCLES[4:], p, strict=True):
            term = multiply_by_lengths(term, c, z)
        odd = sum(a > b for a, b in combinations(p, 2)) % 2
        if odd:
            coeff.subtract(term)
        else:
            coeff.update(term)
    coeff = cleaned(coeff)
    terms = sorted(coeff)
    require(annihilates(grouped_rows(terms), terms, coeff), "cycle profile")
    require(annihilates(joint_rows(terms), terms, coeff), "joint profile")
    require(annihilates(merged_rows(terms, EDGES), terms, coeff), "reduced mergers")
    for a, b in EDGES:
        perm = {j: b if j == a else a if j == b else j for j in VERTICES}
        indices = [edge(perm[i], perm[j]) for i, j in EDGES]
        for v, count in coeff.items():
            require(coeff.get(tuple(v[j] for j in indices)) == -count, "antisymmetry")
    mass = sum(abs(n) for n in coeff.values())
    require(mass == 8724 and max(map(abs, coeff.values())) == 2,
            "wrong determinant example")
    return dict(types=len(terms), total=mass, per_diagram_block_count=2*mass,
                per_color_cap=4, max_edge=max(max(t) for t in terms),
                planar_equal=True, joint_legs_equal=True, all_reduced_merges_equal=True)


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    terms, elimination = projection_candidates(31)
    basis = [cycle_product()] + [cycle_product(c) for c in CYCLES]
    P = basis[0]
    require(sorted(set().union(*basis)) == terms, "projected support")
    require(len(P) == 127 and len(terms) == 575, "support cardinality")
    # Coefficient 1 at the all-selected monomial uniquely identifies each
    # basis vector. Their leading labels are 16 everywhere for P, and 24
    # on precisely the special cycle, 16 elsewhere, for each P_c.
    lead = [(16,) * 6] + [tuple(24 if i in c else 16 for i in range(6))
                          for c in CYCLES]
    for i, poly in enumerate(basis):
        require([poly.get(v, 0) for v in lead] == [int(i == j) for j in range(8)],
                "basis pivot", i)
    rows = list(grouped_rows(terms))
    require(all(annihilates(rows, terms, B) for B in basis), "failed cycle relation")
    r = modular_rank(rows)
    require(r == len(terms) - 8, "planar kernel rank", r)
    # The three high binary products use precisely the pairs among 1,2,3.
    high = list(merged_rows(terms, [(1, 2), (1, 3), (2, 3)]))
    r_high = modular_rank(rows + high)
    require(r_high == len(terms), "high products rank", r_high)
    # The two-dimensional residual intersection with joint leg data
    # consists of differences between replacements on the three quadrilaterals.
    jrows = list(joint_rows(terms))
    r_joint = modular_rank(rows + jrows)
    require(r_joint == len(terms) - 2, "joint leg rank", r_joint)
    shifts = []
    for other in (basis[6], basis[7]):
        diff = Counter(basis[5])
        diff.subtract(other)
        shifts.append(cleaned(diff))
    require(all(annihilates(jrows, terms, w) for w in shifts), "joint witnesses")
    witnesses = [describe(P, 16), describe(shifts[0], 24),
                 describe(alternating_path(P), 32)]
    result = dict(edge_order=EDGES, cycles_zero_based=CYCLES, elimination=elimination,
                  columns=len(terms), cycle_equations=len(rows), rank_mod_101=r,
                  cycle_plus_joint_rank_mod_101=r_joint,
                  cycle_plus_three_high_products_rank_mod_101=r_high,
                  primitive_basis_pivots=lead, witnesses=witnesses,
                  order_three_hypergraphs=test_hypergraphs(),
                  mass_witnesses=[mass_check(False), mass_check(True)],
                  alternating_quadrilaterals=alternating_quadrilaterals())
    data = dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        CERT.write_text(data, encoding="utf-8", newline="\n")
    if args.verify:
        require(CERT.read_text(encoding="utf-8") == data, "certificate mismatch")
    if args.write or args.verify:
        print("PASS", CERT.name, "columns", len(terms),
              "ranks mod 101", r, r_joint, r_high, "thresholds 16, 24, 32, hypergraph threshold 4")
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
