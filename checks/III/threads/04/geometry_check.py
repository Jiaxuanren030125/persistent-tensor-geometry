#!/usr/bin/env python3
"""Check Section 10 for q=1 over F_2. Standard library, Python 3.10+.

The flag graph is explicit. Leaf sets and private Euclidean coordinates
are stored as integer multiplicities. Neither the full cloud nor its
quadratic distance matrix is materialized. A retained pendant edge
cannot occur in a cycle or a triangle. Isolated vertices are harmless.
"""
from collections import Counter
from itertools import combinations
from check import A, B, C, D, U, GRID, components, graph, require

SPHERE = tuple(frozenset(b) for r in (1, 2) for b in combinations(range(3), r))
VAL = 23*len(SPHERE)
W = 4*VAL + 4
K = 2*W + VAL + 2
Q = K + 2*VAL
L = 6*Q


def base(seq):
    verts, edges = graph(seq)
    grade = {frozenset([i]): birth for i, birth in verts.items()}
    grade.update({frozenset((u, v)): p for u, v, p in edges})
    i = 0
    for length in seq:
        # This labelling follows a_i, b_i, a_(i+1), b_(i+1), ...
        poly = list(range(2*i, 2*i+2*length))
        first = True
        while len(poly) > 3:
            k = 0 if first else -1
            earlier, centre, later = poly[k-1], poly[k], poly[k+1]
            diag = frozenset([earlier, later])
            require(diag not in grade, "diagonal repeats an edge")
            grade[diag] = U
            grade[frozenset([earlier, centre, later])] = U
            poly.pop(k)
            first = not first
        grade[frozenset(poly)] = U
        i += length
    degree = Counter(v for f in grade if len(f) == 2 for v in f)
    require(max(degree.values()) <= 5, "filled valence")
    for f in grade:
        for k in range(1, len(f)):
            for s in combinations(f, k):
                require(frozenset(s) in grade, "missing face")
    return grade, verts, edges


def reduced(vector, pivots):
    while vector:
        pivot = vector.bit_length()-1
        if pivot not in pivots:
            break
        vector ^= pivots[pivot]
    return vector


def insert(vector, pivots):
    vector = reduced(vector, pivots)
    if vector:
        pivots[vector.bit_length()-1] = vector


def flag_h1(indices, active_edges, component_classes, face_index):
    index = {edge: i for i, edge in enumerate(active_edges)}
    higher = {v: set() for v in indices}
    degree_one, degree_two = {}, {}
    for u, v in index:
        higher[u].add(v)
        insert((1 << u) ^ (1 << v), degree_one)

    def edge(i, j):
        return 1 << index[min(i, j), max(i, j)]

    for i, j in index:
        for k in higher[i] & higher[j]:
            insert(edge(i, j) ^ edge(i, k) ^ edge(j, k), degree_two)
    betti = len(index)-len(degree_one)-len(degree_two)
    require(betti == len(component_classes), "degree-one dimension")
    # Compare actual sphere classes, not only Betti numbers.
    extended = dict(degree_two)
    for bag in component_classes:
        ref = None
        for v in bag:
            basis = {s: face_index[frozenset([v]), s] for s in SPHERE}
            loop = 0
            for f in SPHERE:
                for g in SPHERE:
                    if f < g:
                        loop ^= edge(basis[f], basis[g])
            if ref is None:
                ref = loop
                insert(loop, extended)
            else:
                require(reduced(ref ^ loop, degree_two) == 0, "two representatives in one component")
    require(len(extended)-len(degree_two) == betti, "sphere classes span without relations")
    return betti


def run_case(seq):
    grade, verts, edges = base(seq)
    pairs = [(f, s) for f in grade for s in SPHERE]
    index = {v: i for i, v in enumerate(pairs)}
    births = [grade[f] for f, _ in pairs]
    main, dv = {}, [[0]*3 for _ in pairs]
    for i, j in combinations(range(len(pairs)), 2):
        f, x = pairs[i]
        g, y = pairs[j]
        if not ((f <= g and x <= y) or (g <= f and y <= x)):
            continue
        r = max(births[i][1], births[j][1])
        main[i, j] = r
        for s in range(r, 3):
            dv[i][s] += 1
            dv[j][s] += 1
    require(max(x[2] for x in dv) <= VAL, "valence")
    leaves, norm4 = [], 2*(L+3)**2
    for i, (a, _) in enumerate(births):
        schedule = []
        for j in range(3):
            count = K-W*a+j*VAL-dv[i][j]-sum(schedule)
            require(count >= 0, "negative leaf count")
            schedule.append(count)
        leaves.append(schedule)

    # Number of shared half-unit coordinates per pair and per-vertex totals.
    shared = [norm4-2*(L+j)**2 for j in range(3)]
    require(all(0 < w < norm4 for w in shared), "leaf Gram feasibility")
    budgets = [sum(k*t for k, t in zip(line, shared)) for line in leaves]
    for (i, j), t in main.items():
        budgets[i] += shared[t]
        budgets[j] += shared[t]
    require(max(budgets) <= norm4, "main Gram feasibility")
    for j in range(4):
        w = shared[j] if j < 3 else 0
        require(2*(norm4-w) == 4*(L+j)**2, "squared Euclidean distance")

    dims = {}
    for x, j in GRID:
        threshold = K-W*x
        selected = {i for i in range(len(pairs)) if dv[i][j]+sum(leaves[i][:j+1]) >= threshold}
        require(threshold > 1, "leaf would survive at a tested anchor")
        active = [(u, v) for (u, v), birth in main.items() if birth <= j and u in selected and v in selected]
        bags = components(verts, edges, (x, j))
        dims[x, j] = flag_h1(selected, active, bags, index)
    # Before time two, a canonical identification uses the D-matching.
    dname = {}
    for u, v, p in edges:
        if p == D:
            require(u % 2 == 1 and v % 2 == 0, "D label convention")
            dname[v], dname[u] = v, v+1

    def canonical(i):
        f, s = pairs[i]
        return tuple(sorted(dname[x] for x in f)), tuple(sorted(s))

    early = tuple(sorted((canonical(i), tuple(leaves[i][:2])) for i, (_, y) in enumerate(births) if y < 2))
    edges01 = frozenset((frozenset((canonical(u), canonical(v))), t) for (u, v), t in main.items() if t < 2)
    late = sorted((a, tuple(leaves[i][:2])) for i, (a, b) in enumerate(births) if b == 2)
    total = len(pairs)+sum(map(sum, leaves))
    print(f"PASS  q=1 for {seq}, {len(pairs)} main points, {total} points with leaves, radii {L}..{L+3}")
    print("      H1 at nine anchors", tuple(dims[p] for p in GRID))
    return early, edges01, late, total, dims


if __name__ == "__main__":
    left, right = run_case((3, 5)), run_case((4, 4))
    require(left == right, "the pre-completion partial bijection must extend")
    print("PASS  all F2 sphere classes, exact coordinate budgets, and a bijection preserving all radii below L+2")
