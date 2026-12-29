"""Integer ray multiplicities from a supplied pattern, and the all-pattern pair test.

Graphs are adjacency lists on range(n). The caller supplies a vertex elimination
order for the pattern and a width cap. Rows of metric matrices index the vertices.
This module uses no data files or third-party packages.
"""
from collections import Counter
from itertools import product


def threshold_count(pattern, order, width, distances, threshold):
    """Sum over assignments using one factor table per active scope."""
    n, m = len(distances), len(pattern)
    assert sorted(order) == list(range(m)) and n and m and width >= 1
    factors = []
    allowed = {(i,j):int(d <= threshold)
               for i,row in enumerate(distances) for j,d in enumerate(row)}
    for i, row in enumerate(pattern):
        factors.extend(((i,j), allowed) for j in row if j > i)
    for v in order:
        work = [(scope, data) for scope,data in factors if v in scope]
        factors = [(scope,data) for scope,data in factors if v not in scope]
        rest = tuple(sorted({u for scope,_ in work for u in scope if u != v}))
        if len(rest) > width:
            raise ValueError("Elimination order exceeds the width bound.")
        sums = {}
        for key in product(range(n), repeat=len(rest)):
            label = dict(zip(rest, key))
            total = 0
            for i in range(n):
                label[v] = i
                term = 1
                for scope, data in work:
                    term *= data[tuple(label[u] for u in scope)]
                total += term
            sums[key] = total
        factors.append((rest, sums))
    answer = 1
    for scope,data in factors:
        assert not scope
        answer *= data[()]
    return answer


def ray(pattern, order, width, distances, R=2):
    """Return a Counter of (birth, death) pairs. None is infinite death.

    Assumes integral distances, minimum nonzero distance >= 1, a connected
    distance-one graph, and integer R at least the diameter.
    """
    assert max(map(max, distances)) <= R and R >= 1
    bars = Counter({(0,None):1})
    running = 1
    for birth in range(R):
        count = threshold_count(pattern, order, width, distances, birth)
        assert count >= running
        if count > running:
            bars[birth, R] = count - running
        running = count
    return bars


def equivalent(G, H, k):
    """Joint k-WL on simple graphs with shared colour names. See Theorem 1."""
    if len(G) != len(H):
        return False
    n = len(G)
    assert k >= 1 and n >= 1
    k = min(k,n)
    tuples = list(product(range(n), repeat=k))
    def common_colourings(describe):
        ids = {}
        def assign(key):
            return ids.setdefault(key,len(ids))
        return [{a:assign(describe(i,a)) for a in tuples} for i in range(2)], len(ids)
    def atomic(i,a):
        T = (G,H)[i]
        return tuple((u == v, v in T[u]) for u in a for v in a)
    colors, count = common_colourings(atomic)
    def step(i,a):
        c = colors[i]
        if k == 1:
            return c[a],tuple(sorted(c[v,] for v in (G,H)[i][a[0]]))
        return c[a],tuple(sorted(tuple(c[a[:j]+(v,)+a[j+1:]] for j in range(k))
                                  for v in range(n)))
    while True:
        if Counter(colors[0].values()) != Counter(colors[1].values()):
            return False
        updated, new_count = common_colourings(step)
        if new_count == count:
            return True
        colors, count = updated, new_count
