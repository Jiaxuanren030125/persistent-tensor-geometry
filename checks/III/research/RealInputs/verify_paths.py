"""Exhaust all connected nonzero restrictions in the five by five example.

Run this file next to verify.py. Only binary linear algebra is needed.
No infinite class of paths is tested by the finite checks.
"""
from itertools import product

from verify import basis, compose, limit_image


def leq(p, q):
    return p[0] <= q[0] and p[1] <= q[1]


def diagram(bit):
    data = {(0, 2): (1,), (1, 1): (5, 10), (2, 0): (4 << bit,)}
    for p in product(range(5), repeat=2):
        if 3 <= sum(p) <= 5:
            data[p] = basis(4)
    upper = {(2, 4): (1, 2, 0, 0), (4, 2): (0, 0, 1, 2)}
    sites = list(data)+list(upper)
    dims = [len(data[p]) if p in data else 2 for p in sites]
    maps = {(i, j): compose(upper[q], data[p]) if q in upper else data[p]
            for i, p in enumerate(sites) for j, q in enumerate(sites)
            if i != j and leq(p, q)}
    for (i, j), m in maps.items():
        for k in range(len(sites)):
            if (j, k) in maps:
                assert compose(maps[j, k], m) == maps[i, k]
    return sites, dims, maps


def check_path(sites, dims, maps):
    steps = [(0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (2, 3), (1, 3),
             (1, 2), (1, 1), (2, 1), (2, 2), (3, 2), (4, 2), (4, 1),
             (3, 1), (3, 0), (2, 0)]
    assert len(set(steps)) == len(steps) == 17
    edges = {}
    ids = [sites.index(p) for p in steps]
    for i, (p, q) in enumerate(zip(steps, steps[1:])):
        assert sum(abs(x-y) for x, y in zip(p, q)) == 1
        a, b = (i, i+1) if leq(p, q) else (i+1, i)
        edges[a, b] = maps[ids[a], ids[b]]
    return limit_image(list(range(17)), [dims[i] for i in ids], edges), limit_image(ids, dims, maps)


def connected_subsets(n, maps):
    adjacency = [0]*n
    for i, j in maps:
        adjacency[i] |= 1 << j
        adjacency[j] |= 1 << i
    for mask in range(1, 1 << n):
        seen = todo = mask & -mask
        while todo and seen != mask:
            bit = todo & -todo
            todo ^= bit
            new = adjacency[bit.bit_length()-1] & mask & ~seen
            seen |= new
            todo |= new
        if seen == mask:
            yield [i for i in range(n) if mask >> i & 1]


def crown_binary():
    # Restrict scalars from F4 to F2. The companion of t^2+t+1 acts
    # by t in the basis (1,t). Every entry in this fixture is 2 by 2.
    identity = (1, 2)
    alpha = (2, 3)
    answer = []
    for lam in (identity, alpha):
        maps = {(0, 2): identity, (0, 3): identity,
                (1, 2): identity, (1, 3): lam}
        answer.append(limit_image(range(4), [2]*4, maps))
    return answer


def local_matches():
    # All possible ordered pairs of neighbours of a full-space visit.
    # Work over F3 comparing lambda=1 and lambda=2 in Theorem 10.1.
    found = set()
    for cols in product(product(range(3), repeat=3), repeat=3):
        x, y, z = cols
        det = (x[0]*(y[1]*z[2]-y[2]*z[1])
               -x[1]*(y[0]*z[2]-y[2]*z[0])
               +x[2]*(y[0]*z[1]-y[1]*z[0]))
        if det % 3 == 0:
            continue
        f = tuple((v[0]+v[1]) % 3 for v in cols)
        g = tuple((v[0]+2*v[1]+v[2]) % 3 for v in cols)
        valid = (x[1:] == (0, 0), y[0] == y[2] == 0,
                 f[0] == f[1] and f[2] == 0, g[0] == g[1] == g[2])
        found.update((i, j) for i, j in product(range(4), repeat=2)
                     if valid[i] and valid[j])
    assert len(found) == 16
    return len(found)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    a, b = diagram(0), diagram(1)
    assert a[:2] == b[:2] and len(a[0]) == 18
    paths = [check_path(*d) for d in (a, b)]
    assert paths == [(1, 0), (0, 0)]
    print("Ranks on the path and on its full induced subset", paths, flush=True)
    assert crown_binary() == [2, 0]
    print("Crown ranks after restriction from F4", crown_binary(), flush=True)
    print("Adjacent pairs matched over F3", local_matches(), flush=True)
    histogram = {}
    for ids in connected_subsets(len(a[0]), a[2]):
        # All comparable pairs are imposed directly for both examples.
        rank_a = limit_image(ids, *a[1:])
        rank_b = limit_image(ids, *b[1:])
        assert rank_a == rank_b, (ids, rank_a, rank_b)
        histogram[rank_a] = histogram.get(rank_a, 0)+1
    print("Induced connected subsets", sum(histogram.values()), "rank counts", histogram)


if __name__ == "__main__":
    main()
