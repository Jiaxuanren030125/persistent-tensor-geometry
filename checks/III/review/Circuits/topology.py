"""Independent checks of the three-layer lattice for D=m=3, over F_2."""
from collections import Counter
from itertools import permutations, product


def insert(echelon, word):
    while word:
        i = word.bit_length()
        if i not in echelon:
            echelon[i] = word
            return True
        word ^= echelon[i]
    return False


def site_grade(x, y, z, rows):
    if z == 0 and x % 2 == 0:
        return 0, 0
    if y % 2 or not z or (z == 1 and x % 2):
        return 3, 3
    line = y // 2
    if line >= 6:
        return line - 6, 9 - line
    a, bit = divmod(line, 2)
    if z == 1 and (2 * rows[a] >> (x // 2)) & 1 != bit:
        return 3, 3
    return a, 2 - a


sites = list(product(range(7), range(19), range(3)))
origins = [(2*i, 0, 0) for i in range(4)]
adj = {p: [] for p in sites}
edge = 1
for p in sites:
    for j in range(3):
        q = p[:j] + (p[j]+1,) + p[j+1:]
        if q in adj:
            adj[p].append((q, edge))
            adj[q].append((p, edge))
            edge <<= 1


def check(rows):
    grades = {p: site_grade(*p, rows) for p in sites}
    bases, births = {}, []
    for a, b in product(range(4), repeat=2):
        active = {p for p, (i, j) in grades.items() if i <= a and j <= b}
        # Keep each cycle in the ambient edge space and reuse the actual vectors.
        common = bases.get((a-1, b-1), set())
        left = bases.get((a-1, b), set())
        down = bases.get((a, b-1), set())
        assert left & down == common
        basis, pivots = left | down, {}
        assert all(insert(pivots, z) for z in basis)
        old = len(basis)
        comp, paths, ncomp, ends = {}, {}, 0, 0
        for p in active:
            if p in comp:
                continue
            ncomp += 1
            comp[p], paths[p], stack = ncomp, 0, [p]
            while stack:
                u = stack.pop()
                for v, e in adj[u]:
                    if v not in active:
                        continue
                    ends += 1
                    if v not in comp:
                        comp[v], paths[v] = ncomp, paths[u] ^ e
                        stack.append(v)
                    else:
                        z = paths[u] ^ paths[v] ^ e
                        if insert(pivots, z):
                            basis.add(z)
        assert len(basis) == ends//2 - len(active) + ncomp
        bases[a, b] = basis
        births.append(len(basis) - old)
        assert len({comp[p] for p in origins}) == ncomp
        assert ncomp == (4 if a+b < 2 else 2 if a+b == 2 else 1)
        if a+b == 2:
            row = sum((comp[p] != comp[origins[0]]) << i
                      for i, p in enumerate(origins[1:]))
            assert row == rows[a]
    return tuple(sorted(Counter(grades.values()).items())), tuple(births)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required.")
    data, profiles = set(), Counter()
    for rows in permutations(range(1, 8), 3):
        data.add(check(rows))
        fails = [sum((v & x).bit_count() % 2 == 0 for v in rows) for x in range(8)]
        profiles[min(fails)] += 1
    assert len(data) == 1 and profiles == {0: 168, 1: 42}
    print("210 labelled triples, 399 sites, 16 grades each.")
    print("One grade histogram and one H1 birth vector", data.pop()[1])
    print("Minimum numbers of vanishing terminals", dict(profiles))
