"""Exhaustive probes on K_{2,3}, including characteristic two and composite q-1."""

from itertools import product


def arithmetic(q):
    """Field tables. For q=4, encode a + bt by a + 2b with t²=t+1."""
    assert q in (2, 3, 4, 5)
    if q == 4:
        add = [[a ^ b for b in range(q)] for a in range(q)]
        mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    else:
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
    inv = [0] + [mul[a].index(1) for a in range(1, q)]
    return add, mul, inv


def rank2(z, mul):
    """Two rows have rank at most one exactly when every 2x2 minor vanishes."""
    for i, j in ((0, 1), (1, 2), (0, 2)):
        if mul[z[i]][z[j + 3]] != mul[z[j]][z[i + 3]]:
            return 2
    return int(any(z))


def normalize(a, mul, inv):
    """The first row and the first column form a spanning tree."""
    if not all(a):
        return None
    return tuple(mul[mul[a[0]][a[j + 3]]][inv[mul[a[3]][a[j]]]] for j in (1, 2))


def run(q):
    add, mul, inv = arithmetic(q)
    probes = list(product(range(q), repeat=6))
    representatives = [(1, 1, 1, 1, r, s) for r, s in product(range(1, q), repeat=2)]
    arrays = representatives + [
        tuple(int(e != k) for e in range(6)) for k in range(6)
    ] + [(0,) * 6]
    # Include a noncanonical representative from every orbit.
    if q > 2:
        row = (2, 1)
        col = (2, 2, 1)
        for h in representatives:
            arrays.append(tuple(mul[mul[row[e // 3]][h[e]]][col[e % 3]] for e in range(6)))

    weights = []
    for h in representatives:
        line = []
        for y in probes:
            t = 0
            for he, ye in zip(h, y):
                t = add[t][mul[he][ye]]
            line.append(int(t == 0) - int(t == 1))
        assert sum(line) == 0
        weights.append(line)

    checks = 0
    points = [sum(q**i for i in range(d)) for d in range(4)]
    for a in arrays:
        nullities = [3 - rank2([mul[ae][ye] for ae, ye in zip(a, y)], mul) for y in probes]
        for h, w in zip(representatives, weights):
            matched = int(normalize(a, mul, inv) == h[-2:])
            exact = sum(wy * points[d] for wy, d in zip(w, nullities))
            residue = sum(wy * d for wy, d in zip(w, nullities))
            assert exact == q**4 * matched, (q, a, h, exact)
            assert (residue - matched) % (q - 1) == 0, (q, a, h, residue)
            checks += 1
    print(f"PASS q={q}, {len(probes)} probes per test, {len(representatives)} "
          f"target classes, {checks} exact and modular checks")
    return checks


if __name__ == "__main__":
    print(f"PASS {sum(run(q) for q in (2, 3, 4, 5))} target-array pairs")

