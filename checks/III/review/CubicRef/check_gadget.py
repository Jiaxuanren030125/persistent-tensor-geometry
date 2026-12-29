"""Check the simplex-wise disk realization directly by simplicial boundaries.

The small matrices below test signs, repeated edges, shared vertices, and query
recovery after refinement. They are independent of the asymptotic random model.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def below(u, v):
    return u[0] <= v[0] and u[1] <= v[1]


def rank(columns, p, exclude=frozenset()):
    pivots = {}
    for col in columns:
        v = {i: c % p for i, c in col.items() if c % p and i not in exclude}
        while v:
            j = max(v)
            if j not in pivots:
                t = pow(v[j], -1, p)
                pivots[j] = {i: c * t % p for i, c in v.items()}
                break
            t = v[j]
            for k, c in pivots[j].items():
                v[k] = (v.get(k, 0) - t * c) % p
                if not v[k]:
                    del v[k]
    return len(pivots)


def boundary(simplex):
    return {simplex[:i] + simplex[i+1:]: (-1)**i for i in range(len(simplex))}


def realize(s, t, cols):
    simplices = {(0,): (0, 0)}

    def add(simplex, grade):
        for size in range(1, len(simplex)+1):
            for face in combinations(sorted(simplex), size):
                assert below(simplices.setdefault(face, grade), grade)

    for i, grade in enumerate(s):
        a, b = 2*i+1, 2*i+2
        add((0, a), grade)
        add((a, b), grade)
        add((0, b), grade)
    next_id = 2 * len(s) + 1
    for grade, column in zip(t, cols, strict=True):
        walk = []
        for i, c in column.items():
            walk.extend([0, 2*i+1, 2*i+2] * c)
        if not walk:
            continue
        apex = next_id + len(walk)
        old_size = len(simplices)
        for j, u in enumerate(walk):
            k = (j+1) % len(walk)
            v = walk[k]
            x, y = next_id+j, next_id+k
            add((x, y, v), grade)
            add((x, v, u), grade)
            add((apex, x, y), grade)
        assert len(simplices) - old_size == 8*len(walk)+1
        next_id = apex + 1
    pos = []
    for coordinate in (0, 1):
        ordered = sorted(simplices, key=lambda z: (simplices[z][coordinate], len(z), z))
        pos.append({f: i for i, f in enumerate(ordered, 1)})
    fine = {f: (pos[0][f], pos[1][f]) for f in simplices}
    for simplex in fine:
        if len(simplex) > 1:
            for f in boundary(simplex):
                assert all(fine[f][i] < fine[simplex][i] for i in (0, 1))
    return simplices, fine


def successful_box(s, t, cols, p, a, b):
    def intersection(x, y):
        active = [c for c, grade in zip(cols, t, strict=True) if below(grade, y)]
        indices = {i for i, v in enumerate(s) if below(v, x)}
        return rank(active, p) - rank(active, p, indices)
    if intersection(a, b) != 1:
        return False
    for u, v in (((1, 0), (0, 0)), ((0, 1), (0, 0)),
                 ((0, 0), (1, 0)), ((0, 0), (0, 1))):
        if intersection(tuple(x-y for x, y in zip(a, u)),
                        tuple(x-y for x, y in zip(b, v))):
            return False
    return True


def test_realization(p):
    s = [(3, 3), (3, 3), (1, 0), (2, 0), (0, 1), (0, 2)]
    t = [(4, 4), (4, 4), (5, 4), (6, 4), (4, 5), (4, 6)]
    rng = Random(220800300 + p)
    for _ in range(5000):
        cols = [{i: rng.randrange(p) for i in range(len(s))} for _ in t]
        if any(not any(c.values()) for c in cols):
            continue
        boxes = [(u[:2], (4+u[2], 4+u[3])) for u in product((1, 2), repeat=4)
                 if sum(u) == 5 and successful_box(s, t, cols, p, u[:2], (4+u[2], 4+u[3]))]
        if boxes:
            break
    assert boxes
    coarse, fine = realize(s, t, cols)
    pts = tuple(product(range(7), repeat=2))
    edges, cycles, bd, bd_rank, inputs = {}, {}, {}, {}, {}
    for a in pts:
        query = tuple(sum(v[i] <= a[i] for v in coarse.values()) for i in range(2))
        active = {f for f in fine if below(fine[f], query)}
        assert active == {f for f in coarse if below(coarse[f], a)}
        edges[a] = {f for f in active if len(f) == 2}
        cycles[a] = len(edges[a]) - rank([boundary(f) for f in edges[a]], p)
        bd[a] = [boundary(f) for f in active if len(f) == 3]
        bd_rank[a] = rank(bd[a], p)
        inputs[a] = [c for c, v in zip(cols, t, strict=True) if below(v, a)]
    tested = 0
    for a in pts:
        rows = {i for i, grade in enumerate(s) if below(grade, a)}
        for b in pts:
            if not below(a, b):
                continue
            old = len(rows) - rank(inputs[b], p) + rank(inputs[b], p, rows)
            actual = cycles[a] - bd_rank[b] + rank(bd[b], p, edges[a])
            assert old == actual, (p, a, b, old, actual)
            tested += 1
    print(f'F_{p}: {len(fine)} simplices, {len(boxes)} successful boxes, {tested} ranks')


def check_random_row(p):
    # Exhaustive distributions with replacement, small sample sizes only.
    s, k = 3, 2
    for w in range(s+1):
        law = Counter()
        for n in (k, k+1):
            terms = [a * int(j < w) % p for j in range(s) for a in range(1, p)]
            for x in product(terms, repeat=n):
                law[sum(x) % p] += Fraction(1, 2*len(terms)**n)
        z = 1 - Fraction(p*w, (p-1)*s)
        lam = (1+z)*z**k/2
        assert law[0] == (1+(p-1)*lam)/p
        assert all(law[v] == (1-lam)/p for v in range(1, p))


for prime in (2, 3, 5):
    check_random_row(prime)
    test_realization(prime)
print('All sampled rank comparisons and 12 exact noise-row distributions passed.')
